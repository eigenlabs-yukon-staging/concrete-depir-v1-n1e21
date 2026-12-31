"""Cost script: two-server PIR from the quadric-cone decoding identity (Henzinger-Ragavan 2026, ePrint 2026/2836 §6),
in one's-complement 1024-bit words, at rules.md revision 6.4.

Standard library only, exact integers, deterministic.  It evaluates exactly the cost expressions of proof.md §0/§5
and lists the native point of the submission.  It also solves and checks the decoding identity exactly (§1), and
contains gate-level builders of every circuit (preprocessing, query, reconstruction) with constant folding and
merging of identical and complementary gates; small_case_test() builds them at small parameters, checks the closed
forms against them, runs the whole protocol, and runs value-level padding scans (proof.md §7).

Parameters (the theorem is stated for b = 1024 and d in {42, 50, 54} only; the formulas below are evaluated there, and the builders and
closed forms are also exercised at small d for the tests): d = 2 (mod 4);  l = (d - 2)/4;  words of b = 1024 bits;  c = w/b = 32 words per block;
arithmetic modulo M = 2^1024 - 1.
    Wset = {u in {0,1}^d : |u| <= l  or  |u| >= d - l + 1},   |Wset| = V(d, l) + V(d, l - 1)
    n0 = 1023 * c * 2^d
    per server t in {0, 1}:
      S = w 2^d,  R = B = |Wset|,  U = w |Wset|,  GA = d,  Cq = d,  Ca = w |Wset|,
      GP = c * Glane(d),  Glane(d) = 2^(d-1) (11b - 18) + (d - 1) 2^(d-1) (13b - 8)
    client:  GQ = d,  GR = gr_closed_form(d)  (proof.md §4.4)
    errors: perfect correctness, perfect privacy.
"""
from fractions import Fraction
from math import comb
import random

W = 32768           # block size w (bits)
WB = 1024           # word size b (bits)
NW = W // WB        # words per block


def V(m, r):
    return sum(comb(m, s) for s in range(r + 1)) if r >= 0 else 0


def ell(d):
    return (d - 2) // 4


def weights(d):
    """The Hamming weights a with c_a != 0 (the support of the decoding function)."""
    l = ell(d)
    return list(range(0, l + 1)) + list(range(d - l + 1, d + 1))


def wset_size(d):
    return V(d, ell(d)) + V(d, ell(d) - 1)


def Qs(s):
    """Q(u) = sum_{i<=j} u_i u_j mod 2 depends only on s = |u|: it is C(s+1, 2) mod 2."""
    return ((s + 1) * s // 2) & 1


def kraw(d, a, s):
    """Krawtchouk value: sum over |u| = a of (-1)^<u, x> for any x with |x| = s."""
    return sum((-1) ** j * comb(s, j) * comb(d - s, a - j) for j in range(0, min(a, s) + 1))


# ----------------------------------------------------------------------------- the decoding coefficients (§2)
_COEF = {}


def coefficients(d):
    """Exact rational c_a (a in weights(d)) solving, for u in {0,1}^d with Q(u) = 0,
           sum_{w in Wset} c_{|w|} (-1)^{B(w,u)} = [u = 0],     B(w,u) = |w||u| + <w,u> mod 2,
    as a function of s = |u| (the left side depends only on s).  Returns (N, e) with c_a = N[a] / 2^e, N integers.
    Raises unless the system is square, nonsingular, and every c_a is nonzero with a power-of-two denominator."""
    if d in _COEF:
        return _COEF[d]
    if d % 4 != 2 or d < 6:
        raise ValueError("d = 2 (mod 4), d >= 6")
    A = weights(d)
    svals = [0] + [s for s in range(1, d + 1) if Qs(s) == 0]
    rows = [[Fraction(((-1) ** (a * s)) * kraw(d, a, s)) for a in A] + [Fraction(1 if s == 0 else 0)]
            for s in svals]
    m = len(A)
    assert len(rows) == m, ("system not square", d, len(rows), m)
    for col in range(m):                                   # Gauss-Jordan over Q
        piv = next(i for i in range(col, m) if rows[i][col] != 0)
        rows[col], rows[piv] = rows[piv], rows[col]
        inv = 1 / rows[col][col]
        rows[col] = [x * inv for x in rows[col]]
        for i in range(m):
            if i != col and rows[i][col] != 0:
                f = rows[i][col]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[col])]
    c = {a: rows[i][m] for i, a in enumerate(A)}
    e = 0
    for a in A:
        den = c[a].denominator
        assert c[a] != 0 and den & (den - 1) == 0, ("coefficient", d, a, c[a])
        e = max(e, den.bit_length() - 1)
    N = {a: int(c[a] * 2 ** e) for a in A}
    # re-verify the identity with the integers N: for each s with Q(s) = 0
    for s in svals:
        tot = sum(N[a] * ((-1) ** (a * s)) * kraw(d, a, s) for a in A)
        assert tot == (2 ** e if s == 0 else 0), ("identity", d, s)
    _COEF[d] = (N, e)
    return N, e


def rot_amount(d, b=WB):
    """1/2 * 2^-e = 2^rho modulo 2^b - 1 (2^b = 1 there)."""
    _, e = coefficients(d)
    return (-(e + 1)) % b


def groups(d):
    """Weights grouped by equal coefficient: list of (N, [weights]) in order of first appearance."""
    N, _ = coefficients(d)
    out = []
    for a in weights(d):
        for g in out:
            if g[0] == N[a]:
                g[1].append(a)
                break
        else:
            out.append((N[a], [a]))
    return out


# ----------------------------------------------------------------------------- gate-level builder
# Literals: 2*node + neg.  Node 0 is the constant 0, so literal 0 = false and literal 1 = true.  A gate is any
# function of two input bits (cost 1); negations of gate inputs are absorbed into the gate's table (free), and a
# gate and its complement are one node (complements are literals).  Constants are folded, f(x, x) and f(x, ~x)
# folded, single-argument tables reduced, identical gates merged.
FALSE, TRUE = 0, 1


class Circuit:
    def __init__(self):
        self.nodes = [("c",)]
        self.memo = {}
        self.inputs = []

    def input(self):
        self.nodes.append(("in",))
        self.inputs.append(len(self.nodes) - 1)
        return 2 * (len(self.nodes) - 1)

    def gate(self, table, la, lb):
        """table: 4-bit integer, bit (2*x + y) is f(x, y)."""
        f = [(table >> k) & 1 for k in range(4)]          # f[2x+y]
        if la & 1:
            f = [f[2], f[3], f[0], f[1]]
        if lb & 1:
            f = [f[1], f[0], f[3], f[2]]
        a, b = la >> 1, lb >> 1
        if a == 0:                                         # x is the constant 0
            f = [f[0], f[1], f[0], f[1]]
        if b == 0:
            f = [f[0], f[0], f[2], f[2]]
        if a == b:                                         # f(x, x)
            f = [f[0], f[0], f[3], f[3]]
        dep_a = f[0] != f[2] or f[1] != f[3]
        dep_b = f[0] != f[1] or f[2] != f[3]
        if not dep_a and not dep_b:
            return TRUE if f[0] else FALSE
        if not dep_b:                                      # f depends on x only
            return 2 * a + (1 if f[0] else 0)
        if not dep_a:
            return 2 * b + (1 if f[0] else 0)
        if a > b:
            a, b = b, a
            f = [f[0], f[2], f[1], f[3]]
        neg = f[0]
        if neg:
            f = [1 - v for v in f]
        t = f[0] | (f[1] << 1) | (f[2] << 2) | (f[3] << 3)
        key = t | (((a + b) * (a + b + 1) // 2 + b) << 4)   # (t, a, b) as one integer: Cantor pairing, injective for all a, b
        node = self.memo.get(key)
        if node is None:
            self.nodes.append(("g", t, a, b))
            node = len(self.nodes) - 1
            self.memo[key] = node
        return 2 * node + neg

    def AND(self, a, b): return self.gate(0b1000, a, b)
    def OR(self, a, b): return self.gate(0b1110, a, b)
    def XOR(self, a, b): return self.gate(0b0110, a, b)

    # ----- measurement -------------------------------------------------------------------------------------
    def reachable(self, outputs):
        seen, stack = set(), [o >> 1 for o in outputs]
        while stack:
            v = stack.pop()
            if v in seen:
                continue
            seen.add(v)
            nd = self.nodes[v]
            if nd[0] == "g":
                stack += [nd[2], nd[3]]
        return seen

    def size(self, outputs):
        """Gates reachable from the outputs, plus one NOT gate for each node that an output needs complemented and
        that cannot be complemented in place (an input, or a gate that another output uses uncomplemented)."""
        seen = self.reachable(outputs)
        gates = sum(1 for v in seen if self.nodes[v][0] == "g")
        pos = {o >> 1 for o in outputs if not o & 1}
        negs = {o >> 1 for o in outputs if o & 1}
        nots = sum(1 for v in negs if v != 0 and (self.nodes[v][0] == "in" or v in pos))
        return gates + nots

    def evaluate(self, values, outputs, mask=1):
        """values: one int per input (bit-sliced over executions); returns ints for the output literals."""
        val = [0] * len(self.nodes)
        for idx, v in zip(self.inputs, values):
            val[idx] = v
        for i, nd in enumerate(self.nodes):
            if nd[0] == "g":
                t, x, y = nd[1], val[nd[2]], val[nd[3]]
                r = 0
                if t & 1: r |= ~x & ~y
                if t & 2: r |= ~x & y
                if t & 4: r |= x & ~y
                if t & 8: r |= x & y
                val[i] = r & mask
        return [(val[o >> 1] ^ (mask if o & 1 else 0)) for o in outputs]

    def export(self, outputs):
        """Node list in the format of checkers/odc_scan.py (("in",), ("g", table, a, b), ("not", a)), with the
        output wires; complemented outputs become complemented gates or explicit NOT nodes as counted by size()."""
        pos = {o >> 1 for o in outputs if not o & 1}
        negs = {o >> 1 for o in outputs if o & 1}
        flip = {v for v in negs if v != 0 and self.nodes[v][0] == "g" and v not in pos}
        nodes, idmap, inputs = [], {}, []
        for i, nd in enumerate(self.nodes):
            if nd[0] == "c":
                continue
            if nd[0] == "in":
                idmap[i] = len(nodes); inputs.append(len(nodes)); nodes.append(("in",))
            else:
                t = nd[1] ^ 0b1111 if i in flip else nd[1]
                a = idmap[nd[2]] if nd[2] else -1
                b = idmap[nd[3]] if nd[3] else -1
                idmap[i] = len(nodes); nodes.append(("g", t, a, b))
        notmap, outs = {}, []
        for o in outputs:
            v = o >> 1
            if v == 0:
                outs.append(-2 if o & 1 else -1)
            elif not o & 1:
                outs.append(idmap[v])
            elif v in flip:
                outs.append(idmap[v])
            else:
                if v not in notmap:
                    notmap[v] = len(nodes); nodes.append(("not", idmap[v]))
                outs.append(notmap[v])
        return nodes, outs, inputs


def neg(lit):
    return lit ^ 1


def word_neg(x):
    return [l ^ 1 for l in x]


def rotl(x, k):
    """x * 2^k modulo 2^b - 1: a rotation of the wires (free)."""
    b = len(x)
    k %= b
    return [x[(i - k) % b] for i in range(b)]


# ----------------------------------------------------------------------------- arithmetic modulo 2^b - 1 (§4.1)
def add_mod(c, a, b, shared_x=None, fixed_bit=None):
    """One's-complement sum a + b modulo 2^len - 1 (LSB first).  Ripple-carry adder, then the carry-out is added
    back (end-around carry) by an incrementer whose own carry-out is provably 0 and is not built.
    shared_x: optional precomputed x_i = a_i XOR b_i literals (used by the butterfly)."""
    n = len(a)
    x = shared_x if shared_x is not None else [c.XOR(a[i], b[i]) for i in range(n)]
    g = [c.AND(a[i], b[i]) for i in range(n)]
    s, carry = [], FALSE
    for i in range(n):
        s.append(c.XOR(x[i], carry))
        # fixed_bit = p: on every valid execution c_p = 1 implies x_p = 1 or g_p = 1 (proof.md §4.4), so
        # c_{p+1} = g_p OR c_p and the AND x_p c_p is not built.
        carry = c.OR(g[i], carry) if i == fixed_bit else c.OR(g[i], c.AND(x[i], carry))
    # If one operand is below 2^(n-1) (top bit the constant 0) and the other is the complement of such a word (top
    # bit the constant 1), the incrementer never carries into the top bit (proof.md §3.2): that AND and XOR are not
    # built.
    top_carry = {a[n - 1], b[n - 1]} != {FALSE, TRUE}
    t, out = carry, []
    last = n - 1 if top_carry else n - 2
    for i in range(n):
        out.append(c.XOR(s[i], t) if i <= last else s[i])
        if i < last and i != fixed_bit:
            t = c.AND(s[i], t)
        # fixed_bit = p (final adder of the reconstruction, proof.md §4.4): every valid result has bit p equal to 0
        # unless it is all-ones, which forces s_p = 1 whenever t_p = 1, so t_{p+1} = t_p and no AND is built.
    return out


def butterfly(c, a, b):
    """(a + b, a - b) modulo 2^len - 1; a - b = a + ~b.  The XORs a_i ^ b_i are shared (a_i ^ ~b_i is their
    complement)."""
    x = [c.XOR(a[i], b[i]) for i in range(len(a))]
    return add_mod(c, a, b, x), add_mod(c, a, word_neg(b), [neg(l) for l in x])


def adder_gates(b=WB):
    """Gates of add_mod on two words of independent wires: 2b (x, g) + 3(b-1) (ripple) + (2b-1) (incrementer)
    = 7b - 4."""
    return 2 * b + 3 * (b - 1) + 2 * b - 1


def butterfly_gates(b=WB):
    """Gates of butterfly on independent wires: b shared XORs + 2 (adder without its XORs) = 13b - 8."""
    return b + 2 * (adder_gates(b) - b)


# ----------------------------------------------------------------------------- preprocessing (§3)
_BF1 = {}


def stage1_butterfly_gates(sa, sb, b=WB):
    """Gates of the stage-1 butterfly, built by the same builder (constant folding included): inputs are data words
    (b - 1 data wires, top bit the constant 0); sb = 1 complements the second input; sa = 1 (complemented first input)
    is built as the complement of the sa = 0 butterfly, so it costs the same.  Equals 11 b - 18 (proof.md §4.2)."""
    key = (sb, b)
    if key not in _BF1:
        c = Circuit()
        x = [c.input() for _ in range(b - 1)] + [FALSE]
        y = [c.input() for _ in range(b - 1)] + [FALSE]
        if sb:
            y = word_neg(y)
        s, t = butterfly(c, x, y)
        _BF1[key] = c.size(s + t)
    return _BF1[key]


def glane(d, t, b=WB):
    """Closed form of the preprocessing gates of server t (t = 0, 1; the same for both) for one word lane
    (proof.md §4.2): 2^(d-1) stage-1 butterflies of 11b - 18 gates and (d-1) 2^(d-1) butterflies of 13b - 8 gates."""
    return 2 ** (d - 1) * (11 * b - 18) + (d - 1) * 2 ** (d - 1) * (13 * b - 8)


def build_prep_lane(d, t, b=WB):
    """Server t's preprocessing for one word lane: inputs DB_v (b - 1 bits each, v = 0..2^d-1, bit i of v is u_i),
    outputs T_t[x] (b bits each) with T_t[x] = sum_v DB_v (-1)^{Q(x ^ v) + t Q(v)} mod 2^b - 1."""
    c = Circuit()
    vals = []
    for v in range(2 ** d):
        word = [c.input() for _ in range(b - 1)] + [FALSE]
        if t == 0 and Qs(bin(v).count("1")):
            word = word_neg(word)
        vals.append(word)
    for i in range(d):                                      # Walsh-Hadamard butterflies, stage i along bit i
        for v in range(2 ** d):
            if not (v >> i) & 1:
                a, y = vals[v], vals[v | (1 << i)]
                if i == 0 and a[b - 1] == TRUE:
                    # a = ~a' (server 0's sign): (~a' + y, ~a' - y) = (~(a' - y), ~(a' + y)) modulo 2^b - 1
                    p, m = butterfly(c, word_neg(a), y)
                    vals[v], vals[v | (1 << i)] = word_neg(m), word_neg(p)
                else:
                    vals[v], vals[v | (1 << i)] = butterfly(c, a, y)
    outs = []
    full = 2 ** d - 1
    for x in range(2 ** d):
        k = bin(x).count("1")
        y = x ^ full if k & 1 else x
        word = vals[y]
        if Qs(k):
            word = word_neg(word)
        outs.append(word)
    return c, outs


def prep_reference(d, t, db, b=WB):
    """Direct evaluation: T_t[x] = sum_v db[v] (-1)^{Q(x ^ v) + t Q(v)} mod 2^b - 1."""
    Mb = 2 ** b - 1
    out = []
    for x in range(2 ** d):
        tot = 0
        for v in range(2 ** d):
            e = Qs(bin(x ^ v).count("1")) + t * Qs(bin(v).count("1"))
            tot += -db[v] if e & 1 else db[v]
        out.append(tot % Mb)
    return out


_PREP = {}


def prep_tables_formula(d, t, b, lanes):
    """Server t's stored words from the direct formula of §2 (prep_reference), with the zero residue stored as
    Lemma 4.10 says the circuit stores it for an all-zero lane (1...1 or 0...0, zero_pattern).  Used at b = WB and
    d = 6, where the preprocessing circuit itself (checked against the same formula at d <= 4, and against
    zero_pattern at d <= 4) is too large for the 512 MB sandbox.  Asserts that no nonzero lane has a zero word."""
    Mb = 2 ** b - 1
    out = []
    for lane in lanes:
        ref = prep_reference(d, t, lane, b)
        if any(lane):
            assert all(ref), ("zero word in a nonzero lane", d, t, b)
            out.append(ref)
        else:
            out.append([Mb * zero_pattern(d, t, x) for x in range(2 ** d)])
    return out


def prep_tables(d, t, b, lanes):
    """Server t's stored words, as produced by the preprocessing circuit itself: lanes[j][v] = (b-1)-bit data
    words; returns tables[j][x] (b-bit words, possibly the second representation 2^b - 1 of zero)."""
    key = (d, t, b)
    if key not in _PREP:
        c, outs = build_prep_lane(d, t, b)
        c.memo = {}                                 # the construction memo is not needed for evaluation
        _PREP[key] = (c, [l for wd in outs for l in wd])
    c, flat = _PREP[key]
    K = len(lanes)
    vals = []
    for v in range(2 ** d):
        for bit in range(b - 1):
            vals.append(sum(((lanes[k][v] >> bit) & 1) << k for k in range(K)))
    res = c.evaluate(vals, flat, (1 << K) - 1)
    return [[sum(((res[x * b + bit] >> k) & 1) << bit for bit in range(b)) for x in range(2 ** d)]
            for k in range(K)]


# ----------------------------------------------------------------------------- query and answer (§3)
def wset_lists(d):
    """Wset as (low, high) lists of offsets w' with |w'| <= l (low: w = w') and |w'| <= l - 1 (high: w = ~w');
    fixed order: by weight, then colexicographic."""
    l = ell(d)
    def ball(r):
        out = []
        for s in range(r + 1):
            out += sorted((sum(1 << p for p in S) for S in _subsets(d, s)), key=lambda m: m)
        return out
    return ball(l), ball(l - 1)


def _subsets(d, s):
    from itertools import combinations
    return combinations(range(d), s)


def wset_order(d):
    """The reads in answer order: list of w in {0,1}^d (as ints)."""
    low, high = wset_lists(d)
    full = 2 ** d - 1
    return low + [full ^ wp for wp in high]


def build_query(d):
    """Client query: index v (d bits) and coins r (d bits); q0 = r (wires), q1 = r XOR v (d gates)."""
    c = Circuit()
    v = [c.input() for _ in range(d)]
    r = [c.input() for _ in range(d)]
    q1 = [c.XOR(r[i], v[i]) for i in range(d)]
    return c, r + q1


def answer_addresses(d):
    """Answer circuit of either server: q (d wires) -> addresses q ^ w for w in wset_order; the complemented query
    bits come from d NOT gates feeding read addresses."""
    return [(lambda q, w=w: q ^ w) for w in wset_order(d)]


# ----------------------------------------------------------------------------- reconstruction (§4)
def decoder(c, bits, used=None):
    """One-hot decoder (LSB-first bits) by recursive halving: outputs list of 2^k literals (None if unused)."""
    k = len(bits)
    n = 2 ** k
    if used is None:
        used = set(range(n))
    if k == 0:
        return [TRUE]
    if k == 1:
        return [neg(bits[0]) if 0 in used else None, bits[0] if 1 in used else None]
    h = k // 2
    lo_bits, hi_bits = bits[:h], bits[h:]
    lo_used = {u & ((1 << h) - 1) for u in used}
    hi_used = {u >> h for u in used}
    lo = decoder(c, lo_bits, lo_used)
    hi = decoder(c, hi_bits, hi_used)
    out = [None] * n
    for u in sorted(used):
        out[u] = c.AND(hi[u >> h], lo[u & ((1 << h) - 1)])
    return out


def decoder_gates(k, used=None):
    c = Circuit()
    bits = [c.input() for _ in range(k)]
    outs = [o for o in decoder(c, bits, used) if o is not None]
    return sum(1 for v in c.reachable(outs) if c.nodes[v][0] == "g")   # outputs feed gates: no NOTs


def popcount_mod4(c, z):
    """(p, h) with p = |z| mod 2 and h = C(|z|, 2) mod 2 (= bit 1 of |z|), built incrementally: 3 gates per bit
    after the first two (2 gates)."""
    p, h = z[0], FALSE
    for k in range(1, len(z)):
        h = c.XOR(h, c.AND(p, z[k]))
        p = c.XOR(p, z[k])
    return p, h


# Phase-B order of the multiply-and-sum additions (proof.md Lemma 4.5 / 4.7), per listed d: "inc" = increasing rotation
# e, ties by increasing group index; "dec_rg" = decreasing rotation e, ties by decreasing group index.  Each listed d
# uses a rule for which freedom_check(d) passes (at d = 50 "dec_rg" fails, at d = 54 "inc" fails).
PHASE_B_RULE = {42: "inc", 50: "inc", 54: "dec_rg"}
# (delta, kappa) of proof.md §4.6 item 6 (ii) at each listed d, with s = d/2
DECODER_WITNESS = {42: (2, 2 ** 1023 - 2 ** 1003), 50: (2, 2 ** 1023 - 2 ** 999),
                   54: (1, 2 ** 1023 + 2 ** 997)}
_PHASE_B_KEYS = {"inc": lambda x: (x[1], x[0]), "dec_rg": lambda x: (-x[1], -x[0])}


def phase_b_rule(d):
    return PHASE_B_RULE.get(d, "inc")


def mul_sum(c, sums, Ns, fixed_bit=None, rule="inc"):
    """sum_k N_k * sums[k] modulo 2^b - 1 by rotations, complements and one's-complement additions, in the order of
    proof.md Lemma 4.5: one rotated copy of every group sum first (phase A, in group order), then the remaining
    copies (phase B) in the order of `rule` (_PHASE_B_KEYS).
    The last addition gets fixed_bit.  Uses sum_k popcount(|N_k|) - 1 additions."""
    if len(Ns) == 1 and bin(abs(Ns[0])).count("1") > 1:
        raise ValueError("a single coefficient group with |N| not a power of two is not supported")
    copies_a, copies_b = [], []
    for gi, Nk in enumerate(Ns):
        mag = abs(Nk)
        bits = [i for i in range(mag.bit_length()) if (mag >> i) & 1]
        for k, e in enumerate(bits):
            (copies_a if k == 0 else copies_b).append((gi, e, Nk < 0))
    seq = copies_a + sorted(copies_b, key=_PHASE_B_KEYS[rule])          # phase B
    total = None
    for k, (gi, e, negk) in enumerate(seq):
        term = rotl(sums[gi], e)
        if negk:
            term = word_neg(term)
        total = term if total is None else add_mod(c, total, term, fixed_bit=fixed_bit if k == len(seq) - 1 else None)
    return total


def modm_odc(c, cols, out_word, mask, b, first):
    """Output-level single-gate replacement test for a word-valued subcircuit whose output is only used modulo
    M = 2^b - 1 (all-ones and zero are the same value): for every gate from node `first` on, tries the replacements
    {0, 1, a, ~a, b, ~b}; returns those that leave the output value modulo M unchanged on every column."""
    def sim(ov=None):
        val = [0] * len(c.nodes)
        for idx, v in zip(c.inputs, cols):
            val[idx] = v
        for i, nd in enumerate(c.nodes):
            if nd[0] != "g":
                continue
            if ov is not None and ov[0] == i:
                val[i] = ov[1](val) & mask
                continue
            t, x, y = nd[1], val[nd[2]], val[nd[3]]
            r = 0
            if t & 1: r |= ~x & ~y
            if t & 2: r |= ~x & y
            if t & 4: r |= x & ~y
            if t & 8: r |= x & y
            val[i] = r & mask
        return [(val[l >> 1] ^ (mask if l & 1 else 0)) for l in out_word]
    def cls(sl):
        z, o = mask, mask
        for v in sl:
            z &= ~v
            o &= v
        return z, o
    ref = sim()
    rz, ro = cls(ref)
    found = []
    for g in range(first, len(c.nodes)):
        nd = c.nodes[g]
        if nd[0] != "g":
            continue
        reps = [("0", lambda v: 0), ("1", lambda v: -1)]
        for nm, src in (("a", nd[2]), ("b", nd[3])):
            if src:
                reps += [(nm, lambda v, s=src: v[s]), ("~" + nm, lambda v, s=src: ~v[s])]
        for nm, f in reps:
            new = sim((g, f))
            nz, no = cls(new)
            eq = mask
            for x, y in zip(ref, new):
                eq &= ~(x ^ y)
            if (eq | (rz & no) | (ro & nz)) & mask == mask:
                found.append((g, nm))
    return found


def build_recon(d, b=WB, nw=NW):
    """Reconstruction circuit.  Inputs: index i (nidx bits: j = low log2(nw) bits, then v (d bits), then beta),
    coins r = q0 (d), q1 (d), then the answers: for server 0 then server 1, for each w in wset_order(d), nw words
    of b bits.  Output: one bit."""
    N, e = coefficients(d)
    rho = (-(e + 1)) % b
    lj = nw.bit_length() - 1
    assert 2 ** lj == nw
    lbeta = (b - 2).bit_length()
    c = Circuit()
    jbits = [c.input() for _ in range(lj)]
    vbits = [c.input() for _ in range(d)]
    bbits = [c.input() for _ in range(lbeta)]
    r = [c.input() for _ in range(d)]
    q1 = [c.input() for _ in range(d)]
    order = wset_order(d)
    ans = [[[[c.input() for _ in range(b)] for _ in range(nw)] for _ in order] for _ in range(2)]
    phases = [("inputs", len(c.nodes))]
    # 1. lane selection
    onehot = decoder(c, jbits)
    def select(block):
        out = []
        for bit in range(b):
            acc = None
            for k in range(nw):
                term = c.AND(onehot[k], block[k][bit]) if nw > 1 else block[k][bit]
                acc = term if acc is None else c.OR(acc, term)
            out.append(acc)
        return out
    phases.append(("decoder_j", len(c.nodes)))
    # 2. signs: s0_w = Q(q1 ^ w), s1_w = Q(q0 ^ w) ^ Q(v)
    p1, h1 = popcount_mod4(c, q1)
    p0, h0 = popcount_mod4(c, r)
    pv, hv = popcount_mod4(c, vbits)
    qv = c.XOR(pv, hv)
    base = {0: (h1, c.XOR(h1, p1))}                        # server 0: (h, h ^ p)
    h0v = c.XOR(h0, qv)
    base[1] = (h0v, c.XOR(h0v, p0))                        # server 1: (h ^ Qv, h ^ Qv ^ p)
    ys = {0: q1, 1: r}
    low, high = wset_lists(d)
    full = 2 ** d - 1
    xcache = {0: {0: FALSE}, 1: {0: FALSE}}
    def X(t, wp):
        if wp in xcache[t]:
            return xcache[t][wp]
        top = wp.bit_length() - 1
        rest = wp ^ (1 << top)
        val = ys[t][top] if rest == 0 else c.XOR(X(t, rest), ys[t][top])
        xcache[t][wp] = val
        return val
    def sign(t, w):
        k = bin(w).count("1")
        if k <= ell(d):                                    # low: w' = w
            wp, hi = w, 0
        else:
            wp, hi = full ^ w, 1
        par = bin(wp).count("1") & 1
        h, hp = base[t]
        bsel = hp if (par == 0) == (hi == 0) else h
        return c.XOR(bsel, X(t, wp)) ^ Qs(k)
    phases.append(("popcount_bases", len(c.nodes)))
    # 3. signed selected words, accumulated per coefficient group
    grp_of = {}
    for gi, (_, ws) in enumerate(groups(d)):
        for a in ws:
            grp_of[a] = gi
    G = groups(d)
    pfix = (b - 1 - rho) % b                  # bit of the final sum that lands on the top bit after rotation
    pfix = pfix if pfix < b - 1 else None
    final_in_acc = len(G) == 1 and bin(abs(G[0][0])).count("1") == 1
    # Each group sum is accumulated along a binary trie (proof.md §4.4 step 4 and §4.6): for each server t, the
    # terms of the group are split on coordinate 0, then 1, ...; every addition adds the sums of two sibling
    # subtries.  Then S_k = S_k^(0) + S_k^(1).  Any bracketing uses (#terms - 1) additions.
    zw = {}
    for t in range(2):
        for wi, w in enumerate(order):
            y = select(ans[t][wi])
            s = sign(t, w)
            zw[(t, w)] = [c.XOR(y[i], s) for i in range(b)]
    def trie_sum(t, ws, j):
        if len(ws) == 1:
            return zw[(t, ws[0])]
        A = [w for w in ws if not (w >> j) & 1]
        B = [w for w in ws if (w >> j) & 1]
        if not A or not B:
            return trie_sum(t, ws, j + 1)
        return add_mod(c, trie_sum(t, A, j + 1), trie_sum(t, B, j + 1))
    acc = []
    for gi in range(len(G)):
        ws = [w for w in order if grp_of[bin(w).count("1")] == gi]
        fb = pfix if final_in_acc else None
        acc.append(add_mod(c, trie_sum(0, ws, 0), trie_sum(1, ws, 0), fixed_bit=fb))
    phases.append(("terms_accumulate", len(c.nodes)))
    # 4. constant multiplications and the final sum (proof.md §4.4 step 4).  total = sum_k N_k S_k, where
    # N_k S_k = sign(N_k) sum_{e in bits(|N_k|)} rotl(S_k, e).  The rotated copies are added in an order in which the
    # two operands of every addition are independent (proof.md Lemma 4.5): first one copy of every group sum
    # (phase A), then each remaining copy of S_k into the running total, which already contains the other groups'
    # sums with unit coefficients (phase B).  Adding two rotations of the same word directly would create
    # output-level redundancies (correlated operands).  The very last addition gets fixed_bit (Lemma 4.3).
    if final_in_acc:
        total = acc[0]
        if G[0][0] < 0:
            total = word_neg(total)
    else:
        total = mul_sum(c, acc, [Nk for Nk, _ in G], pfix, phase_b_rule(d))
    phases.append(("multiply_sum", len(c.nodes)))
    res = rotl(total, rho)
    # 5. bit extraction: bit beta of the canonical value (all-ones is the second zero; top bit set iff all-ones)
    bo = decoder(c, bbits, set(range(b - 1)))
    z = None
    for k in range(b - 1):
        term = c.AND(bo[k], res[k])
        z = term if z is None else c.OR(z, term)
    out = c.AND(z, neg(res[b - 1]))
    phases.append(("extract", len(c.nodes)))
    return c, out, dict(j=jbits, v=vbits, beta=bbits, r=r, q1=q1, ans=ans, res=res, phases=phases, terms=zw)


def gr_closed_form(d, b=WB, nw=NW):
    """G_R(d, b, c) of proof.md Lemma 4.4 (d = 2 mod 4, d >= 10, b > bit length of every |N_a|); the theorem uses
    it at d in {42, 50, 54}, b = 1024, c = 32 only."""
    assert d >= 10 and all(abs(Nk).bit_length() < b for Nk, _ in groups(d))
    l = ell(d)
    T = 2 * wset_size(d)
    lj = nw.bit_length() - 1
    lbeta = (b - 2).bit_length()
    g = groups(d)
    sel = T * b * (2 * nw - 1) if nw > 1 else 0
    dec_j = decoder_gates(lj)
    pop = 3 * (3 * d - 4)
    bases = 4
    xs = 2 * (sum(comb(d, a) for a in range(2, l + 1)) - (l - 1))   # prefixes y_0^...^y_{k-1}, 2<=k<=l, are parity-chain wires
    signs = 2 * ((V(d, l) - 1) + (V(d, l - 1) - 1))
    negs = T * b
    adds = (T - len(g)) + sum(bin(abs(Nk)).count("1") - 1 for Nk, _ in g) + (len(g) - 1)
    extract = decoder_gates(lbeta, set(range(b - 1))) + (b - 1) + (b - 2) + 1
    rho = rot_amount(d, b)
    p = (b - 1 - rho) % b
    # final adder: no AND t_{p+1} (if p < b-1) and no AND x_p c_p (if 1 <= p; c_0 = 0 is folded anyway) (§4.4)
    fixed = ((1 if p < b - 1 else 0) + (1 if p >= 1 else 0)) if p < b - 1 else 0
    return dec_j + sel + pop + bases + xs + signs + negs + adds * adder_gates(b) - fixed + extract


# ----------------------------------------------------------------------------- whole-protocol simulation
_RECON_LAST = {}


def recon_cached(d, b, nw):
    """build_recon(d, b, nw), rebuilt only when (d, b, nw) changes (the last circuit is kept)."""
    if (d, b, nw) not in _RECON_LAST:
        _RECON_LAST.clear()
        _RECON_LAST[(d, b, nw)] = build_recon(d, b, nw)
        _RECON_LAST[(d, b, nw)][0].memo = {}     # the construction memo is not needed for evaluation
    return _RECON_LAST[(d, b, nw)]


def run_protocol(d, b, nw, db_words, trials_idx=None, rng=None, formula=False):
    """db_words[j][v] = (b-1)-bit integer for lane j at position v.  Runs preprocessing (reference formula, checked
    against the preprocessing circuit separately), queries for every index (or a sample) and every r, the reads,
    and the reconstruction circuit (bit-sliced over all r).  Returns the number of checked (index, r) pairs."""
    Mb = 2 ** b - 1
    c, out, io = recon_cached(d, b, nw)
    tables = [(prep_tables_formula if formula else prep_tables)(d, t, b, db_words) for t in range(2)]
    order = wset_order(d)
    lj = nw.bit_length() - 1
    lbeta = (b - 2).bit_length()
    R = 2 ** d
    mask = (1 << R) - 1
    pos = {w: k for k, w in enumerate(c.inputs)}
    idx_list = []
    for beta in range(b - 1):
        for v in range(2 ** d):
            for j in range(nw):
                idx_list.append((beta, v, j))
    if trials_idx is not None:
        idx_list = (rng or random).sample(idx_list, min(trials_idx, len(idx_list)))
    checked = 0
    for beta, v, j in idx_list:
        vals = [0] * len(c.inputs)
        def setw(lit, col):
            vals[pos[lit >> 1]] = col
        for k in range(lj):
            setw(io["j"][k], mask if (j >> k) & 1 else 0)
        for k in range(d):
            setw(io["v"][k], mask if (v >> k) & 1 else 0)
        for k in range(lbeta):
            setw(io["beta"][k], mask if (beta >> k) & 1 else 0)
        # coins r over all 2^d values, bit-sliced
        for k in range(d):
            colr = sum(1 << rr for rr in range(R) if (rr >> k) & 1)
            colq = sum(1 << rr for rr in range(R) if ((rr ^ v) >> k) & 1)
            setw(io["r"][k], colr)
            setw(io["q1"][k], colq)
        for t in range(2):
            for wi, w in enumerate(order):
                for lane in range(nw):
                    tl = tables[t][lane]
                    cols = _transpose([tl[(rr if t == 0 else rr ^ v) ^ w] for rr in range(R)], b)
                    for bit in range(b):
                        setw(io["ans"][t][wi][lane][bit], cols[bit])
        got = c.evaluate(vals, [out], mask)[0]
        want = mask if (db_words[j][v] >> beta) & 1 else 0
        assert got == want, ("reconstruction", d, b, nw, beta, v, j)
        checked += R
    return checked


# ----------------------------------------------------------------------------- honest operand freedom (§4.6)


def Bform(x, y):
    """B(x, y) = |x||y| + <x, y> mod 2, the polar form of Q."""
    return (bin(x).count("1") * bin(y).count("1") + bin(x & y).count("1")) & 1


def honest_term(t, w, e, r, v):
    """Proof.md Lemma 4.6: the signed term of server t for offset w when the database is the unit word at
    position u = v XOR e (lane j), as a sign: z = sign * DB_u.  gamma = (-1)^B(q1, e), server 0 also (-1)^Q(e)."""
    q1 = r ^ v
    s = Bform(q1, e) ^ Bform(w, e)
    if t == 0:
        s ^= Qs(bin(e).count("1"))
    return -1 if s else 1


def honest_term_check(d, b, nw, positions, rng):
    """Evaluates the reconstruction circuit's signed term words on databases supported on the given positions
    (random words) and compares them, modulo 2^b - 1, with sum_u DB_u * honest_term(...) for every r."""
    Mb = 2 ** b - 1
    c, out, io = build_recon(d, b, nw)
    order = wset_order(d)
    lj = nw.bit_length() - 1
    lbeta = (b - 2).bit_length()
    R = 2 ** d
    mask = (1 << R) - 1
    pos = {w: k for k, w in enumerate(c.inputs)}
    checked = 0
    for v, j, us in positions:
        db = [[0] * R for _ in range(nw)]
        for u in us:
            db[j][u] = rng.randrange(1, 2 ** (b - 1))
        for lane in range(nw):
            if lane != j:
                db[lane] = [rng.randrange(2 ** (b - 1)) for _ in range(R)]
        tables = [prep_tables(d, t, b, db) for t in range(2)]
        vals = [0] * len(c.inputs)
        def setw(lit, col):
            vals[pos[lit >> 1]] = col
        for k in range(lj):
            setw(io["j"][k], mask if (j >> k) & 1 else 0)
        for k in range(d):
            setw(io["v"][k], mask if (v >> k) & 1 else 0)
            setw(io["r"][k], sum(1 << rr for rr in range(R) if (rr >> k) & 1))
            setw(io["q1"][k], sum(1 << rr for rr in range(R) if ((rr ^ v) >> k) & 1))
        for k in range(lbeta):
            setw(io["beta"][k], 0)
        for t in range(2):
            for wi, w in enumerate(order):
                for lane in range(nw):
                    cols = [0] * b
                    for rr in range(R):
                        word = tables[t][lane][(rr if t == 0 else rr ^ v) ^ w]
                        for bit in range(b):
                            if (word >> bit) & 1:
                                cols[bit] |= 1 << rr
                    for bit in range(b):
                        setw(io["ans"][t][wi][lane][bit], cols[bit])
        lits = [(key, lit) for key, word in io["terms"].items() for lit in word]
        got = c.evaluate(vals, [lit for _, lit in lits], mask)
        for (t, w), word in io["terms"].items():
            k0 = [i for i, (key, _) in enumerate(lits) if key == (t, w)][0]
            for rr in range(R):
                val = sum(((got[k0 + bit] >> rr) & 1) << bit for bit in range(b)) % Mb
                want = sum(db[j][u] * honest_term(t, w, u ^ v, rr, v) for u in us) % Mb
                assert val == want, ("honest term", d, b, v, j, us, t, w, rr)
                checked += 1
    return checked


_KR = {}


def kr(n, m, h):
    """K(n, m, h) = sum over x in {0,1}^n with |x| = m of (-1)^<x, y>, |y| = h (0 if m is out of range)."""
    if m < 0 or m > n:
        return 0
    key = (n, m, h)
    if key not in _KR:
        _KR[key] = kraw(n, m, h)
    return _KR[key]


def trie_node_types(d):
    """All (k, j, P) with an addition of the group-k trie at depth j with prefix weight P: both children
    {w_<j = p, w_j = 0} and {w_<j = p, w_j = 1} (restricted to the weights of group k) are nonempty."""
    G = groups(d)
    out = []
    for k, (_, ws) in enumerate(G):
        for j in range(d):
            n2 = d - j - 1
            for P in range(0, j + 1):
                A = any(0 <= a - P <= n2 for a in ws)
                B = any(0 <= a - P - 1 <= n2 for a in ws)
                if A and B:
                    out.append((k, j, P))
    return out


def trie_node_vectors(d, k, j, P):
    """Proof.md Lemma 4.7: the coefficient vectors (alpha, beta) of the two operands of a trie addition, per
    position type (pi = |e| mod 2, e_j, h'' = weight of e beyond j), with the number of positions e != 0 of the
    type.  Overall signs (gamma_e, server factor, (-1)^<p, e_<j>) are omitted: they do not change spans."""
    ws = groups(d)[k][1]
    n2 = d - j - 1
    out = []
    for pi in (0, 1):
        for ej in (0, 1):
            for h2 in range(n2 + 1):
                if j == 0 and (ej + h2) % 2 != pi:
                    continue
                copies = comb(n2, h2) * (2 ** (j - 1) if j >= 1 else 1)
                if pi == 0 and ej == 0 and h2 == 0:
                    copies -= 1                       # e = 0 is the queried position itself
                alpha = sum((-1) ** (a * pi) * kr(n2, a - P, h2) for a in ws)
                beta = sum((-1) ** (a * pi + ej) * kr(n2, a - P - 1, h2) for a in ws)
                out.append(((pi, ej, h2), copies, (alpha, beta)))
    return out


def group_kappa(d, k, h):
    """kappa_k(h) = sum over w of group k of (-1)^B(w, e), |e| = h."""
    return sum((-1) ** (a * h) * kr(d, a, h) for a in groups(d)[k][1])


def freedom_formula_check(d, stride=1):
    """Brute force at small d: for every addition of every group trie (as build_recon brackets it) and every
    position e, the operand coefficients sum_{w in child} (-1)^B(w, e) equal the closed form of
    trie_node_vectors up to the sign (-1)^<p, e_<j>>, and the type counts match; likewise kappa_k(|e|)."""
    G = groups(d)
    order = wset_order(d)
    full = 2 ** d
    checked = 0
    cnts = {}
    for k in range(len(G)):
        ws_all = [w for w in order if bin(w).count("1") in G[k][1]]
        assert sorted(ws_all) == sorted(w for w in range(full) if bin(w).count("1") in G[k][1])
        for e in range(full):
            assert sum((-1) ** Bform(w, e) for w in ws_all) == group_kappa(d, k, bin(e).count("1"))
        nodes = []
        def walk(ws, j, p):
            if len(ws) == 1:
                return
            A = [w for w in ws if not (w >> j) & 1]
            B = [w for w in ws if (w >> j) & 1]
            if not A or not B:
                walk(ws, j + 1, p | ((ws[0] >> j) & 1) << j)
                return
            nodes.append((j, p, A, B))
            walk(A, j + 1, p)
            walk(B, j + 1, p | 1 << j)
        walk(ws_all, 0, 0)
        types = set(trie_node_types(d))
        for j, p, A, B in nodes:
            P = bin(p).count("1")
            assert (k, j, P) in types
            vec = {ty: (cp, v) for ty, cp, v in trie_node_vectors(d, k, j, P)}
            if j not in cnts:
                cnt = {}
                for e in range(1, full):
                    ty = (bin(e).count("1") & 1, (e >> j) & 1, bin(e >> (j + 1)).count("1"))
                    cnt[ty] = cnt.get(ty, 0) + 1
                cnts[j] = cnt
            cnt = cnts[j]
            for e in range(1, full, stride):
                ty = (bin(e).count("1") & 1, (e >> j) & 1, bin(e >> (j + 1)).count("1"))
                sg = (-1) ** bin(p & e & ((1 << j) - 1)).count("1")
                al = sum((-1) ** Bform(w, e) for w in A)
                be = sum((-1) ** Bform(w, e) for w in B)
                assert (al, be) == (sg * vec[ty][1][0], sg * vec[ty][1][1]), ("trie formula", d, k, j, p, e)
                checked += 1
            for ty, (cp, v) in vec.items():
                assert cnt.get(ty, 0) == cp, ("type count", d, k, j, P, ty)
    return checked


def _transpose(values, width, chunk=4096):
    """Bit-sliced columns: column k has bit i equal to bit k of values[i] (values below 2^width).  Built from
    binary strings in chunks of rows (bounded memory)."""
    cols = [0] * width
    for start in range(0, len(values), chunk):
        part = values[start:start + chunk]
        rows = [format(x, "0%db" % width) for x in reversed(part)]
        bypos = ["".join(t) for t in zip(*rows)]      # bypos[j] holds bit (width - 1 - j) of every row of the chunk
        for k in range(width):
            cols[k] |= int(bypos[width - 1 - k], 2) << start
    return cols


def _span_unit(vectors, M):
    """True if the integer 2-vectors generate Z_M^2: the 2x2 minors generate the unit ideal of Z_M, that is,
    gcd(M, all minors) = 1 (proof.md Lemma 4.7).  No factorization of M is needed."""
    from math import gcd
    vs = [(x % M, y % M) for x, y in vectors]
    g = M
    for i in range(len(vs)):
        for j in range(i):
            g = gcd(g, vs[j][0] * vs[i][1] - vs[j][1] * vs[i][0])
            if g == 1:
                return True
    return False


def _gcd_unit(values, M):
    """True if gcd(M, values) = 1: some integer combination of the values is a unit modulo M."""
    from math import gcd
    g = M
    for v in values:
        g = gcd(g, v)
        if g == 1:
            return True
    return False


def freedom_check(d=50):
    """Proof.md §4.6: for every addition of the reconstruction, the honest operand pair ranges over all of
    Z_M x Z_M (the final addition: its first operand ranges over Z_M), M = 2^b - 1.  For each addition, the
    operand-coefficient vectors of the position types with at least two positions must generate Z_M^2 (_span_unit;
    for the final addition the first coordinates must generate Z_M, _gcd_unit).  Returns the number of additions."""
    M = 2 ** WB - 1
    count = 0
    # (a) trie additions
    for k, j, P in trie_node_types(d):
        vecs = [v for _, cp, v in trie_node_vectors(d, k, j, P) if cp >= 2]
        assert _span_unit(vecs, M), ("trie node", k, j, P)
        count += 1
    G = groups(d)
    K = len(G)
    # (b) server-merge additions S_k = S_k^(0) + S_k^(1): vectors kappa_k(h) ((-1)^Q(h), 1), 1 <= h <= d - 1
    for k in range(K):
        vecs = [(group_kappa(d, k, h) * (-1) ** Qs(h), group_kappa(d, k, h)) for h in range(1, d)]
        assert _span_unit(vecs, M), ("merge", k)
        count += 1
    # (c) multiply-and-sum additions: operands are linear forms in the group sums; honest group sums are
    # S = 2 DB_v kappa(0) + sum over on-cone h (1 <= h <= d - 1) of c_h 2 kappa(h), c_h free.
    hs = [h for h in range(1, d) if Qs(h) == 0]
    kap = {h: [group_kappa(d, k, h) for k in range(K)] for h in hs}
    for lam, mu, final in mul_sum_forms([Nk for Nk, _ in G], rule=phase_b_rule(d)):
        if final:
            assert _gcd_unit([sum(l * x for l, x in zip(lam, kap[h])) for h in hs], M), ("final A",)
        else:
            vecs = [(sum(l * x for l, x in zip(lam, kap[h])), sum(m_ * x for m_, x in zip(mu, kap[h]))) for h in hs]
            assert _span_unit(vecs, M), ("mul_sum", lam, mu)
        count += 1
    return count


def mul_sum_forms(Ns, b=WB, rule="inc"):
    """The operands of the additions of mul_sum as integer coefficient vectors over the group sums (mod 2^b - 1):
    yields (lam, mu, is_last)."""
    Mb = 2 ** b - 1
    copies_a, copies_b = [], []
    for gi, Nk in enumerate(Ns):
        mag = abs(Nk)
        bits = [i for i in range(mag.bit_length()) if (mag >> i) & 1]
        for k, e in enumerate(bits):
            (copies_a if k == 0 else copies_b).append((gi, e, Nk < 0))
    seq = copies_a + sorted(copies_b, key=_PHASE_B_KEYS[rule])
    total = None
    for k, (gi, e, negk) in enumerate(seq):
        vec = [0] * len(Ns)
        vec[gi] = (-(2 ** e) if negk else 2 ** e) % Mb
        if total is not None:
            yield list(total), vec, k == len(seq) - 1
            total = [(x + y) % Mb for x, y in zip(total, vec)]
        else:
            total = vec


# ----------------------------------------------------------------------------- witness certificates (§4.6)
def _sim(c, cols, mask, ov=None, base=None):
    """Bit-sliced simulation; with ov = (g, f), node g's value is replaced by f(values).  With `base` (the values
    of the unmodified circuit on the same columns), nodes before g are copied from it, since they cannot change."""
    if base is not None and ov is not None:
        val = list(base)
        start = ov[0]
    else:
        val = [0] * len(c.nodes)
        for idx, v in zip(c.inputs, cols):
            val[idx] = v
        start = 0
    for i in range(start, len(c.nodes)):
        nd = c.nodes[i]
        if nd[0] != "g":
            continue
        if ov is not None and ov[0] == i:
            val[i] = ov[1](val) & mask
            continue
        t, x, y = nd[1], val[nd[2]], val[nd[3]]
        r = 0
        if t & 1: r |= ~x & ~y
        if t & 2: r |= ~x & y
        if t & 4: r |= x & ~y
        if t & 8: r |= x & y
        val[i] = r & mask
    return val


def _word_at(val, lits, mask, k):
    return sum(((val[l >> 1] ^ (mask if l & 1 else 0)) >> k & 1) << i for i, l in enumerate(lits))


def witness_certificate(c, cols, out_words, mask, first, accept, pre=(64, 1024, 8192), only=None):
    """For every gate from node `first` on and every replacement in {0, 1, a, ~a, b, ~b} (a, b its non-constant
    inputs), finds an execution (a column k) on which accept(k, ref_words, new_words) holds, where the words are
    the integer values of out_words.  Returns the number of (gate, replacement) pairs; asserts each is found.
    The search first tries the first pre[0] columns, then the first pre[1], ..., then all columns; a witness among a
    prefix of the columns is a witness among all of them, so the result is the same as a search over all columns.
    With only (a set of (gate, replacement name)), just those pairs are checked."""
    import heapq
    fanout = [[] for _ in c.nodes]
    for i, nd in enumerate(c.nodes):
        if nd[0] == "g":
            for src in (nd[2], nd[3]):
                if src and i not in fanout[src]:
                    fanout[src].append(i)
    flat = [l for w in out_words for l in w]
    tiers = []
    for pr in pre:
        if mask.bit_length() > 2 * pr:
            m_s = (1 << pr) - 1
            tiers.append((_sim(c, [x & m_s for x in cols], m_s), m_s))
    tiers.append((_sim(c, cols, mask), mask))
    TT = [nd[1] if nd[0] == "g" else 0 for nd in c.nodes]
    XA = [nd[2] if nd[0] == "g" else 0 for nd in c.nodes]
    XB = [nd[3] if nd[0] == "g" else 0 for nd in c.nodes]
    def resim(ref, msk, g, f):
        # event-driven re-simulation from gate g: only gates with a changed input are recomputed (same values as
        # _sim(c, cols, msk, (g, f), ref), which re-evaluates every later gate)
        new = {g: f(ref) & msk}
        if new[g] == ref[g]:
            return new
        heap = list(fanout[g])
        heapq.heapify(heap)
        seen = set(heap)
        pop, push, get = heapq.heappop, heapq.heappush, new.get
        while heap:
            i = pop(heap)
            t = TT[i]
            x = get(XA[i]); x = ref[XA[i]] if x is None else x
            y = get(XB[i]); y = ref[XB[i]] if y is None else y
            if t == 8: r = x & y
            elif t == 6: r = x ^ y
            elif t == 14: r = x | y
            elif t == 9: r = ~(x ^ y) & msk
            elif t == 4: r = x & ~y
            elif t == 2: r = ~x & y
            elif t == 1: r = ~(x | y) & msk
            elif t == 7: r = ~(x & y) & msk
            else:
                r = 0
                if t & 1: r |= ~x & ~y
                if t & 2: r |= ~x & y
                if t & 4: r |= x & ~y
                if t & 8: r |= x & y
                r &= msk
            if r != ref[i]:
                new[i] = r
                for j in fanout[i]:
                    if j not in seen:
                        seen.add(j)
                        push(heap, j)
        return new
    out_pos = {}
    for wi, w in enumerate(out_words):
        for bi, l in enumerate(w):
            out_pos.setdefault(l >> 1, []).append((wi, bi))
    word_cache = [dict() for _ in tiers]
    def ref_words(ti, k):
        wc = word_cache[ti]
        if k not in wc:
            ref, msk = tiers[ti]
            wc[k] = [_word_at(ref, w, msk, k) for w in out_words]
        return wc[k]
    def found(ti, g, f):
        # the output words on column k are the reference words with the bits of the changed output nodes flipped
        ref, msk = tiers[ti]
        new = resim(ref, msk, g, f)
        changed = [(i, v ^ ref[i]) for i, v in new.items() if i in out_pos and v != ref[i]]
        diff = 0
        for _, dl in changed:
            diff |= dl
        while diff:
            k = (diff & -diff).bit_length() - 1
            diff &= diff - 1
            rw = ref_words(ti, k)
            nw_ = list(rw)
            for i, dl in changed:
                if (dl >> k) & 1:
                    for wi, bi in out_pos[i]:
                        nw_[wi] ^= 1 << bi
            if accept(k, rw, nw_):
                return True
        return False
    n = 0
    for g in range(first, len(c.nodes)):
        nd = c.nodes[g]
        if nd[0] != "g":
            continue
        reps = [("0", lambda v: 0), ("1", lambda v: -1)]
        for nm, src in (("a", nd[2]), ("b", nd[3])):
            if src:
                reps += [(nm, lambda v, s=src: v[s]), ("~" + nm, lambda v, s=src: ~v[s])]
        for nm, f in reps:
            if only is not None and (g, nm) not in only:
                continue
            ok = any(found(ti, g, f) for ti in range(len(tiers)))
            assert ok, ("no witness", g, nm)
            n += 1
    return n


def witness_parallel(c, cols, out_words, mask, first, accept_bits, pre=(64, 1024, 8192), width=1 << 16,
                     fallback=None):
    """The check of witness_certificate (every gate from node `first` on and every replacement in
    {0, 1, a, ~a, b, ~b} has a column on which the accept condition holds), by parallel fault simulation: up to
    width // K faults share one bit-sliced simulation, fault p owning columns [pK, (p + 1)K) where it is the only
    replaced gate.  accept_bits(ref, new, full) gets, for each output word, the list of bit-sliced values of its bits
    (reference and faulty) and returns the mask of the columns on which the condition holds.  The columns are tried
    in prefixes (pre) and then all; a witness in a prefix is a witness among all columns.  Returns the number of
    (gate, replacement) pairs; asserts each has a witness.  With fallback, accept_bits may be a sufficient condition
    only: the pairs it leaves are passed (as a set of (gate, replacement name)) to fallback, which checks them with
    the exact condition (and asserts)."""
    faults = []
    for g in range(first, len(c.nodes)):
        nd = c.nodes[g]
        if nd[0] != "g":
            continue
        faults += [(g, "0", 0), (g, "1", 0)]
        for nm, src in (("a", nd[2]), ("b", nd[3])):
            if src:
                faults += [(g, nm, src), (g, "~" + nm, src)]
    import heapq
    nodes = c.nodes
    gates = [i for i in range(len(nodes)) if nodes[i][0] == "g"]
    fanout = [[] for _ in nodes]
    for i in gates:
        for src in (nodes[i][2], nodes[i][3]):
            if src and i not in fanout[src]:
                fanout[src].append(i)
    Kall = mask.bit_length()
    tiers = [pr for pr in pre if Kall > 2 * pr] + [Kall]
    remaining = faults
    for ti, K in enumerate(tiers):
        if not remaining:
            break
        msk = (1 << K) - 1
        tcols = [x & msk for x in cols]
        ref = _sim(c, tcols, msk)
        left = []
        if ti == 0:
            # first tier: parallel fault simulation, up to width // K faults per pass
            P = max(1, width // K)
            for start in range(0, len(remaining), P):
                batch = remaining[start:start + P]
                R = 0
                for q in range(len(batch)):
                    R |= 1 << (q * K)
                full = msk * R
                val = [0] * len(nodes)
                for idx, v in zip(c.inputs, tcols):
                    val[idx] = v * R
                byg = {}
                for q, (g, nm, src) in enumerate(batch):
                    byg.setdefault(g, []).append((msk << (q * K), nm, src))
                for i in gates:
                    nd = nodes[i]
                    t, x, y = nd[1], val[nd[2]], val[nd[3]]
                    if t == 8: r = x & y
                    elif t == 6: r = x ^ y
                    elif t == 14: r = x | y
                    elif t == 4: r = x & ~y & full
                    elif t == 2: r = ~x & y & full
                    else:
                        r = 0
                        if t & 1: r |= ~x & ~y
                        if t & 2: r |= ~x & y
                        if t & 4: r |= x & ~y
                        if t & 8: r |= x & y
                        r &= full
                    fl = byg.get(i)
                    if fl:
                        for lm, nm, src in fl:
                            if nm == "0": fv = 0
                            elif nm == "1": fv = lm
                            elif nm[0] == "~": fv = ~val[src] & lm
                            else: fv = val[src] & lm
                            r = (r & ~lm) | fv
                    val[i] = r
                refw = [[(ref[l >> 1] ^ (msk if l & 1 else 0)) * R for l in w] for w in out_words]
                neww = [[val[l >> 1] ^ (full if l & 1 else 0) for l in w] for w in out_words]
                acc = accept_bits(refw, neww, full)
                for q, fa in enumerate(batch):
                    if not (acc >> (q * K)) & msk:
                        left.append(fa)
        else:
            # later tiers: one fault at a time, event-driven re-simulation of the gates whose inputs change, over the
            # columns in chunks of CH, starting at the chunk where the previous fault found its witness (the
            # systematic candidates are ordered by bit position, as are the gates); all chunks are tried before a
            # fault is left without a witness
            CH = 2048
            nch = (K + CH - 1) // CH
            pos = 0
            for fa in remaining:
                g, nm, src = fa
                ok = False
                for step in range(nch):
                    ci = (pos + step) % nch
                    off = ci * CH
                    cm = (1 << min(CH, K - off)) - 1
                    cache = {}
                    def rv(i):
                        v = cache.get(i)
                        if v is None:
                            v = (ref[i] >> off) & cm
                            cache[i] = v
                        return v
                    if nm == "0": fv = 0
                    elif nm == "1": fv = cm
                    elif nm[0] == "~": fv = ~rv(src) & cm
                    else: fv = rv(src)
                    new = {g: fv}
                    if fv != rv(g):
                        heap = list(fanout[g])
                        heapq.heapify(heap)
                        seen = set(heap)
                        while heap:
                            i = heapq.heappop(heap)
                            nd = nodes[i]
                            t = nd[1]
                            x = new[nd[2]] if nd[2] in new else rv(nd[2])
                            y = new[nd[3]] if nd[3] in new else rv(nd[3])
                            r = 0
                            if t & 1: r |= ~x & ~y
                            if t & 2: r |= ~x & y
                            if t & 4: r |= x & ~y
                            if t & 8: r |= x & y
                            r &= cm
                            if r != rv(i):
                                new[i] = r
                                for j in fanout[i]:
                                    if j not in seen:
                                        seen.add(j)
                                        heapq.heappush(heap, j)
                    else:
                        continue
                    refw = [[rv(l >> 1) ^ (cm if l & 1 else 0) for l in w] for w in out_words]
                    neww = [[(new[l >> 1] if (l >> 1) in new else rv(l >> 1)) ^ (cm if l & 1 else 0) for l in w]
                            for w in out_words]
                    if accept_bits(refw, neww, cm):
                        ok = True
                        pos = ci
                        break
                if not ok:
                    left.append(fa)
        remaining = left
    if remaining and fallback is not None:
        fallback({(g, nm) for g, nm, src in remaining})
        remaining = []
    assert not remaining, ("no witness", remaining[:3])
    return len(faults)


def acc_residue_change(ref, new, full):
    """Columns on which some output word changes its residue modulo 2^b - 1 (it changes, and not between the two
    words 0...0 and 1...1 of the residue 0)."""
    acc = 0
    for rw, nw in zip(ref, new):
        ch = zr = orr = zn = on = 0
        zr = orr = zn = on = full
        for x, y in zip(rw, nw):
            ch |= x ^ y
            zr &= ~x; orr &= x; zn &= ~y; on &= y
        acc |= ch & ~((zr | orr) & (zn | on))
    return acc & full


def acc_pow2_change(ref, new, full):
    """Columns on which the single output word changes its value modulo M = 2^b - 1 by +-2^j for some j (a unit of
    Z_M, as 2 is invertible): Delta = new - ref (one's-complement subtraction, bit-sliced) has exactly one bit set or
    exactly one bit clear (b >= 3)."""
    rw, nw = ref[0], new[0]
    c = 0
    s = []
    for x, y in zip(nw, rw):
        ny = ~y & full
        s.append(x ^ ny ^ c)
        c = (x & ny) | (c & (x ^ ny))
    cc = c                                       # end-around carry
    one = two = zone = ztwo = 0
    for bit in s:
        t = bit ^ cc
        cc = bit & cc
        two |= one & t
        one |= t
        tz = ~t & full
        ztwo |= zone & tz
        zone |= tz
    return ((one & ~two) | (zone & ~ztwo)) & full


def acc_bit_change(ref, new, full):
    """Columns on which some output bit changes."""
    acc = 0
    for rw, nw in zip(ref, new):
        for x, y in zip(rw, nw):
            acc |= x ^ y
    return acc & full


def acc_ext_change(ref, new, full):
    """Columns on which the extracted value ext(x) (x if its top bit is 0, else 0) of the single output word
    changes: some bit x_beta AND NOT x_top, beta below the top, differs."""
    rw, nw = ref[0], new[0]
    nr, nn = ~rw[-1], ~nw[-1]
    acc = 0
    for x, y in zip(rw[:-1], nw[:-1]):
        acc |= (x & nr) ^ (y & nn)
    return acc & full


def _unit(x, Mb):
    from math import gcd
    return gcd(x % Mb, Mb) == 1


KM_GAP = 12   # systematic carry-chain candidates 2^k - 1 - 2^m use k - m <= KM_GAP or m <= 3 (Lemma 4.8)


def certificates(rng, ncand=1000, parts=("C1", "C2", "C3", "C4", "C5")):
    """Proof.md Lemma 4.8 (C1-C5), at the exact word size b = WB."""
    b = WB
    Mb = 2 ** b - 1
    top = (1 << (b - 1)) - 1
    total = 0
    def km_pairs():
        # the (k, m) of the systematic carry-chain candidates 2^k - 1 [- 2^m]: m = None, and 0 <= m < k with
        # k - m <= KM_GAP or m <= 3, in priority order (k, None), (k, k - 1), (k, 0), the rest.  The order only decides
        # which candidates witness_certificate tries first.
        allp = [(k, None) for k in range(b + 1)] + [(k, k - 1) for k in range(1, b + 1)]
        allp += [(k, 0) for k in range(2, b + 1)]
        allp += [(k, m) for k in range(b + 1) for m in range(1, k - 1) if k - m <= KM_GAP or m <= 3]
        return allp
    def cols_of(vecs, widths, shuffle=False):
        # column k of word wi: bit i is bit k of vecs[i][wi].  With shuffle, the executions are put in a fixed
        # pseudo-random order (the same set), so that the prefixes tried first by witness_certificate are mixed.
        vecs = list(vecs)
        if shuffle:
            random.Random(len(vecs)).shuffle(vecs)
        cols = []
        for wi, wd in enumerate(widths):
            cols += _transpose([vec[wi] & ((1 << wd) - 1) for vec in vecs], wd)
        return cols
    def free_word():
        x = rng.choice([rng.getrandbits(b), (1 << rng.randrange(b + 1)) - 1, Mb ^ ((1 << rng.randrange(b + 1)) - 1),
                        1 << rng.randrange(b), Mb ^ (1 << rng.randrange(b)), rng.getrandbits(rng.randrange(1, b + 1))])
        return x if x not in (0, Mb) else 1
    # C1: one's-complement adder on two free nonzero operands; the value of the sum changes by a unit of Z_M
    c = Circuit()
    A = [c.input() for _ in range(b)]
    B = [c.input() for _ in range(b)]
    first = len(c.nodes)
    out = add_mod(c, A, B)
    def carry_pairs(n):
        # pairs whose integer sum is (2^k - 1 [- 2^m]) [+ 2^b]: exercise every carry and incrementer chain
        out_ = []
        while len(out_) < n:
            k = rng.randrange(b + 1)
            m = rng.randrange(k) if k and rng.random() < 0.6 else None
            st = (1 << k) - 1 - ((1 << m) if m is not None else 0) + (rng.randrange(2) << b)
            lo, hi = max(0, st - Mb), min(st, Mb)
            if lo > hi:
                continue
            a = rng.randint(lo, hi)
            if a in (0, Mb) or st - a in (0, Mb):
                continue
            out_.append((a, st - a))
        return out_
    def carry_pairs_all():
        # one pair for every integer sum (2^k - 1 [- 2^m]) [+ 2^b], 0 <= m < k <= b: every carry/incrementer chain
        out_ = []
        for k, m in km_pairs():
                for top in (0, 1):
                    st = (1 << k) - 1 - ((1 << m) if m is not None else 0) + (top << b)
                    lo, hi = max(1, st - Mb + 1), min(st - 1, Mb - 1)
                    if lo > hi:
                        continue
                    for _ in range(4):
                        a = rng.randint(lo, hi)
                        if a not in (0, Mb) and st - a not in (0, Mb):
                            out_.append((a, st - a))
                            break
        return out_
    vecs = [(free_word(), free_word()) for _ in range(ncand // 2)] + carry_pairs(ncand - ncand // 2) + carry_pairs_all()
    if "C1" in parts:
      cols1 = cols_of(vecs, (b, b))
      acc1 = lambda k, r, nw_: _unit(nw_[0] - r[0], Mb)
      # bit-sliced search for a change by +-2^j (a unit); the pairs without one are checked with the exact condition
      total += witness_parallel(c, cols1, [out], (1 << len(vecs)) - 1, first, acc_pow2_change,
                                fallback=lambda rest: witness_certificate(c, cols1, [out], (1 << len(vecs)) - 1, first,
                                                                          acc1, only=rest))
    # C2: butterfly (a + b, a - b) on two free nonzero operands; the pair of output values changes
    c = Circuit()
    A = [c.input() for _ in range(b)]
    B = [c.input() for _ in range(b)]
    first = len(c.nodes)
    p, m = butterfly(c, A, B)
    allp = carry_pairs_all()
    vecs = ([(free_word(), free_word()) for _ in range(ncand // 3)] + carry_pairs(ncand // 3)
            + [(x, Mb ^ y) for x, y in carry_pairs(ncand - 2 * (ncand // 3))]     # a - b = a + ~b chains
            + allp + [(x, Mb ^ y) for x, y in allp])
    if "C2" in parts:
      total += witness_parallel(c, cols_of(vecs, (b, b)), [p, m], (1 << len(vecs)) - 1, first, acc_residue_change)
    # C3: the stage-1 butterflies of build_prep_lane, for the four sign patterns of their two input words (server 0
    # negates DB_v when Q(v) = 1; server 1 never), on (b - 1)-bit database words: the pair of output values changes
    for sa in [sa_ for sa_ in (0, 1) if "C3" in parts or "C3.%d" % sa_ in parts]:
        for sy in (0, 1):
            c = Circuit()
            a = [c.input() for _ in range(b - 1)] + [FALSE]
            y = [c.input() for _ in range(b - 1)] + [FALSE]
            first = len(c.nodes)
            if sa:
                a = word_neg(a)
            if sy:
                y = word_neg(y)
            if a[b - 1] == TRUE:
                p, m = butterfly(c, word_neg(a), y)
                o1, o2 = word_neg(m), word_neg(p)
            else:
                o1, o2 = butterfly(c, a, y)
            top = (1 << (b - 1)) - 1
            def dbw():
                return rng.choice([rng.getrandbits(b - 1), 0, top, 1 << rng.randrange(b - 1),
                                   (1 << rng.randrange(b)) - 1 & top, top ^ (1 << rng.randrange(b - 1))])
            nc3 = 4 * ncand
            vecs = [(dbw(), dbw()) for _ in range(nc3 // 4)]
            while len(vecs) < nc3:                    # pairs with a prescribed sum or difference (carry chains)
                k = rng.randrange(b + 1)
                st = (1 << k) - 1
                if k and rng.random() < 0.5:
                    st -= 1 << rng.randrange(k)
                st += rng.choice((0, 0, Mb))
                x = rng.randint(0, top)
                cand = [yv for yv in (st - x, x - st, x + top - st, st - x - top, x - st + Mb) if 0 <= yv <= top]
                if cand:
                    vecs.append((x, rng.choice(cand)))
            for k, mm in km_pairs():                  # every prescribed sum/difference systematically
                    for extra in (0, Mb):
                        st = (1 << k) - 1 - ((1 << mm) if mm is not None else 0) + extra
                        for _ in range(8):
                            x = rng.randint(0, top)
                            cand = [yv for yv in (st - x, x - st, x + top - st, st - x - top, x - st + Mb)
                                    if 0 <= yv <= top]
                            if cand:
                                vecs.append((x, rng.choice(cand)))
                                break
            for k in range(b + 1):                    # x + y, x - y, y - x equal to 2^k + e, e in {-2, -1, 0, 1}
                for e in (-2, -1, 0, 1):
                    t = (1 << k) + e
                    for rel in range(3):
                        for _ in range(8):
                            x = rng.randint(0, top)
                            yv = t - x if rel == 0 else (x - t if rel == 1 else x + t)
                            if 0 <= yv <= top:
                                vecs.append((x, yv) if rel < 2 else (x, yv))
                                break
            total += witness_parallel(c, cols_of(vecs, (b - 1, b - 1)), [o1, o2], (1 << len(vecs)) - 1, first,
                                      acc_residue_change)
    for d_c4 in (PARAMS if "C4" in parts else ()):
        # C4: the final addition (Lemma 4.3) and the rotation by rho, at every listed d: operands A and B = rotr(R, rho) - A,
        # both nonzero, R in [0, 2^(b-1)) the queried word.  Witness: the extracted bits (x_beta AND NOT x_(b-1), beta < b - 1)
        # of the result pattern differ for some beta.
        rho = rot_amount(d_c4, b)
        pfix = (b - 1 - rho) % b
        c = Circuit()
        A = [c.input() for _ in range(b)]
        B = [c.input() for _ in range(b)]
        first = len(c.nodes)
        res = rotl(add_mod(c, A, B, fixed_bit=pfix), rho)
        vecs = []
        nc4 = 4 * ncand
        top = (1 << (b - 1)) - 1
        while len(vecs) < nc4:
            R = rng.choice([rng.getrandbits(b - 1), 1 << rng.randrange(b - 1), (1 << rng.randrange(b)) - 1 & top,
                            top ^ (1 << rng.randrange(b - 1)), 0])
            Tv = ((R >> rho) | (R << (b - rho))) & Mb
            if rng.random() < 0.5:
                Av = free_word()
                Bv = (Tv - Av) % Mb
            else:
                Bv = free_word()
                Av = (Tv - Bv) % Mb
            if Av in (0, Mb) or Bv in (0, Mb):
                continue
            vecs.append((Av, Bv))
        # systematic: one operand on every carry pattern 2^k - 1 [- 2^m] (either side), the other completing a
        # valid result
        for k, mm in km_pairs():
                st = (1 << k) - 1 - ((1 << mm) if mm is not None else 0)
                for side in (0, 1):
                    for _ in range(8):
                        R = rng.choice([rng.getrandbits(b - 1), top, 0, 1 << rng.randrange(b - 1)])
                        Tv = ((R >> rho) | (R << (b - rho))) & Mb
                        Xv = st if rng.random() < 0.5 else st ^ Mb
                        Yv = (Tv - Xv) % Mb
                        Av, Bv = (Xv, Yv) if side == 0 else (Yv, Xv)
                        if Av not in (0, Mb) and Bv not in (0, Mb):
                            vecs.append((Av, Bv))
                            break
        # systematic: the integer sum A + B on every carry pattern (2^k - 1 [- 2^m]) [+ 2^b], with random bits
        # above bit k, kept when the result has its fixed bit 0 (a valid execution)
        for k, mm in km_pairs():
            for topc in (0, 1):
                for _ in range(8):
                    hb = (rng.getrandbits(b) << (k + 1)) & Mb if rng.random() < 0.5 else 0
                    st = (1 << k) - 1 - ((1 << mm) if mm is not None else 0) + hb + (topc << b)
                    rv = (st & Mb) + (st >> b)
                    if rv >= Mb or (rv >> pfix) & 1:
                        continue
                    lo, hi = max(1, st - Mb + 1), min(st - 1, Mb - 1)
                    if lo > hi:
                        continue
                    Av = rng.randint(lo, hi)
                    vecs.append((Av, st - Av))
                    break
        nc4 = len(vecs)
        def valid_change(k, r, nw_):
            # the extraction outputs x_beta AND NOT x_(b-1) for any pattern x (C5 builds exactly this): some beta differs
            ext = lambda x: 0 if x >> (b - 1) else x
            return ext(r[0]) != ext(nw_[0])
        total += witness_parallel(c, cols_of(vecs, (b, b)), [res], (1 << nc4) - 1, first, acc_ext_change)
    # C5: the extraction (beta decoder, selection, top-bit test) on every valid word pattern class and every beta
    if "C5" not in parts:
        return total
    c = Circuit()
    LB = (b - 2).bit_length()
    bb = [c.input() for _ in range(LB)]
    res = [c.input() for _ in range(b)]
    first = len(c.nodes)
    bo = decoder(c, bb, set(range(b - 1)))
    z = None
    for k in range(b - 1):
        term = c.AND(bo[k], res[k])
        z = term if z is None else c.OR(z, term)
    out = c.AND(z, neg(res[b - 1]))
    # for each beta: the words 1...1, 0, 0 1...1, the single bit and single hole at beta, at its decoder neighbours
    # beta ^ 2^i, and at 16 random positions, and 4 random words
    vecs = []
    for be in range(b - 1):
        ks = {be} | {be ^ (1 << i) for i in range(LB)} | {rng.randrange(b - 1) for _ in range(16)}
        ws = [Mb, 0, top] + [rng.getrandbits(b - 1) for _ in range(4)]
        for k in sorted(ks):
            if k < b - 1:
                ws += [1 << k, top ^ (1 << k)]
        vecs += [(be, wd) for wd in ws]
    total += witness_parallel(c, cols_of(vecs, (LB, b), shuffle=True), [[out]], (1 << len(vecs)) - 1, first,
                              acc_bit_change)
    return total


# ----------------------------------------------------------------------------- small-case tests
def zero_pattern(d, t, x):
    """Lemma 4.10: the word server t stores at x when its lane's database is all zero is 1...1 (returned 1) or
    0...0 (returned 0): 1...1 iff Q(|x|) = 0, except x = 0 on server 1 (0...0) and x = e_1 on server 0 (1...1)."""
    if t == 1 and x == 0:
        return 0
    if t == 0 and x == 2:
        return 1
    return 1 - Qs(bin(x).count("1"))


def decoder_kappa(d, s):
    """Proof.md §4.6 item 6 (ii): kappa = 2^rho * sum over the terms (t, w) whose zero-database word is 1...1, of N_|w|, for a
    query with v = 0 and |r| = s (so q_0 = q_1 = r) avoiding the exceptions of zero_pattern; returned mod M."""
    Mb = 2 ** WB - 1
    N, e = coefficients(d)
    rho = rot_amount(d)
    L = ell(d)
    tot = 0
    for a in range(d + 1):
        if not (a <= L or a >= d - L + 1):
            continue
        for i in range(max(0, a - (d - s)), min(a, s) + 1):        # |r & w| = i
            h = s + a - 2 * i
            assert h >= 2, ("exception reachable", d, s)
            if Qs(h) == 0:
                tot += 2 * N[a] * comb(s, i) * comb(d - s, a - i)    # both servers
    return pow(2, rho, Mb) * tot % Mb


def decoder_delta(d, s):
    """Proof.md §4.6 item 6 (ii): the least delta in [1, 2^(b-1)) such that the faulty residue delta (1 - kappa) is a valid
    word value (below 2^(b-1)) different from delta."""
    Mb = 2 ** WB - 1
    f = (1 - decoder_kappa(d, s)) % Mb
    for dl in range(1, 2 ** (WB - 1)):
        rp = dl * f % Mb
        if rp < 2 ** (WB - 1) and rp != dl:
            return dl
    raise AssertionError("no decoder witness")


def decoder_check(rng):
    """Proof.md §4.6 item 6 and Lemma 4.10 mechanically: (a) the lane decoder Dec(log2 NW) as built has no single-gate replacement that
    leaves all NW outputs unchanged on all NW lane indices; (b) zero_pattern equals the words the preprocessing
    circuit stores for the zero database (d = 2..10 at b = 5, d = 2, 4 at b = WB); (c) at d = 6, b = WB the
    reconstruction circuit on the lane words W^D OR W^0 (D = delta e_v; tables from the formula, prep_tables_formula)
    outputs the bits of delta (1 - kappa); at every listed d (s = d/2) the
    residue delta (1 - kappa) with delta = decoder_delta(d, d/2) is valid and differs from delta (DECODER_WITNESS)."""
    checked = 0
    c = Circuit()
    LJ = (NW - 1).bit_length()
    jb = [c.input() for _ in range(LJ)]
    first = len(c.nodes)
    oh = decoder(c, jb)
    cols = [sum(1 << j for j in range(NW) if (j >> k) & 1) for k in range(LJ)]
    checked += witness_certificate(c, cols, [oh], (1 << NW) - 1, first, lambda k, r, nw_: r[0] != nw_[0])
    Mb = 2 ** WB - 1
    for d, s in [(6, 3), (10, 5)] + [(dd, dd // 2) for dd in PARAMS]:
        kap = decoder_kappa(d, s)
        assert kap != 0, ("kappa", d)
        dl = decoder_delta(d, s)
        rp = dl * (1 - kap) % Mb
        assert 1 <= dl < 2 ** (WB - 1) and rp < 2 ** (WB - 1) and rp != dl, ("decoder witness residue", d, s)
        checked += 1
    for dd in PARAMS:
        assert (decoder_delta(dd, dd // 2), decoder_kappa(dd, dd // 2)) == DECODER_WITNESS[dd], ("decoder witness", dd)
    d, b = 6, WB
    kap = decoder_kappa(d, 3)
    dl = decoder_delta(d, 3)
    want = dl * (1 - kap) % Mb
    c, out, io = recon_cached(d, b, 2)
    order = wset_order(d)
    full = 2 ** d
    v = 0
    dbD = [dl if u == v else 0 for u in range(full)]
    tabs = [prep_tables_formula(d, t, b, [dbD, [0] * full]) for t in range(2)]
    _PREP.clear()
    rs = [r for r in range(full) if bin(r).count("1") == 3]
    pos = {w: k for k, w in enumerate(c.inputs)}
    lbeta = (b - 2).bit_length()
    # executions (r, beta), bit-sliced over beta, one r at a time (bounded memory)
    nb = b - 1
    blk = (1 << nb) - 1
    for r in rs:
        cols = [0] * len(c.inputs)
        def orcol(lit, colmask):
            cols[pos[lit >> 1]] |= colmask
        for k in range(d):
            if (v >> k) & 1: orcol(io["v"][k], blk)
            if (r >> k) & 1: orcol(io["r"][k], blk)
            if ((r ^ v) >> k) & 1: orcol(io["q1"][k], blk)
        for t in range(2):
            for wi, w in enumerate(order):
                wd = tabs[t][0][r ^ w] | tabs[t][1][r ^ w]       # lane 0 (selected) OR lane 1 (extra); lane-1 inputs 0
                for bit in range(b):
                    if (wd >> bit) & 1: orcol(io["ans"][t][wi][0][bit], blk)
        for beta in range(nb):
            for k in range(lbeta):
                if (beta >> k) & 1: orcol(io["beta"][k], 1 << beta)
        got = c.evaluate(cols, [out], blk)[0]
        for beta in range(nb):
            exp = 0 if want >> (b - 1) else (want >> beta) & 1
            assert (got >> beta) & 1 == exp, ("decoder witness", r, beta)
            checked += 1
    del c, out, io, cols, got
    _RECON_LAST.clear()
    for d in (2, 4, 6, 8, 10):
        for b in ((5, WB) if d <= 4 else (5,)):
            for t in (0, 1):
                tab = prep_tables(d, t, b, [[0] * 2 ** d])[0]
                for x in range(2 ** d):
                    assert tab[x] == (2 ** b - 1) * zero_pattern(d, t, x), ("zero pattern", d, t, b, x)
                    checked += 1
            _PREP.clear()
    return checked


def value_check(c, outs, cols, mask):
    """Value-level padding test of rules §5 kind 3 on a set of executions (bit-sliced input columns): returns the
    reachable gates whose value is constant, or equal or complementary to another reachable node's value."""
    reach = c.reachable(outs)
    val = [0] * len(c.nodes)
    for idx, v in zip(c.inputs, cols):
        val[idx] = v
    for i, nd in enumerate(c.nodes):
        if nd[0] == "g":
            t, x, y = nd[1], val[nd[2]], val[nd[3]]
            r = 0
            if t & 1: r |= ~x & ~y
            if t & 2: r |= ~x & y
            if t & 4: r |= x & ~y
            if t & 8: r |= x & y
            val[i] = r & mask
    seen, bad = {}, []
    for i in sorted(reach):
        v = val[i]
        if c.nodes[i][0] == "g" and v in (0, mask):
            bad.append(("constant", i))
            continue
        key = min(v, v ^ mask)
        if key in seen:
            if c.nodes[i][0] == "g":
                bad.append(("duplicate", i, seen[key]))
        else:
            seen[key] = i
    return bad


def recon_columns(d, b, nw, dbs, idx_per_db, rng):
    """Input columns of the reconstruction circuit over executions (database, index, every r), with the answers
    read from the tables that the preprocessing circuit itself produces."""
    c, out, io = build_recon(d, b, nw)
    pos = {n: k for k, n in enumerate(c.inputs)}
    order = wset_order(d)
    lj, lb = nw.bit_length() - 1, (b - 2).bit_length()
    cols, K = [0] * len(c.inputs), 0
    idx_all = [(be, v, j) for be in range(b - 1) for v in range(2 ** d) for j in range(nw)]
    for db in dbs:
        tables = [prep_tables(d, t, b, db) for t in range(2)]
        idxs = idx_all if idx_per_db is None else rng.sample(idx_all, idx_per_db)
        for be, v, j in idxs:
            for r in range(2 ** d):
                bit = 1 << K
                K += 1
                def put(lit, on):
                    if on:
                        cols[pos[lit >> 1]] |= bit
                for k in range(lj): put(io["j"][k], (j >> k) & 1)
                for k in range(d):
                    put(io["v"][k], (v >> k) & 1); put(io["r"][k], (r >> k) & 1); put(io["q1"][k], ((r ^ v) >> k) & 1)
                for k in range(lb): put(io["beta"][k], (be >> k) & 1)
                for t in range(2):
                    q = r if t == 0 else r ^ v
                    for wi, w in enumerate(order):
                        for lane in range(nw):
                            word = tables[t][lane][q ^ w]
                            for bb in range(b): put(io["ans"][t][wi][lane][bb], (word >> bb) & 1)
    return c, out, cols, (1 << K) - 1


def small_case_test(verbose=False, part=None):
    """All of proof.md §7 except the certificates (run with them by RUNS).  part = 1 runs (a)-(f), part = 2 the rest; None both."""
    checked = 0
    if part in (None, 1):
        checked += _sct_part1()
    if part in (None, 2):
        checked += _sct_part2()
    return checked


def _sct_part1():
    rng = random.Random(20261230)
    checked = 0
    # (a) the decoding identity (exact, over Q) for every d = 2 (mod 4) up to the listed points
    for d in range(6, max(PARAMS) + 1, 4):
        coefficients(d)
        checked += 1
    # (d0) the reconstruction closed form (Lemma 4.4) vs the builder at d = 10, b = WB // 2, one lane: the largest
    # circuit of the test, built first while memory is unfragmented (at b = WB it alone would take about 370 MB of
    # the 512 MB sandbox)
    c, out, _ = build_recon(10, WB // 2, 1)
    assert c.size([out]) == gr_closed_form(10, WB // 2, 1), ("GR", 10, WB // 2, 1)
    checked += 1
    del c, out
    # (b) preprocessing circuits: closed-form lane count, and output = direct formula modulo 2^b - 1
    for b in (3, 4, 8, WB):
        for sb in (0, 1):
            assert stage1_butterfly_gates(0, sb, b) == 11 * b - 18, ("stage 1", b, sb)
        assert butterfly_gates(b) == 13 * b - 8 and adder_gates(b) == 7 * b - 4
    for b in (3, 4, 8, WB):
        for d in (2, 4, 6):
            if b >= 8 and d > 4:
                continue
            for t in (0, 1):
                _PREP.clear()
                c, outs = build_prep_lane(d, t, b)
                flat = [l for wd in outs for l in wd]
                assert c.size(flat) == glane(d, t, b), ("glane", d, t, b, c.size(flat), glane(d, t, b))
                c.memo = {}
                _PREP[(d, t, b)] = (c, flat)            # prep_tables below evaluates this same circuit
                del c
                dbs = [[0] * 2 ** d, [2 ** (b - 1) - 1] * 2 ** d]
                for v in range(2 ** d):
                    one = [0] * 2 ** d; one[v] = 1; dbs.append(one)
                for _ in range(8):
                    dbs.append([rng.randrange(2 ** (b - 1)) for _ in range(2 ** d)])
                got = prep_tables(d, t, b, dbs)
                for k in range(len(dbs)):
                    ref = prep_reference(d, t, dbs[k], b)
                    for x in range(2 ** d):
                        assert got[k][x] % (2 ** b - 1) == ref[x], ("prep", d, t, b, k, x)
                        checked += 1
    # (c) value-level padding scan of the preprocessing circuit on every database (d = 2, b = 3, 4, 5)
    for b in (3, 4, 5):
        for t in (0, 1):
            c, outs = build_prep_lane(2, t, b)
            flat = [l for wd in outs for l in wd]
            nin = len(c.inputs)
            cols = [sum(((e >> k) & 1) << e for e in range(2 ** nin)) for k in range(nin)]
            assert value_check(c, flat, cols, (1 << 2 ** nin) - 1) == [], ("prep scan", b, t)
            checked += 2 ** nin
    # (d) the reconstruction closed form (proof.md Lemma 4.4) vs the builder
    for d, bs, nws in ((10, (3, 4, 8), (1, 2, 4, 8)), (14, (3, 4, 8), (1, 2, 4))):
        for b in bs:
            for nw in nws:
                c, out, _ = build_recon(d, b, nw)
                assert c.size([out]) == gr_closed_form(d, b, nw), ("GR", d, b, nw)
                checked += 1
                del c
    # (f) value-level padding scan of the reconstruction circuit (d = 6, b = 5, two lanes; d = 10, b = 5)
    rng = random.Random(0)      # own seed: the sampled executions do not depend on WB
    for d, b, nw, nrand, nunit, per in ((6, 5, 2, 3, 4, 24), (10, 5, 1, 2, 2, 12)):
        dbs = [[[0] * 2 ** d for _ in range(nw)]]
        for _ in range(nrand):
            dbs.append([[rng.randrange(2 ** (b - 1)) for _ in range(2 ** d)] for _ in range(nw)])
        for _ in range(nunit):
            db = [[0] * 2 ** d for _ in range(nw)]
            db[rng.randrange(nw)][rng.randrange(2 ** d)] = rng.randrange(1, 2 ** (b - 1))
            dbs.append(db)
        c, out, cols, mask = recon_columns(d, b, nw, dbs, per, rng)
        assert value_check(c, [out], cols, mask) == [], ("recon scan", d, b, nw)
        checked += mask.bit_length()
        _PREP.clear()
    # (e) whole protocol: every r, every index (or a sample), answers from the preprocessing circuit's tables
    for d, b, nw, ndb, sample in ((6, 3, 2, 3, None), (6, 5, 1, 2, None), (10, 3, 2, 1, 24), (6, WB, 2, 1, 32)):
        dbs = [[[0] * 2 ** d for _ in range(nw)]]
        for _ in range(ndb):
            dbs.append([[rng.randrange(2 ** (b - 1)) for _ in range(2 ** d)] for _ in range(nw)])
        for db in dbs:
            checked += run_protocol(d, b, nw, db, sample, rng, formula=(b == WB))
        _PREP.clear()
    # (m) §4.6 item 6 and Lemma 4.10: lane decoder, zero-database words, and the decoder witness at d = 6, b = WB
    checked += decoder_check(random.Random(3))
    _PREP.clear()
    _RECON_LAST.clear()
    return checked


def _sct_part2():
    rng = random.Random(20261231)
    checked = 0
    # (g) the bit-extraction stage at b = WB (b - 1 valid values of beta, (b - 2).bit_length()-bit decoder)
    c = Circuit()
    LB = (WB - 2).bit_length()
    bb = [c.input() for _ in range(LB)]
    res = [c.input() for _ in range(WB)]
    bo = decoder(c, bb, set(range(WB - 1)))
    z = None
    for k in range(WB - 1):
        term = c.AND(bo[k], res[k])
        z = term if z is None else c.OR(z, term)
    out = c.AND(z, neg(res[WB - 1]))
    # every beta, on the words 1...1 and 0, the single bits and holes at beta and at 16 random positions, and 48
    # random words
    top_ = 2 ** (WB - 1) - 1
    ex = []
    for be in range(WB - 1):
        ks = {be} | {rng.randrange(WB - 1) for _ in range(16)}
        ws = [2 ** WB - 1, 0] + [rng.getrandbits(WB - 1) for _ in range(48)]
        for k in sorted(ks):
            ws += [1 << k, top_ ^ (1 << k)]
        ex += [(be, wd) for wd in ws]
    cols = _transpose([be for be, wd in ex], LB) + _transpose([wd for be, wd in ex], WB)
    assert value_check(c, [out], cols, (1 << len(ex)) - 1) == []
    vals = c.evaluate(cols, [out], (1 << len(ex)) - 1)[0]
    for i, (be, wd) in enumerate(ex):
        want = 0 if wd == 2 ** WB - 1 else (wd >> be) & 1
        assert (vals >> i) & 1 == want
    checked += len(ex)
    # (i) Lemma 4.6 on the circuit itself: signed term words on databases supported on few positions
    rng2 = random.Random(5)
    checked += honest_term_check(6, 5, 2, [(5, 0, [5]), (5, 1, [7]), (9, 1, [10, 1, 40]), (0, 0, [63, 12]),
                                           (17, 0, [46])], rng2)
    checked += honest_term_check(10, 5, 1, [(100, 0, [97]), (3, 0, [3, 700, 1000])], rng2)
    _PREP.clear()
    # (j) Lemma 4.7's closed forms against brute force (d = 10 every position, d = 14 every 37th position)
    checked += freedom_formula_check(10) + freedom_formula_check(14, 37)
    # (k) §4.6: honest operand freedom of every addition at every listed d
    for d in PARAMS:
        checked += freedom_check(d)
    # (n) Part H: the split-download reconstruction (count, values, witnesses)
    checked += half_check(random.Random(11))
    # (l) Lemma 4.8: witness certificates at b = WB are run separately (RUNS), to keep
    # each initial run within the 120 s limit
    # (h) Lemma 4.5: the multiply-and-sum phase has no output-level redundant gate, exhaustively over free group sums
    for (Ns, bw), rule in [(x, r) for x in (([1, 1], 6), ([3, 1], 6), ([-5, 3], 6), ([11, -4, 1], 5), ([7, -3, 5], 5),
                                         ([-15, 1], 7)) for r in sorted(_PHASE_B_KEYS)]:
        c = Circuit()
        sums = [[c.input() for _ in range(bw)] for _ in Ns]
        first = len(c.nodes)
        tot = mul_sum(c, sums, Ns, rule=rule)
        nv = 2 ** (bw * len(Ns))
        mask = (1 << nv) - 1
        cols = [sum(1 << j for j in range(nv) if (j >> k) & 1) for k in range(bw * len(Ns))]
        Mw = 2 ** bw - 1
        vals = c.evaluate(cols, tot, mask)
        for j in range(nv):
            got = sum(((vals[k] >> j) & 1) << k for k in range(bw)) % Mw
            want = sum(N * ((j >> (bw * gi)) & Mw) for gi, N in enumerate(Ns)) % Mw
            assert got == want, ("mul_sum value", Ns, bw, j)
        assert modm_odc(c, cols, tot, mask, bw, first) == [], ("mul_sum redundancy", Ns, bw, rule)
        checked += nv
    return checked


# ----------------------------------------------------------------------------- the cost theorem (§5)
# Labels of the structured theorem (proof.md §0): one family for the submission's two constructions.
FAMILY = "hybrid-quadric-cone-split-download"
VARIANT_QC = "quadric-cone-ones-complement-1024"
VARIANT_HALF = "split-download-4KiB"


# ----------------------------------------------------------------------------- split download `half` (proof.md Part H)
def half_GR(w=W):
    """Split-download reconstruction (proof.md §H.3): the one-hot decoder of the log2(w) offset bits (recursive
    halving, decoder_gates), two selections OR_k (e_k AND A_k) of 2w - 1 gates each, and a 3-gate multiplexer by
    the top index bit.  At w = 32768: 33236 + 131070 + 3 = 164309."""
    return decoder_gates((w - 1).bit_length()) + 2 * (2 * w - 1) + 3


def build_recon_half(w):
    """Inputs: offset o (log2 w bits, LSB first), top bit t, A1 (w bits, server 1's block), A2 (w bits, server 2's
    block).  Output (t ? A2 : A1)[o]."""
    assert w >= 4 and w & (w - 1) == 0
    c = Circuit()
    ob = [c.input() for _ in range((w - 1).bit_length())]
    tb = c.input()
    A1 = [c.input() for _ in range(w)]
    A2 = [c.input() for _ in range(w)]
    first = len(c.nodes)
    e = decoder(c, ob)
    def select(A):
        y = None
        for k in range(w):
            term = c.AND(e[k], A[k])
            y = term if y is None else c.OR(y, term)
        return y
    y1, y2 = select(A1), select(A2)
    out = c.OR(c.AND(tb, y2), c.AND(neg(tb), y1))
    return c, out, dict(o=ob, t=tb, A1=A1, A2=A2, first=first)


def half_check(rng):
    """Proof.md §H.3-H.4: gate count of build_recon_half against half_GR (w = 4 .. 32768); correctness on every
    (offset, top bit) with structured and random blocks (w = 4, 16, 64); and, at w = 4, 16, 64, a witness execution
    for every (gate, replacement) pair in {0, 1, a, ~a, b, ~b} (witness_certificate)."""
    checked = 0
    wb = 4
    while wb <= W:
        c, out, io = build_recon_half(wb)
        assert c.size([out]) == half_GR(wb), ("half GR", wb)
        checked += 1
        wb *= 4 if wb < 64 else 8
    for wb in (4, 16, 64):
        c, out, io = build_recon_half(wb)
        lo = (wb - 1).bit_length()
        blocks = [0, (1 << wb) - 1] + [1 << k for k in range(wb)] + [((1 << wb) - 1) ^ (1 << k) for k in range(wb)]
        blocks += [rng.getrandbits(wb) for _ in range(8)]
        ex = []
        for o in range(wb):
            for t in (0, 1):
                for X in blocks:
                    Y = blocks[rng.randrange(len(blocks))]
                    ex.append((o, t, X, Y))
                    ex.append((o, t, Y, X))
        pos = {nd: k for k, nd in enumerate(c.inputs)}
        cols = [0] * len(c.inputs)
        for i, (o, t, X, Y) in enumerate(ex):
            bit = 1 << i
            for k in range(lo):
                if (o >> k) & 1: cols[pos[io["o"][k] >> 1]] |= bit
            if t: cols[pos[io["t"] >> 1]] |= bit
            for k in range(wb):
                if (X >> k) & 1: cols[pos[io["A1"][k] >> 1]] |= bit
                if (Y >> k) & 1: cols[pos[io["A2"][k] >> 1]] |= bit
        mask = (1 << len(ex)) - 1
        val = c.evaluate(cols, [out], mask)[0]
        for i, (o, t, X, Y) in enumerate(ex):
            assert (val >> i) & 1 == (((Y if t else X) >> o) & 1), ("half value", wb, i)
        checked += len(ex)
        checked += witness_certificate(c, cols, [[out]], mask, io["first"], lambda k, r, nw_: r[0] != nw_[0])
    return checked


def half_point(w=W):
    s = dict(S=w, R=1, B=1, U=w, GA=0, GP=0, Cq=0, Ca=w)
    return dict(family=FAMILY, variant=VARIANT_HALF, params=dict(half=1, w=w), source_stated=True,
                n0=2 * w, servers=[dict(s), dict(s)], GQ=0, GR=half_GR(w), kc="perfect", kp="perfect")


def point(d, w=W):
    if d not in PARAMS:
        raise ValueError("the theorem (proof.md §0) is stated for d in {42, 50, 54} only")
    size = wset_size(d)
    base = dict(S=w * 2 ** d, R=size, B=size, U=w * size, GA=d, Cq=d, Ca=w * size)
    s0 = dict(base, GP=NW * glane(d, 0))
    s1 = dict(base, GP=NW * glane(d, 1))
    return dict(family=FAMILY, variant=VARIANT_QC, params=dict(d=d, b=WB, words=NW),
                source_stated=True, n0=(WB - 1) * NW * 2 ** d, servers=[s0, s1],
                GQ=d, GR=gr_closed_form(d), kc="perfect", kp="perfect")


PARAMS = [42, 50, 54]

# Nominated direct sums per grid size k (n = 10^k), rules.md §5.3 (proof.md §6):
#  - 12 copies of qc50 and one qc54 cover 10^21 within S <= 1.1n;
#  - 6932 copies of qc42 and 30046211661472 copies of half cover 10^21 within S <= n.
# (Copies of qc50 alone, 28, and of qc54 alone, 2, are the board's automatic copies conversions.)
NOMINATED_DIRECT_SUMS = {21: [{"x": "qc50", "a": 12, "y": "qc54", "b": 1},
                              {"x": "qc42", "a": 6932, "y": "half", "b": 30046211661472}]}


def nominated_direct_sums(k=21):
    return [dict(ds) for ds in NOMINATED_DIRECT_SUMS.get(int(k), [])]


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(d, w) for d in PARAMS] + [half_point(w)]


def point_id(p):
    return "half" if p["params"].get("half") else f"qc{p['params']['d']}"


# --- Yukon llm-verifier Docker initial_runs entrypoint (stdin JSON -> stdout JSON) ---
def _yukon_entrypoint():
    import json as _json, sys as _sys
    raw = _sys.stdin.read().strip()
    if not raw:
        for p in native_points():
            for s in p["servers"]:
                Wv = W * s["R"] + s["GA"]
                print(p["params"], "n0=%d" % p["n0"], "W=%d" % Wv, "S=%d" % s["S"],
                      "C=%d" % (s["Cq"] + s["Ca"]), "L=%d" % (p["GQ"] + p["GR"]), "P=%d" % (s["S"] + s["GP"]))
        return
    req = _json.loads(raw)
    mode = req.get("mode")
    if mode in ("small_case_test", "certificates"):
        part, cparts = RUNS[mode]
        checked = small_case_test(part=part) if part else 0
        n = certificates(random.Random(1), parts=cparts)
        print(_json.dumps({"mode": mode, "passed": True, "small_case_test_part": part, "checked": checked,
                           "certificates": {"passed": True, "parts": list(cparts), "pairs": n}}))
    elif mode == "size":
        # the size run also carries certificate parts (RUNS), to keep every run within 120 s
        n3 = certificates(random.Random(1), parts=RUNS["size"][1])
        k = int(req["k"])
        out = []
        for p in native_points():
            s1, s2 = p["servers"][0], p["servers"][1]
            out.append({
                "id": point_id(p),
                "n0": str(p["n0"]),
                "s1": [str(s1[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "s2": [str(s2[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "gq": str(p["GQ"]), "gr": str(p["GR"]),
                "kc": "p", "kp": "p",
            })
        print(_json.dumps({"mode": "size", "k": k, "count": len(out), "pts": out, "direct_sums": nominated_direct_sums(k),
                           "certificates": {"passed": True, "parts": list(RUNS["size"][1]), "pairs": n3}}))
    else:
        raise ValueError(f"unknown mode: {mode}")


# The three initial runs (each within the 120 s limit and the 512 MB sandbox): small_case_test() part 1 or 2
# (proof.md §7), and a share of Lemma 4.8's certificates (C3.0 / C3.1: C3 with server 0's first word unsigned /
# signed); together they run all of small_case_test() and all of C1-C5.
RUNS = {"small_case_test": (1, ("C5", "C1")), "certificates": (2, ("C3.0", "C4")), "size": (None, ("C3.1", "C2"))}


if __name__ == "__main__":
    _yukon_entrypoint()
