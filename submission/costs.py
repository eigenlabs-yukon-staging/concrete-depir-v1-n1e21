"""Exact cost script for the XOR-triangle two-server PIR (`tri-xor-4KiB`) with a split-download companion point.

Standard library only, exact integers, deterministic. Every count is a closed form in the parameters (no
procedure-defined counts). The circuits below are built only to test those closed forms: small_case_test() builds
each circuit at small parameters, checks its gate count against the closed form, and evaluates it on every valid
input against a direct computation of the stated function. It also runs end-to-end protocol tests with exact
correctness and exact privacy-distance checks.

Points (w = 32768 = 4 KiB blocks):
  tri_t<t>  (t even, t >= 128): n0 = 3w. Server 1 stores X0, X1, X2; server 2 stores X1^X2, X2^X0, X0^X1.
            Each server reads one block at an address equal to its 2 query bits (0 answer gates).
            eps_c = 0, eps_p = 2^-t.
  half      : n0 = 2w split download (server 1 stores X0, server 2 stores Y0), perfect.
"""
from math import comb

W = 32768
LOGW = 15
ZERO, ONE = -1, -2


class Circuit:
    def __init__(self):
        self.nodes = []
        self.memo = {}
        self.inputs = []

    def input(self):
        self.nodes.append(("in",))
        idx = len(self.nodes) - 1
        self.inputs.append(idx)
        return idx

    def NOT(self, a):
        if a == ZERO:
            return ONE
        if a == ONE:
            return ZERO
        node = self.nodes[a]
        if node[0] == "not":
            return node[1]
        key = ("not", a)
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return self.memo[key]

    def gate(self, table, a, b):
        f = lambda x, y: (table >> (2 * x + y)) & 1
        consts = {ZERO: 0, ONE: 1}
        if a in consts and b in consts:
            return ONE if f(consts[a], consts[b]) else ZERO
        if a in consts or b in consts:
            if a in consts:
                x = consts[a]; g0, g1 = f(x, 0), f(x, 1); w = b
            else:
                y = consts[b]; g0, g1 = f(0, y), f(1, y); w = a
            if g0 == g1:
                return ONE if g0 else ZERO
            return w if (g0, g1) == (0, 1) else self.NOT(w)
        if a == b:
            g0, g1 = f(0, 0), f(1, 1)
            if g0 == g1:
                return ONE if g0 else ZERO
            return a if (g0, g1) == (0, 1) else self.NOT(a)
        na, nb = self.nodes[a], self.nodes[b]
        if (na[0] == "not" and na[1] == b) or (nb[0] == "not" and nb[1] == a):
            if na[0] == "not" and na[1] == b:
                w, g0, g1 = b, f(1, 0), f(0, 1)
            else:
                w, g0, g1 = a, f(0, 1), f(1, 0)
            if g0 == g1:
                return ONE if g0 else ZERO
            return w if (g0, g1) == (0, 1) else self.NOT(w)
        if a > b:
            a, b = b, a
            table = sum(((table >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if table in (0b1100, 0b0011, 0b1010, 0b0101):
            if table == 0b1100: return a
            if table == 0b0011: return self.NOT(a)
            if table == 0b1010: return b
            return self.NOT(b)
        if table == 0:
            return ZERO
        if table == 0b1111:
            return ONE
        key = ("g", table, a, b)
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return self.memo[key]

    def AND(self, a, b): return self.gate(0b1000, a, b)
    def OR(self, a, b): return self.gate(0b1110, a, b)
    def XOR(self, a, b): return self.gate(0b0110, a, b)
    def XNOR(self, a, b): return self.gate(0b1001, a, b)

    def MUX(self, s, a, b):
        return self.XOR(a, self.AND(s, self.XOR(a, b)))

    def size(self, outputs):
        seen, stack = set(), [o for o in outputs if o >= 0]
        while stack:
            v = stack.pop()
            if v in seen:
                continue
            seen.add(v)
            node = self.nodes[v]
            if node[0] == "g":
                stack += [u for u in node[2:] if u >= 0]
            elif node[0] == "not":
                if node[1] >= 0:
                    stack.append(node[1])
        return sum(1 for v in seen if self.nodes[v][0] != "in")

    def evaluate(self, values, outputs):
        val = {ZERO: 0, ONE: 1}
        for idx, v in zip(self.inputs, values):
            val[idx] = v
        for i, node in enumerate(self.nodes):
            if node[0] == "g":
                val[i] = (node[1] >> (2 * val[node[2]] + val[node[3]])) & 1
            elif node[0] == "not":
                val[i] = 1 - val[node[1]]
        return [val[o] for o in outputs]


def full_decoder(c, bits):
    d = len(bits)
    assert d >= 2
    b0, b1 = bits[0], bits[1]
    cur = [c.gate(0b0001, b1, b0), c.gate(0b0010, b1, b0), c.gate(0b0100, b1, b0), c.gate(0b1000, b1, b0)]
    for lv in range(2, d):
        bl = bits[lv]
        cur = [c.gate(0b0100, w, bl) for w in cur] + [c.gate(0b1000, w, bl) for w in cur]
    return cur


# ----------------------------------------------------------------------------- closed forms
def tri_GQ(t):
    """Query circuit: t leaf gates, (t/2 - 1) six-gate mod-3 adders, one final six-gate adder and one OR."""
    return 4 * t + 1


def tri_GR(w=W):
    """Reconstruction: full decoder (2w - 4), two selections (2w - 1 each), one AND and one XOR."""
    return 6 * w - 4


def half_GR(w=W):
    """Split download reconstruction: decoder (2w - 4), two selections (2w - 1 each), 3-gate multiplexer."""
    return 6 * w - 3


def tri_valid_t(t):
    return t >= 2 and t % 2 == 0


def tri_point(t, w=W):
    if not (tri_valid_t(t) and t >= 128):
        raise ValueError("tri_point needs even t >= 128 (eps_p = 2^-t <= 2^-128)")
    s1 = dict(S=3 * w, R=1, B=1, U=w, GA=0, GP=0, Cq=2, Ca=w)
    s2 = dict(S=3 * w, R=1, B=1, U=w, GA=0, GP=3 * w, Cq=2, Ca=w)
    return dict(family="xor-triangle", variant="tri-xor-4KiB", params=dict(t=t, w=w), source_stated=True,
                n0=3 * w, servers=[s1, s2], GQ=tri_GQ(t), GR=tri_GR(w), kc="perfect", kp=t)


def half_point(w=W):
    s = dict(S=w, R=1, B=1, U=w, GA=0, GP=0, Cq=0, Ca=w)
    return dict(family="xor-triangle", variant="tri-xor-4KiB", params=dict(half=1, w=w), source_stated=True,
                n0=2 * w, servers=[dict(s), dict(s)], GQ=0, GR=half_GR(w), kc="perfect", kp="perfect")


T_PARAMS = [128]


def all_native_points(w=W):
    return [("tri_t%d" % t, tri_point(t, w)) for t in T_PARAMS] + [("half", half_point(w))]


def native_points(grid_sizes=None, cap=None, w=W):
    return [p for _, p in all_native_points(w)]


# Nominated direct sums (rules.md section 5.3) per grid size k (n = 10^k).
# n = 10^21: n / w = 30517578125000000 = 3a + 2, so a triangle units and one split unit cover n exactly,
# with S = n - w <= n.
NOMINATED_DIRECT_SUMS = {
    21: [{"x": "tri_t128", "a": 10172526041666666, "y": "half", "b": 1}],
}


def nominated_direct_sums(k=21):
    return [dict(ds) for ds in NOMINATED_DIRECT_SUMS.get(int(k), [])]


# ----------------------------------------------------------------------------- circuits (built for the tests)
def mod3_add(c, a, b):
    """a, b, result encode v in {0, 1, 2} as (v0, v1) = ([v = 1], [v = 2]) (never (1, 1)). Six gates.
    Returns (s0, s1, e, d) with e = a0 ^ b0, d = a1 ^ b1."""
    e = c.XOR(a[0], b[0])
    d = c.XOR(a[1], b[1])
    s0 = c.gate(0b0010, d, c.OR(e, a[1]))      # ~d & (e | a1)
    s1 = c.gate(0b0010, e, c.OR(d, a[0]))      # ~e & (d | a0)
    return s0, s1, e, d


def build_query(t):
    """Inputs: c0, c1 (chunk index c = c0 + 2 c1 in {0, 1, 2}), coins z_0..z_{t-1}.
    Outputs: q1 = (r0, r1) with r = (sum_j z_j 2^j) mod 3; q2 = (s0, s1) with s = (-c - r) mod 3; u = [r != c]."""
    assert tri_valid_t(t)
    c = Circuit()
    c0, c1 = c.input(), c.input()
    z = [c.input() for _ in range(t)]
    level = [(c.gate(0b0100, z[2 * i], z[2 * i + 1]), c.gate(0b0100, z[2 * i + 1], z[2 * i])) for i in range(t // 2)]
    while len(level) > 1:
        nxt = []
        for i in range(0, len(level) - 1, 2):
            s0, s1, _, _ = mod3_add(c, level[i], level[i + 1])
            nxt.append((s0, s1))
        if len(level) % 2:
            nxt.append(level[-1])
        level = nxt
    r0, r1 = level[0]
    s0, s1, e, d = mod3_add(c, (c1, c0), (r1, r0))   # (-c) + (-r): negation mod 3 swaps the two encoding bits
    u = c.OR(e, d)
    return c, [r0, r1], [s0, s1], u


def build_preprocess2():
    """One bit position of server 2: (x0, x1, x2) -> (x1^x2, x2^x0, x0^x1). Three gates."""
    c = Circuit()
    x = [c.input() for _ in range(3)]
    return c, [c.XOR(x[1], x[2]), c.XOR(x[2], x[0]), c.XOR(x[0], x[1])]


def _select(c, ec, blk):
    acc = c.AND(ec[0], blk[0])
    for i in range(1, len(blk)):
        acc = c.OR(acc, c.AND(ec[i], blk[i]))
    return acc


def build_reconstruct_tri(w):
    """Inputs: o (log2 w bits), u, A1 (w bits), A2 (w bits). Output A1[o] ^ (u & A2[o])."""
    assert w >= 4 and w & (w - 1) == 0
    c = Circuit()
    ob = [c.input() for _ in range((w - 1).bit_length())]
    u = c.input()
    A1 = [c.input() for _ in range(w)]
    A2 = [c.input() for _ in range(w)]
    ec = full_decoder(c, ob)
    return c, c.XOR(_select(c, ec, A1), c.AND(u, _select(c, ec, A2)))


def build_reconstruct_half(w):
    """Inputs: o (log2 w bits), b, X0 (w bits), Y0 (w bits). Output (b ? Y0 : X0)[o]."""
    assert w >= 4 and w & (w - 1) == 0
    c = Circuit()
    ob = [c.input() for _ in range((w - 1).bit_length())]
    b = c.input()
    X0 = [c.input() for _ in range(w)]
    Y0 = [c.input() for _ in range(w)]
    ec = full_decoder(c, ob)
    return c, c.MUX(b, _select(c, ec, X0), _select(c, ec, Y0))


# ----------------------------------------------------------------------------- bit-sliced exhaustive evaluation
def eval_all(c, outputs):
    """Evaluate the circuit on all 2^k assignments of its k inputs at once. Assignment number v gives input j
    the value of bit j of v. Returns each output as a 2^k-bit integer."""
    k = len(c.inputs)
    N = 1 << k
    full = (1 << N) - 1
    val = {ZERO: 0, ONE: full}
    for j, idx in enumerate(c.inputs):
        block = (1 << (1 << j)) - 1
        pat = 0
        period = 1 << (j + 1)
        for start in range(1 << j, N, period):
            pat |= block << start
        val[idx] = pat
    for i, node in enumerate(c.nodes):
        if node[0] == "g":
            x, y, tb = val[node[2]], val[node[3]], node[1]
            r = 0
            if tb & 1: r |= ~x & ~y
            if tb & 2: r |= ~x & y
            if tb & 4: r |= x & ~y
            if tb & 8: r |= x & y
            val[i] = r & full
        elif node[0] == "not":
            val[i] = ~val[node[1]] & full
    return [val[o] for o in outputs], N


def _bits_list(x, N):
    """The N low bits of x as a list (bit v at position v)."""
    s = bin(x)[2:].zfill(N)
    return [int(ch) for ch in reversed(s[-N:])]


# ----------------------------------------------------------------------------- small-case tests
def small_case_test():
    checked = 0
    # 1. mod-3 adder on all 9 valid input pairs, 6 gates.
    c = Circuit()
    a = (c.input(), c.input()); b = (c.input(), c.input())
    s0, s1, e, d = mod3_add(c, a, b)
    assert c.size([s0, s1]) == 6
    enc = {0: (0, 0), 1: (1, 0), 2: (0, 1)}
    for x in range(3):
        for y in range(3):
            got = c.evaluate(list(enc[x]) + list(enc[y]), [s0, s1])
            assert tuple(got) == enc[(x + y) % 3]
            checked += 1
    # 2. Query circuit: exact gate count, every valid input (c in {0,1,2}, every coin vector), exact privacy distance.
    for t in (2, 4, 6, 8, 10, 12):
        cq, q1, q2, u = build_query(t)
        assert cq.size(q1 + q2 + [u]) == tri_GQ(t), (t, cq.size(q1 + q2 + [u]))
        outs, N = eval_all(cq, q1 + q2 + [u])
        outs = [_bits_list(o, N) for o in outs]
        dist1 = {}; dist2 = {}
        for cv in range(3):
            d1 = [0, 0, 0, 0]; d2 = [0, 0, 0, 0]
            for zv in range(1 << t):
                v = cv | (zv << 2)
                r = zv % 3
                got = [o[v] for o in outs]
                assert got[0] + 2 * got[1] == r
                s = (-cv - r) % 3
                assert got[2] + 2 * got[3] == s
                assert got[4] == (1 if r != cv else 0)
                d1[got[0] + 2 * got[1]] += 1; d2[got[2] + 2 * got[3]] += 1
                checked += 1
            dist1[cv] = d1; dist2[cv] = d2
        for cv in range(3):
            for cw in range(3):
                assert dist1[cv] == dist1[cw]                      # server 1 view: identical
                tv2 = sum(abs(x - y) for x, y in zip(dist2[cv], dist2[cw]))   # = 2 * 2^t * TV
                assert tv2 == (0 if cv == cw else 2)               # TV = 2^-t exactly
                checked += 1
    # 3. Server 2 preprocessing (per bit position): 3 gates, all 8 inputs.
    cp, po = build_preprocess2()
    assert cp.size(po) == 3
    for v in range(8):
        x = [(v >> j) & 1 for j in range(3)]
        assert cp.evaluate(x, po) == [x[1] ^ x[2], x[2] ^ x[0], x[0] ^ x[1]]
        checked += 1
    # 4. Reconstruction circuits: exact counts and every input (bit-sliced, w = 4 and 8).
    for w in (4, 8):
        lw = (w - 1).bit_length()
        cr, ro = build_reconstruct_tri(w)
        assert cr.size([ro]) == tri_GR(w)
        (o,), N = eval_all(cr, [ro])
        o = _bits_list(o, N)
        for v in range(N):
            ov = v & (w - 1); uv = (v >> lw) & 1
            a1 = (v >> (lw + 1 + ov)) & 1; a2 = (v >> (lw + 1 + w + ov)) & 1
            assert o[v] == a1 ^ (uv & a2)
        checked += N
        ch, ho = build_reconstruct_half(w)
        assert ch.size([ho]) == half_GR(w)
        (o,), N = eval_all(ch, [ho])
        o = _bits_list(o, N)
        for v in range(N):
            ov = v & (w - 1); bv = (v >> lw) & 1
            x0 = (v >> (lw + 1 + ov)) & 1; y0 = (v >> (lw + 1 + w + ov)) & 1
            assert o[v] == (y0 if bv else x0)
        checked += N
    for w in (16, 32):
        assert build_reconstruct_tri(w)[0].size([build_reconstruct_tri(w)[1]]) == tri_GR(w)
        assert build_reconstruct_half(w)[0].size([build_reconstruct_half(w)[1]]) == half_GR(w)
        checked += 2
    # 5. End-to-end triangle protocol through the built circuits: every index, every coin vector, and (by linearity
    #    of the output in the database for fixed index and coins) every database via the zero and unit databases.
    for w, t in ((4, 2), (4, 4), (4, 6), (8, 2)):
        lw = (w - 1).bit_length()
        cq, q1, q2, u = build_query(t)
        cp, po = build_preprocess2()
        cr, ro = build_reconstruct_tri(w)
        n0 = 3 * w
        dbs = [[0] * n0] + [[1 if j == k else 0 for j in range(n0)] for k in range(n0)]
        for x in dbs:
            X = [x[k * w:(k + 1) * w] for k in range(3)]
            DS1 = X
            DS2 = [[0] * w for _ in range(3)]
            for col in range(w):
                y = cp.evaluate([X[0][col], X[1][col], X[2][col]], po)
                for s in range(3):
                    DS2[s][col] = y[s]
            for i in range(n0):
                ov, cv = i % w, i // w
                for zv in range(1 << t):
                    zb = [(zv >> j) & 1 for j in range(t)]
                    qo = cq.evaluate([cv & 1, cv >> 1] + zb, q1 + q2 + [u])
                    a1 = DS1[qo[0] + 2 * qo[1]]          # server 1: one read at address q1 (0 gates)
                    a2 = DS2[qo[2] + 2 * qo[3]]          # server 2: one read at address q2 (0 gates)
                    out = cr.evaluate([(ov >> j) & 1 for j in range(lw)] + [qo[4]] + a1 + a2, [ro])[0]
                    assert out == x[i]
                    checked += 1
    # 6. End-to-end split download (w = 4, 8): every index, every database via linearity.
    for w in (4, 8):
        lw = (w - 1).bit_length()
        ch, ho = build_reconstruct_half(w)
        n0 = 2 * w
        for k in range(-1, n0):
            x = [1 if j == k else 0 for j in range(n0)]
            for i in range(n0):
                out = ch.evaluate([(i % w >> j) & 1 for j in range(lw)] + [i // w] + x[:w] + x[w:], [ho])[0]
                assert out == x[i]
                checked += 1
    return checked


def _yukon_entrypoint():
    import json as _json, sys as _sys
    raw = _sys.stdin.read().strip()
    if not raw:
        for pid, p in all_native_points():
            s = p["servers"][0]
            print(pid, "n0=%d" % p["n0"], "W=%d" % (W * s["R"] + s["GA"]), "S=%d" % s["S"])
        print("nominated_direct_sums:", NOMINATED_DIRECT_SUMS)
        return
    req = _json.loads(raw)
    mode = req.get("mode")
    if mode == "small_case_test":
        print(_json.dumps({"mode": "small_case_test", "passed": True, "checked": small_case_test()}))
    elif mode == "size":
        k = int(req["k"])
        out = []
        for pid, p in all_native_points():
            s1, s2 = p["servers"][0], p["servers"][1]
            out.append({
                "id": pid,
                "n0": str(p["n0"]),
                "s1": [str(s1[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "s2": [str(s2[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "gq": str(p["GQ"]), "gr": str(p["GR"]),
                "kc": "p" if p["kc"] == "perfect" else str(p["kc"]),
                "kp": "p" if p["kp"] == "perfect" else str(p["kp"]),
            })
        print(_json.dumps({"mode": "size", "k": k, "count": len(out), "pts": out,
                           "direct_sums": nominated_direct_sums(k)}))
    else:
        raise ValueError("unknown mode: %r" % (mode,))


if __name__ == "__main__":
    _yukon_entrypoint()
