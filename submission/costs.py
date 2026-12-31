"""Cost script for Half-Cube finite-difference two-server PIR (m = 2D - 1, 4 KiB records, rules.md rev 6.4).

Standard library only, exact integers, deterministic. It evaluates exactly the cost theorem of proof.md (§5)
for every odd D >= 5 (m = 2D - 1, r = (D - 1) / 2, k = w = 32768 copies), storing ONLY the upper half-cube
{y in {0, 1}^m : |y| >= D} of size 2^(m - 1) blocks via the complement-pair bijection
phi(y) = (y_0 XNOR y_{m-1}, ..., y_{m-2} XNOR y_{m-1}) onto {0, 1}^(m - 1).

Parameters: odd integer D >= 5, m = 2D - 1, r = (D - 1) / 2, k = w = 32768 copies.
    n0 = w * C(m, D)
    per server (both identical):
      S = w * 2^(m - 1),  R = B = V(m, r),  U = w * V(m, r),
      GA = 2 * (m - 1),  GP = w * Z(m, D),  Cq = m,  Ca = w * V(m, r)
    client:
      GQ = Q_comp(m, D - 1)   (complement-subset unranking + m XNORs, §4.3; counted by build_query)
      GR = sum_{s=2..r} C(m, s) + 2 * (14*r^2 + 4*r + G_dp(m, D)) + 2*(V(m, r) - 1) + w*(4*V(m, r) - 1) + 3*(w - 1)
    errors: perfect correctness, perfect privacy.
"""
from itertools import combinations
from math import comb

W = 32768
ZERO, ONE = -1, -2


def V(m, r):
    return sum(comb(m, s) for s in range(r + 1)) if r >= 0 else 0


def Z(m, D):
    """Gates of the subset zeta transform from the degree-D layer to all |y| >= D (§4.1)."""
    return sum(
        comb(m - p - 1, t - 1) * (2 ** p - V(p, D - t))
        for p in range(m)
        for t in range(1, min(D, m - p) + 1)
    )


def G_dp(m, D):
    """Exact gate count of the monotone 2-gate weight-threshold DP for all 1 <= |E| <= r (§4.4)."""
    r = (D - 1) // 2
    return 2 * sum(
        comb(p, s - 1) * (2 * min(r - s, m - 1 - p) + 1)
        for s in range(1, r + 1)
        for p in range(s - 1, m)
    )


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


def bits_of(value, width):
    return [(value >> p) & 1 for p in range(width)]


IV_CAP = 8
BLOCK_CAP = 4


def _max_masked_on_interval(a, b, clear_mask):
    if clear_mask == 0:
        return b
    best = b & ~clear_mask
    for k in range(b.bit_length() - 1, -1, -1):
        if (b >> k) & 1:
            cand = (b & ~((1 << (k + 1)) - 1)) | ((1 << k) - 1)
            if cand >= a:
                v = cand & ~clear_mask
                if v > best:
                    best = v
    return best


def _check_multistep_r4b(p, t, j, const, cap_t):
    low = const & ((1 << j) - 1)
    if low == 0:
        return False
    s_min = (const & ~((1 << j) - 1)) + (1 << j)
    if s_min + (1 << j) < cap_t:
        return False
    lo = s_min - const
    hi = min(cap_t - 1, s_min + low - 1) - const
    if hi >= (1 << j):
        return False
    pp, tt = p - 1, t - 1
    while tt >= 1 and pp >= 0:
        c_next = comb(pp, tt)
        if lo < c_next or hi >= (1 << j):
            return False
        if tt == 1:
            return True
        rc_next = comb(pp, tt - 1)
        rw_next = max(1, (rc_next - 1).bit_length()) if rc_next > 1 else 0
        if rw_next <= j:
            return True
        lo -= c_next
        hi -= c_next
        pp -= 1
        tt -= 1
    return False


def build_unrank(c, s_wires, m, Dc, _trace_out=None, _branch_counts=None):
    """Uniform structural circuit for unranking a Dc-subset of [m] in colex order (for 3 <= Dc <= (m - 1) / 2,
    so m - Dc >= 5 > 4 and Rule 5b never fires; physical state flags T are exact one-hot [t* == t] for all t >= 1)."""
    ZERO_L, ONE_L = (ZERO, 0), (ZERO, 1)

    def _hit(name):
        if _branch_counts is not None:
            _branch_counts[name] = _branch_counts.get(name, 0) + 1

    def merge_iv_c(iv):
        if not iv:
            return []
        iv = sorted(iv)
        out = [list(iv[0])]
        for a, b in iv[1:]:
            if a <= out[-1][1] + 1:
                if b > out[-1][1]:
                    out[-1][1] = b
            else:
                out.append([a, b])
        res = [(a, b) for a, b in out]
        if len(res) > IV_CAP:
            _hit("iv_hull_collapse")
            return [(res[0][0], res[-1][1])]
        return res

    def mod_iv_c(iv, mod):
        out = []
        for a, b in iv:
            if b - a + 1 >= mod:
                return [(0, mod - 1)]
            ra, rb = a % mod, b % mod
            if ra <= rb:
                out.append((ra, rb))
            else:
                out.append((ra, mod - 1))
                out.append((0, rb))
        return merge_iv_c(out)

    def split_blocks_c(iv, width, fn):
        out = []
        step = 1 << width
        for a, b in iv:
            k, ke = a >> width, b >> width
            if ke - k > BLOCK_CAP:
                _hit("block_hull_collapse")
                out.append((k << width, ((ke + 1) << width) - 1))
                continue
            while k <= ke:
                off = k << width
                out.extend(fn(off, max(a - off, 0), min(b - off, step - 1)))
                k += 1
        return merge_iv_c(out)

    def lgate(table, a, b, allow_neg_out=True):
        wa, na = a
        wb, nb = b
        if na:
            table = sum(((table >> (2 * (1 - x) + y)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if nb:
            table = sum(((table >> (2 * x + (1 - y))) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if wa == ZERO and wb == ZERO:
            return ONE_L if (table & 1) else ZERO_L
        if wa == ZERO:
            g0, g1 = table & 1, (table >> 1) & 1
            return (ONE_L if g0 else ZERO_L) if g0 == g1 else ((wb, 0) if (g0, g1) == (0, 1) else (wb, 1))
        if wb == ZERO:
            g0, g1 = table & 1, (table >> 2) & 1
            return (ONE_L if g0 else ZERO_L) if g0 == g1 else ((wa, 0) if (g0, g1) == (0, 1) else (wa, 1))
        if wa == wb:
            g0, g1 = table & 1, (table >> 3) & 1
            return (ONE_L if g0 else ZERO_L) if g0 == g1 else ((wa, 0) if (g0, g1) == (0, 1) else (wa, 1))
        if wa > wb:
            wa, wb = wb, wa
            table = sum(((table >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if table == 0:
            return ZERO_L
        if table == 15:
            return ONE_L
        if table == 0b1100:
            return (wa, 0)
        if table == 0b0011:
            return (wa, 1)
        if table == 0b1010:
            return (wb, 0)
        if table == 0b0101:
            return (wb, 1)
        if allow_neg_out and (table & 1):
            return (c.gate(table ^ 15, wa, wb), 1)
        return (c.gate(table, wa, wb), 0)

    T = {Dc: ONE_L}
    bus_iv = {Dc: [(0, comb(m, Dc) - 1)]}
    pending_shifts = {Dc: frozenset()}
    s = [(w, 0) for w in s_wires]
    member_lits = [ZERO_L] * m

    for p in range(m - 1, -1, -1):
        max_cap = max(comb(p + 1, t) for t in T)
        w_s = max(1, (max_cap - 1).bit_length()) if max_cap > 1 else 0
        s = s[:w_s]
        bus_iv = (
            {t: mod_iv_c(iv, 1 << w_s) for t, iv in bus_iv.items() if t == 0 or t in T}
            if w_s > 0
            else {t: [(0, 0)] for t in bus_iv if t == 0 or t in T}
        )
        if _trace_out is not None:
            _trace_out.append((p, dict(T), list(s), {k: list(v) for k, v in bus_iv.items()},
                               dict(pending_shifts), w_s))

        incs, new_s_terms = {}, []
        for t, Tt in T.items():
            if Tt == ZERO_L:
                continue
            const = comb(p, t)
            if const == 0:
                _hit("const_zero")
                incs[t] = Tt
                continue
            cap_t = comb(p + 1, t)
            if const >= cap_t:
                continue
            w_t = min(len(s), max(1, (cap_t - 1).bit_length()))
            rem_cap = comb(p, t - 1)
            rem_w = max(1, (rem_cap - 1).bit_length()) if rem_cap > 1 else 0
            neg = (1 << (w_t + 1)) - const

            has_pend_t = bool(pending_shifts.get(t))
            carry, carries, skipped_mask = ZERO_L, [], 0
            for j in range(w_t):
                kb = (neg >> j) & 1
                carries.append((carry, kb))
                if not has_pend_t and kb == 1 and ((const >> j) & 1) == 0 and j >= rem_w:
                    hi_prefix = const & ~((1 << (j + 1)) - 1)
                    if (hi_prefix | (1 << j)) >= cap_t:
                        skipped_mask |= 1 << j
                        _hit("rule3_cap_prefix_skip")
                        continue
                _hit("carry_kb1" if kb else "carry_kb0")
                carry = lgate(0b1110, s[j], carry) if kb else lgate(0b1000, s[j], carry)

            can_omit = True
            mod_wt = 1 << w_t
            for t2, iv_raw in bus_iv.items():
                if t2 == t:
                    continue
                iv2 = mod_iv_c(iv_raw, mod_wt)
                if max((_max_masked_on_interval(a, b_v, skipped_mask) for a, b_v in iv2), default=-1) < const:
                    continue
                if t == 1 and t2 > 0:
                    const2 = comb(p, t2)
                    if const2 == 0 or (const2 <= const and min(len(s), max(1, (comb(p + 1, t2) - 1).bit_length())) >= w_t):
                        _hit("rule5_t1_dom")
                        continue
                can_omit = False
                break
            _hit("rule5_unguarded" if can_omit else "rule5_guarded")
            inc = carry if can_omit else lgate(0b1000, Tt, carry)
            incs[t] = inc
            if t == 1:
                _hit("rule1_skip_t1")
            else:
                _hit("rule2_trim_rem_w")
                new_s_terms.append((t, const, cap_t, inc, carries, w_t, rem_w))
        if not incs:
            continue
        inc_list = list(incs.values())
        inc_any = ZERO_L
        for idx_i, inc in enumerate(inc_list):
            inc_any = lgate(0b1110, inc_any, inc, allow_neg_out=(idx_i < len(inc_list) - 1))
        member_lits[p] = inc_any

        r4_fold = set()
        for t, const, cap_t, inc, carries, w_t, rem_w in new_s_terms:
            pend_cur = pending_shifts.get(t, frozenset())
            for j in range(min(w_t, rem_w)):
                if any(not ((j1 >= rem_w and j < j1) or (j1 == j and carries[j][1] == 1)) for j1 in pend_cur):
                    _hit("rule4b_pend_skip")
                    continue
                if carries[j][0] != ZERO_L and _check_multistep_r4b(p, t, j, const, cap_t):
                    r4_fold.add((t, j))
                    rc1 = comb(p - 1, t - 2)
                    rw1 = max(1, (rc1 - 1).bit_length()) if rc1 > 1 else 0
                    kb_j = carries[j][1]
                    _hit(f"rule4b_{'1step' if (t - 1 == 1 or rw1 <= j) else 'multistep'}_kb{kb_j}")

        newT, new_bus_iv, new_pend = {}, {}, {}
        if 0 in bus_iv or 1 in incs:
            iv0 = list(bus_iv.get(0, []))
            if 1 in incs and 1 in bus_iv:
                w_1 = max(1, (comb(p + 1, 1) - 1).bit_length()) if comb(p + 1, 1) > 1 else 0
                iv0.extend(split_blocks_c(
                    bus_iv[1], w_1,
                    lambda off, lo, hi, pv=p: [(off + pv, off + pv)] if lo <= pv <= hi else [],
                ))
            if iv0:
                new_bus_iv[0] = merge_iv_c(iv0)
                new_pend[0] = frozenset()

        for t in (set(T) | {t - 1 for t in incs}) - {0}:
            stay = T.get(t, ZERO_L)
            is_final_m0 = (p == 1 and t == 1)
            inc_above = incs.get(t + 1, ZERO_L)
            if t in incs:
                stay = lgate(0b0100, stay, incs[t],
                             allow_neg_out=not (is_final_m0 and inc_above == ZERO_L))
            newT[t] = lgate(0b1110, stay, inc_above, allow_neg_out=not is_final_m0)

            if newT[t] != ZERO_L:
                iv_list, pend_t = [], set()
                has_true_stay = (t in bus_iv and comb(p, t) > 0)
                if has_true_stay:
                    const_s, cap_s = comb(p, t), comb(p + 1, t)
                    w_s_t = max(1, (cap_s - 1).bit_length()) if cap_s > 1 else 0
                    iv_list.extend(split_blocks_c(
                        bus_iv[t], w_s_t,
                        lambda off, lo, hi, cs=const_s: [(off + lo, off + min(hi, cs - 1))] if lo <= cs - 1 else [],
                    ))
                has_true_above = ((t + 1) in bus_iv and (t + 1) in incs)
                if has_true_above:
                    const_ab, cap_ab, rem_ab = comb(p, t + 1), comb(p + 1, t + 1), comb(p, t)
                    rem_w_ab = max(1, (rem_ab - 1).bit_length()) if rem_ab > 1 else 0
                    w_ab = max(1, (cap_ab - 1).bit_length()) if cap_ab > 1 else 0
                    shifts_in = {j for tt, j in r4_fold if tt == t + 1 and j < rem_w_ab}
                    shifts_in |= {j for j in pending_shifts.get(t + 1, ()) if j < rem_w_ab}
                    pend_t |= shifts_in
                    hi_cap = ((1 << w_ab) - 1) if pending_shifts.get(t + 1) else (cap_ab - 1)
                    step_r = 1 << rem_w_ab

                    def _shift_blk(off_r, rlo, rhi, cab=const_ab, sr=step_r, sh=shifts_in):
                        ylo, yhi = (rlo - cab) & (sr - 1), (rhi - cab) & (sr - 1)
                        if (rhi - rlo) >= sr or ylo > yhi:
                            return [(off_r, off_r + sr - 1)]
                        res_r = [(off_r + ylo, off_r + yhi)]
                        for sj in sh:
                            res_r.append((off_r + min(sr - 1, ylo + (1 << sj)),
                                          off_r + min(sr - 1, yhi + (1 << sj))))
                        return res_r

                    def _sub_top(off, lo, hi, cab=const_ab, hcap=hi_cap, rw=rem_w_ab, sfn=_shift_blk):
                        slo, shi = max(lo, cab), min(hi, hcap)
                        if slo > shi:
                            return []
                        return [(off + a_r, off + b_r) for a_r, b_r in split_blocks_c([(slo, shi)], rw, sfn)]

                    iv_list.extend(split_blocks_c(bus_iv[t + 1], w_ab, _sub_top))
                new_bus_iv[t] = merge_iv_c(iv_list)
                new_pend[t] = frozenset(pend_t)

        T = {t: v for t, v in newT.items() if v != ZERO_L}
        bus_iv, pending_shifts = new_bus_iv, new_pend
        if not T or p == 0:
            continue
        next_cap = max(comb(p, t) for t in T)
        next_w = max(1, (next_cap - 1).bit_length()) if next_cap > 1 else 0
        s = s[:next_w]
        for t, const, cap_t, inc, carries, w_t, rem_w in new_s_terms:
            ns = list(s)
            for j in range(min(next_w, w_t, rem_w)):
                cy, kb = carries[j]
                if (t, j) in r4_fold:
                    if kb == 0:
                        ns[j] = lgate(0b0110, ns[j], inc)
                    continue
                _hit("rule4_normal_kb1" if kb else "rule4_normal_kb0")
                flip = lgate(0b0100 if kb else 0b1000, inc, cy)
                ns[j] = lgate(0b0110, ns[j], flip)
            s = ns
    return [w_id if neg == 0 else c.NOT(w_id) for w_id, neg in member_lits]


def build_query_pair(m, Dc):
    """Query circuit for complement unranking of a Dc-subset S^c of [m]:
    inputs rank s and mask z; outputs u = 1_{S^c} and q2 = z XOR (1_m XOR u) = z XNOR u."""
    c = Circuit()
    width = max(1, (comb(m, Dc) - 1).bit_length())
    s = [c.input() for _ in range(width)]
    z = [c.input() for _ in range(m)]
    u = build_unrank(c, s, m, Dc)
    q2 = [
        c.XOR(zj, c.nodes[uj][1]) if (uj >= 0 and c.nodes[uj][0] == "not") else c.XNOR(zj, uj)
        for zj, uj in zip(z, u)
    ]
    return c, s, z, u, q2


def build_query(D):
    """Query circuit of proof.md §4.3 for odd D >= 5, m = 2D - 1."""
    if D % 2 == 0 or D < 5:
        raise ValueError("requires odd D >= 5")
    return build_query_pair(2 * D - 1, D - 1)


_Q = {}


def Q_hc(D):
    if D not in _Q:
        c, _, _, u, q2 = build_query(D)
        _Q[D] = c.size(u + q2)
    return _Q[D]


def build_reconstruct(D, w_small=2):
    """Explicit reconstruction circuit of proof.md §4.4 for odd D >= 5 and power-of-two w_small >= 2."""
    m = 2 * D - 1
    r = (D - 1) // 2
    c_bits = w_small.bit_length() - 1
    c = Circuit()
    u_w = [c.input() for _ in range(m)]
    q1_w = [c.input() for _ in range(m)]
    q2_w = [c.input() for _ in range(m)]
    c_w = [c.input() for _ in range(c_bits)]
    sets = [E for s in range(r + 1) for E in combinations(range(m), s)]
    a1 = [[c.input() for _ in range(w_small)] for _ in sets]
    a2 = [[c.input() for _ in range(w_small)] for _ in sets]

    # Stage 1: predicates pi_E = AND_{p in E} (~u_p) for 2 <= |E| <= r
    pi = {}
    for E in combinations(range(m), 2):
        pi[E] = c.gate(0b0001, u_w[E[0]], u_w[E[1]])
    for s in range(3, r + 1):
        for E in combinations(range(m), s):
            pi[E] = c.gate(0b0100, pi[E[:-1]], u_w[E[-1]])

    # Stage 2: monotone weight-threshold DP for both servers
    def weight_dp(qw):
        lo_k, hi_k = D - r, D + r
        dp = {}
        for i, qwi in enumerate(qw):
            rem = m - 1 - i
            k_min = max(1, lo_k - rem)
            k_max = min(i + 1, hi_k)
            ndp = {}
            for k in range(k_min, k_max + 1):
                a = dp.get(k, ONE if k <= 0 else ZERO)
                b = dp.get(k - 1, ONE if k - 1 <= 0 else ZERO)
                ndp[k] = c.OR(a, c.AND(qwi, b))
            dp = ndp
        g = {((), k): dp[k] for k in range(lo_k, hi_k + 1)}
        w_out = [dp[D]]
        for s in range(1, r + 1):
            for E in combinations(range(m), s):
                p = E[-1]
                Ep = E[:-1]
                h = min(r - s, m - 1 - p)
                for delta in range(-h, h + 1):
                    k = D + delta
                    g[(E, k)] = c.OR(g[(Ep, k + 1)], c.gate(0b0100, g[(Ep, k - 1)], qw[p]))
                w_out.append(g[(E, D)])
        return w_out

    w1 = weight_dp(q1_w)
    w2 = weight_dp(q2_w)

    # Stage 3: combined masks m1_E, m2_E
    m1, m2 = [w1[0]], [w2[0]]
    for idx in range(1, len(sets)):
        E = sets[idx]
        if len(E) == 1:
            m1.append(c.gate(0b0010, u_w[E[0]], w1[idx]))
            m2.append(c.gate(0b0010, u_w[E[0]], w2[idx]))
        else:
            m1.append(c.AND(pi[E], w1[idx]))
            m2.append(c.AND(pi[E], w2[idx]))

    # Stage 4: masked block accumulation
    acc = [c.XOR(c.AND(m1[0], a1[0][b]), c.AND(m2[0], a2[0][b])) for b in range(w_small)]
    for idx in range(1, len(sets)):
        for b in range(w_small):
            acc[b] = c.XOR(acc[b], c.AND(m1[idx], a1[idx][b]))
            acc[b] = c.XOR(acc[b], c.AND(m2[idx], a2[idx][b]))

    # Stage 5: binary MUX tree M(w_small, 1)
    items = list(acc)
    level = 0
    while len(items) > 1:
        nxt = [c.MUX(c_w[level], items[i], items[i + 1]) for i in range(0, len(items), 2)]
        items, level = nxt, level + 1
    return c, u_w, q1_w, q2_w, c_w, a1, a2, items[0]


def GR_formula(D, w=W):
    m = 2 * D - 1
    r = (D - 1) // 2
    v = V(m, r)
    pred = sum(comb(m, s) for s in range(2, r + 1))
    pop_g = 14 * r * r + 4 * r
    dp_g = G_dp(m, D)
    return pred + 2 * (pop_g + dp_g) + 2 * (v - 1) + w * (4 * v - 1) + 3 * (w - 1)


def point(D, w=W):
    if D % 2 == 0 or D < 5:
        raise ValueError("requires odd D >= 5")
    m = 2 * D - 1
    r = (D - 1) // 2
    v = V(m, r)
    server = dict(
        S=w * (1 << (m - 1)),
        R=v,
        B=v,
        U=w * v,
        GA=2 * (m - 1),
        GP=w * Z(m, D),
        Cq=m,
        Ca=w * v,
    )
    return dict(
        family="finite-differences",
        variant="halfcube-fd-4KiB",
        params=dict(D=D, m=m, k=w),
        source_stated=True,
        n0=w * comb(m, D),
        servers=[dict(server), dict(server)],
        GQ=Q_hc(D),
        GR=GR_formula(D, w),
        kc="perfect",
        kp="perfect",
    )


# Native points covering odd D = 5..25 (m = 9..49)
D_PARAMS = [5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25]


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(D, w) for D in D_PARAMS]


# Nominated direct sums per grid size k (n = 10^k), rules.md §5.3 & §8.5
NOMINATED_DIRECT_SUMS = {
    15: [{"x": "hc_D11", "a": 39918, "y": "eoh_k3", "b": 2739643473}],
    # n = 10^21: one W-minimal sum per storage budget S <= 4n (headline), 2n, 1.1n, 1n
    21: [{"x": "hc_D21", "a": 64204, "y": "hc_D19", "b": 749092},
         {"x": "hc_D11", "a": 39918934227, "y": "eoh_k3", "b": 2739588553364912},
         {"x": "eoh_k3", "a": 4577636718750000, "y": "eoh_k1", "b": 1525878906250000},
         {"x": "eoh_k3", "a": 3814697265625000, "y": "eoh_k1", "b": 3814697265625000}],
}


def nominated_direct_sums(k=21):
    return [dict(ds) for ds in NOMINATED_DIRECT_SUMS.get(int(k), [])]


# ----------------------------------------------------------------------------- exhaustive small-case tests (§8.5)
def _slice(table, x, y, mask):
    out = 0
    if table & 1:
        out |= ~x & ~y
    if table & 2:
        out |= ~x & y
    if table & 4:
        out |= x & ~y
    if table & 8:
        out |= x & y
    return out & mask


def evaluate_sliced(c, columns, outputs):
    count = max((col.bit_length() for col in columns), default=0)
    mask = (1 << count) - 1 if count else 0
    val = {ZERO: 0, ONE: mask}
    for wire, col in zip(c.inputs, columns):
        val[wire] = col
    for idx, node in enumerate(c.nodes):
        if node[0] == "g":
            val[idx] = _slice(node[1], val[node[2]] & mask, val[node[3]] & mask, mask)
        elif node[0] == "not":
            val[idx] = ~val[node[1]] & mask
    return [val[o] & mask for o in outputs], mask


def _rep_bits(val, width, times):
    res, cur, cur_w, n = 0, val, width, times
    while n:
        if n & 1:
            res = (res << cur_w) | cur
        n >>= 1
        if n:
            cur = (cur << cur_w) | cur
            cur_w <<= 1
    return res


def colex_subsets(m, d):
    return sorted(combinations(range(m), d), key=lambda S: tuple(reversed(S)))


# Exhaustive small cases for build_unrank(m, Dc) covering 100% of branches across all D in D_PARAMS
SMALL_UNRANK = [(9, 4), (11, 5), (13, 6), (15, 3)]


def check_unrank_invariant(m, Dc):
    cap = comb(m, Dc)
    c = Circuit()
    width = max(1, (cap - 1).bit_length())
    s_wires = [c.input() for _ in range(width)]
    snaps = []
    _ = build_unrank(c, s_wires, m, Dc, _trace_out=snaps)
    mk = (1 << cap) - 1
    val = {ZERO: 0, ONE: mk}
    for bi, w in enumerate(s_wires):
        val[w] = int("".join("1" if (rk >> bi) & 1 else "0" for rk in range(cap - 1, -1, -1)), 2)
    for idx_n, nd in enumerate(c.nodes):
        if nd[0] == "g":
            val[idx_n] = _slice(nd[1], val[nd[2]], val[nd[3]], mk)
        elif nd[0] == "not":
            val[idx_n] = (~val[nd[1]]) & mk
    cur_t = [Dc] * cap
    cur_r = list(range(cap))
    for p, T_snap, s_snap, iv_snap, pend_snap, w_s in snaps:
        t_cols = {tf: (val[w] ^ (mk if ng else 0)) for tf, (w, ng) in T_snap.items()}
        s_cols = [(val[w] ^ (mk if ng else 0)) for w, ng in s_snap]
        for rk in range(cap):
            ts, rs = cur_t[rk], cur_r[rk]
            for tf, col in t_cols.items():
                assert ((col >> rk) & 1) == (1 if ts == tf else 0), ("I1", m, Dc, rk, p, tf, ts)
            s_bus = sum(((s_cols[bi] >> rk) & 1) << bi for bi in range(w_s))
            assert ts in iv_snap and any(a <= s_bus <= bv for a, bv in iv_snap[ts]), ("I3", m, Dc, rk, p, ts, s_bus)
            if ts >= 1:
                w_ts = min(w_s, max(1, (comb(p + 1, ts) - 1).bit_length()))
                s_lo = s_bus & ((1 << w_ts) - 1)
                if s_lo != rs:
                    diff = s_lo - rs
                    assert diff > 0 and (diff & (diff - 1)) == 0
                    j_sh = diff.bit_length() - 1
                    assert j_sh in pend_snap.get(ts, ()) and rs >= comb(p, ts) and rs < diff
                c_pt = comb(p, ts)
                if rs >= c_pt:
                    cur_r[rk] = rs - c_pt
                    cur_t[rk] = ts - 1
    return cap * len(snaps)


def branch_coverage_report(cases=SMALL_UNRANK, target_D=D_PARAMS):
    per_branch_exh, per_branch_cases = {}, {}
    for m, Dc in cases:
        bc = {}
        c = Circuit()
        sw = [c.input() for _ in range(max(1, (comb(m, Dc) - 1).bit_length()))]
        build_unrank(c, sw, m, Dc, _branch_counts=bc)
        for name, cnt in bc.items():
            per_branch_exh[name] = per_branch_exh.get(name, 0) + cnt
            per_branch_cases.setdefault(name, []).append(((m, Dc), cnt))
    per_branch_par = {}
    for D in target_D:
        m, Dc = 2 * D - 1, D - 1
        bc = {}
        c = Circuit()
        sw = [c.input() for _ in range(max(1, (comb(m, Dc) - 1).bit_length()))]
        build_unrank(c, sw, m, Dc, _branch_counts=bc)
        for name, cnt in bc.items():
            per_branch_par[name] = per_branch_par.get(name, 0) + cnt
    missing = sorted(set(per_branch_par) - set(per_branch_exh))
    assert not missing, ("uncovered_branches", missing)
    return [
        {
            "branch": name,
            "exhaustive_firings": per_branch_exh.get(name, 0),
            "params_firings": per_branch_par.get(name, 0),
            "exhaustive_cases": per_branch_cases.get(name, []),
        }
        for name in sorted(set(per_branch_exh) | set(per_branch_par))
    ]


def _phi(y, m):
    top = (y >> (m - 1)) & 1
    res = 0
    for p in range(m - 1):
        if ((y >> p) & 1) == top:
            res |= 1 << p
    return res


def small_case_test():
    """Exhaustively verify:
      1. branch_coverage_report() (0 branches of build_unrank in D_PARAMS missed by SMALL_UNRANK).
      2. Simulation invariant (I1)-(I3) and exhaustive bit-sliced Query evaluation across ALL ranks s in [0, C(m, Dc))
         and ALL masks z in {0, 1}^m for SMALL_UNRANK = [(9, 4), (11, 5), (13, 6), (15, 3)].
      3. Exact Half-Cube Reconstruct gate counts against GR_formula(D, w_small) for (5, 2), (5, 4), (7, 2), plus
         popcount threshold count 14*r^2 + 4*r for all odd D = 5..25.
      4. Full end-to-end Half-Cube PIR recovery using the 2^(m-1)-block phi-indexed data structure on D = 5 (all 126
         ranks x 2 copies x 8 masks) and D = 7 (64 ranks x 2 copies x 4 masks), including distinctness of all V(m, r)
         read addresses and exact subset-zeta preprocessing count Z(m, D) at D = 5."""
    branch_coverage_report()
    checked = 0

    # 1. Exhaustive Query verification on SMALL_UNRANK
    for m, Dc in SMALL_UNRANK:
        check_unrank_invariant(m, Dc)
        subsets = colex_subsets(m, Dc)
        for sv, Sc in enumerate(subsets):
            assert sum(comb(ct, t) for t, ct in enumerate(Sc, start=1)) == sv
        c, s_w, z_w, u_w, q2_w = build_query_pair(m, Dc)
        block = 1 << m
        ones_blk = (1 << block) - 1
        z_cols = [int("".join("1" if (zv >> p) & 1 else "0" for zv in range(block - 1, -1, -1)), 2) for p in range(m)]
        z_flip = [ones_blk ^ zc for zc in z_cols]
        chunk = max(1, min(len(subsets), (1 << 18) // block))
        for off in range(0, len(subsets), chunk):
            end = min(len(subsets), off + chunk)
            cnt = end - off
            columns = []
            for bi in range(len(s_w)):
                col = 0
                for sv in range(end - 1, off - 1, -1):
                    col = (col << block) | (ones_blk if ((sv >> bi) & 1) else 0)
                columns.append(col)
            for p in range(m):
                columns.append(_rep_bits(z_cols[p], block, cnt))
            outs, _ = evaluate_sliced(c, columns, u_w + q2_w)
            for p in range(m):
                want_u, want_q2 = 0, 0
                for sv in range(end - 1, off - 1, -1):
                    in_sc = (p in subsets[sv])
                    want_u = (want_u << block) | (ones_blk if in_sc else 0)
                    # q2_p = z_p XOR (1 - in_sc): flip z_p iff NOT in_sc
                    want_q2 = (want_q2 << block) | (z_cols[p] if in_sc else z_flip[p])
                assert outs[p] == want_u, ("u", m, Dc, p, off)
                assert outs[m + p] == want_q2, ("q2", m, Dc, p, off)
                checked += 2 * cnt * block

    # 2. Exact pop_g == 14*r^2 + 4*r for all D in D_PARAMS
    for D in D_PARAMS:
        m = 2 * D - 1
        r = (D - 1) // 2
        lo_k, hi_k = D - r, D + r
        cp = Circuit()
        qw = [cp.input() for _ in range(m)]
        dp = {}
        for i, qwi in enumerate(qw):
            rem = m - 1 - i
            ndp = {}
            for k in range(max(1, lo_k - rem), min(i + 1, hi_k) + 1):
                a = dp.get(k, ONE if k <= 0 else ZERO)
                b = dp.get(k - 1, ONE if k - 1 <= 0 else ZERO)
                ndp[k] = cp.OR(a, cp.AND(qwi, b))
            dp = ndp
        assert cp.size(list(dp.values())) == 14 * r * r + 4 * r

    # 3. Exact Reconstruct gate counts & full end-to-end Half-Cube PIR checks
    for D, ws in [(5, 2), (5, 4), (7, 2)]:
        cr, uw, q1w, q2w, cw, a1w, a2w, out = build_reconstruct(D, ws)
        assert cr.size([out]) == GR_formula(D, ws)

    for D, ws, s_step, z_list in [
        (5, 2, 1, [0, 0x1FF, 0x003, 0x00F, 0x01F, 0x155, 0x0AA, 0x0E7]),
        (7, 2, 27, [0, 0x1FFF, 0x003F, 0x1555]),
    ]:
        m = 2 * D - 1
        r = (D - 1) // 2
        subsets_c = colex_subsets(m, D - 1)
        n_sub = len(subsets_c)
        h = 0x517CC1B727220A95 ^ (D << 8) ^ ws
        db = [[0] * n_sub for _ in range(ws)]
        full_tbl = [[0] * (1 << m) for _ in range(ws)]
        for cp_i in range(ws):
            for idx_s, Sc in enumerate(subsets_c):
                h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
                bit = (h >> 33) & 1
                db[cp_i][idx_s] = bit
                if bit:
                    s_mask = ((1 << m) - 1) ^ sum(1 << p for p in Sc)
                    full_tbl[cp_i][s_mask] = 1
            for p in range(m):
                step = 1 << p
                for y in range(1 << m):
                    if y & step:
                        full_tbl[cp_i][y] ^= full_tbl[cp_i][y ^ step]
        DS = [[None] * (1 << (m - 1)) for _ in range(ws)]
        for y in range(1 << m):
            if y.bit_count() >= D:
                addr = _phi(y, m)
                for cp_i in range(ws):
                    assert DS[cp_i][addr] is None
                    DS[cp_i][addr] = full_tbl[cp_i][y]
            else:
                for cp_i in range(ws):
                    assert full_tbl[cp_i][y] == 0
        cr, uw, q1w, q2w, cw, a1w, a2w, out = build_reconstruct(D, ws)
        sets = [E for s in range(r + 1) for E in combinations(range(m), s)]
        e_masks = [sum(1 << p for p in E) for E in sets]
        for idx_s in range(0, n_sub, s_step):
            Sc = subsets_c[idx_s]
            u_mask = sum(1 << p for p in Sc)
            s_mask = ((1 << m) - 1) ^ u_mask
            u_bits = bits_of(u_mask, m)
            for zv in z_list:
                q1 = zv
                q2 = zv ^ s_mask
                a1_addrs = [_phi(q1 ^ em, m) for em in e_masks]
                a2_addrs = [_phi(q2 ^ em, m) for em in e_masks]
                assert len(set(a1_addrs)) == len(e_masks) and len(set(a2_addrs)) == len(e_masks)
                a1_vals = [DS[cp_i][addr] for addr in a1_addrs for cp_i in range(ws)]
                a2_vals = [DS[cp_i][addr] for addr in a2_addrs for cp_i in range(ws)]
                for cp_i in range(ws):
                    got = cr.evaluate(u_bits + bits_of(q1, m) + bits_of(q2, m) + [cp_i] + a1_vals + a2_vals, [out])[0]
                    assert got == db[cp_i][idx_s]
                    checked += 1

    # 4. Verify exact subset-zeta gate count Z(9, 5)
    cz = Circuit()
    F = {y: (cz.input() if y.bit_count() == 5 else ZERO) for y in range(1 << 9)}
    for p in range(9):
        step = 1 << p
        for y in range(1 << 9):
            if y & step:
                F[y] = cz.XOR(F[y], F[y ^ step])
    assert all(F[y] == ZERO for y in range(1 << 9) if y.bit_count() < 5)
    assert cz.size([F[y] for y in range(1 << 9) if y.bit_count() >= 5]) == Z(9, 5)

    return checked



# ----------------------------------------------------------------------------- EOH-4KiB (k in {1, 3} U {2^d : d >= 2})
import itertools as _itertools

def eoh_valid_k(k):
    return k == 1 or k == 3 or (k >= 4 and (k & (k - 1)) == 0)


def eoh_full_decoder(c, bits):
    d = len(bits)
    assert d >= 2
    b0, b1 = bits[0], bits[1]
    cur = [c.gate(0b0001, b1, b0), c.gate(0b0010, b1, b0), c.gate(0b0100, b1, b0), c.gate(0b1000, b1, b0)]
    for lv in range(2, d):
        bl = bits[lv]
        cur = [c.gate(0b0100, w, bl) for w in cur] + [c.gate(0b1000, w, bl) for w in cur]
    return cur


def eoh_build_preprocess_s1(k):
    assert k >= 3 and eoh_valid_k(k)
    c = Circuit()
    X = [c.input() for _ in range(k)]
    Y = [c.input() for _ in range(k)]
    even_tbl = {}
    for sz in range(2, k + 1, 2):
        for S in _itertools.combinations(range(k), sz):
            even_tbl[S] = c.XOR(X[S[0]], X[S[1]]) if sz == 2 else c.XOR(even_tbl[S[:-2]], even_tbl[S[-2:]])
    a1_outs = [None] * ((1 << (k - 1)) - 1)
    for u_lo in range(1, 1 << (k - 1)):
        S = tuple(t for t in range(k - 1) if (u_lo >> t) & 1)
        if len(S) % 2 == 1:
            S = S + (k - 1,)
        a1_outs[((1 << (k - 1)) - 1) ^ u_lo] = even_tbl[S]
    sub_y = {(t,): Y[t] for t in range(k - 1)}
    for sz in range(2, k):
        for S in _itertools.combinations(range(k - 1), sz):
            sub_y[S] = c.XOR(sub_y[S[:-1]], Y[S[-1]])
    b1_outs = [None] * (1 << (k - 1))
    b1_outs[0] = Y[k - 1]
    for v_lo in range(1, 1 << (k - 1)):
        S = tuple(t for t in range(k - 1) if (v_lo >> t) & 1)
        b1_outs[v_lo] = sub_y[S] if len(S) % 2 == 1 else c.XOR(sub_y[S], Y[k - 1])
    return c, a1_outs, b1_outs


def eoh_build_query(k):
    assert k >= 3 and eoh_valid_k(k)
    c = Circuit()
    d = (k - 1).bit_length()
    b = c.input()
    r = [c.input() for _ in range(d)]
    u = [c.input() for _ in range(k - 1)]
    v = [c.input() for _ in range(k - 1)]
    e_r = [c.gate(0b0001, r[1], r[0]), r[0]] if k == 3 else eoh_full_decoder(c, r)[:k - 1]
    u2 = [c.XOR(u[t], c.gate(0b0100, e_r[t], b)) for t in range(k - 1)]
    v1 = [c.XOR(v[t], c.AND(b, e_r[t])) for t in range(k - 1)]
    return c, u + v1, u2 + v


def eoh_build_answer_addr(k):
    assert k >= 3 and eoh_valid_k(k)
    c = Circuit()
    u = [c.input() for _ in range(k - 1)]
    if k == 3:
        # Two address bits: addr_0 = u_1 & ~u_0, addr_1 = u_0 & ~u_1 (= int(~u_lo) for u_lo != 0, and 0 for u_lo = 0).
        # The shared OR of the general circuit would be redundant here, so it is not built (G_A = 2).
        return c, [c.gate(0b0100, u[1], u[0]), c.gate(0b0100, u[0], u[1])]
    nz = u[0]
    for t in range(1, k - 1):
        nz = c.OR(nz, u[t])
    addr = [c.gate(0b0100, nz, u[t]) for t in range(k - 1)]
    return c, addr


def eoh_build_reconstruct(k, w):
    assert eoh_valid_k(k) and w >= 4 and (w & (w - 1)) == 0
    logw = (w - 1).bit_length()
    c = Circuit()
    b = c.input()
    cb = [c.input() for _ in range(logw)]
    if k == 1:
        A1 = [c.input() for _ in range(w)]
        B2 = [c.input() for _ in range(w)]
        ec = eoh_full_decoder(c, cb)
        def sel(blk):
            acc = c.AND(ec[0], blk[0])
            for i in range(1, w): acc = c.OR(acc, c.AND(ec[i], blk[i]))
            return acc
        return c, c.MUX(b, sel(A1), sel(B2))
    u = [c.input() for _ in range(k - 1)]
    v = [c.input() for _ in range(k - 1)]
    A1 = [c.input() for _ in range(w)]
    A2 = [c.input() for _ in range(w)]
    B1 = [c.input() for _ in range(w)]
    B2 = [c.input() for _ in range(w)]
    nz_u = u[0]
    for t in range(1, k - 1): nz_u = c.OR(nz_u, u[t])
    nz_v = v[0]
    for t in range(1, k - 1): nz_v = c.OR(nz_v, v[t])
    ec = eoh_full_decoder(c, cb)
    def sel(blk):
        acc = c.AND(ec[0], blk[0])
        for i in range(1, w): acc = c.OR(acc, c.AND(ec[i], blk[i]))
        return acc
    ev = c.MUX(b, sel(A1), sel(B2))
    od = c.MUX(b, sel(A2), sel(B1))
    nz = c.MUX(b, nz_u, nz_v)
    return c, c.XOR(od, c.AND(nz, ev))


def eoh_GA(k):
    """Exact answer-address gate count: 2 for k = 3, 2k - 3 for k = 2^d >= 4 (0 for k = 1)."""
    return 0 if k == 1 else (2 if k == 3 else 2 * k - 3)


def eoh_point(k, w=W):
    if not eoh_valid_k(k):
        raise ValueError("requires k in {1, 3} U {2^d : d >= 2}")
    if k == 1:
        server = dict(S=w, R=1, B=1, U=w, GA=0, GP=0, Cq=0, Ca=w)
        return dict(family="hadamard", variant="eoh-4KiB", params=dict(k=1, w=w), source_stated=True,
                    n0=2 * w, servers=[dict(server), dict(server)], GQ=0, GR=6 * w - 3, kc="perfect", kp="perfect")
    server = dict(S=((1 << k) - 1) * w, R=2, B=2, U=2 * w, GA=eoh_GA(k),
                  GP=(5 * (1 << (k - 2)) - k - 2) * w, Cq=2 * (k - 1), Ca=2 * w)
    return dict(family="hadamard", variant="eoh-4KiB", params=dict(k=k, w=w), source_stated=True,
                n0=2 * k * w, servers=[dict(server), dict(server)], GQ=6 * k - 9, GR=10 * w + 2 * k - 1,
                kc="perfect", kp="perfect")


EOH_K_PARAMS = [1, 3]


def eoh_small_case_test():
    checked = 0
    for ws in (4, 8):
        cr1, o1 = eoh_build_reconstruct(1, ws)
        assert cr1.size([o1]) == 6 * ws - 3
        checked += 1
    for k in (3, 4, 8):
        cp, a1o, b1o = eoh_build_preprocess_s1(k)
        assert cp.size(a1o + b1o) == 5 * (1 << (k - 2)) - k - 2
        cq, q1o, q2o = eoh_build_query(k)
        assert cq.size(q1o + q2o) == 6 * k - 9
        ca, ao = eoh_build_answer_addr(k)
        assert ca.size(ao) == eoh_GA(k)
        for uv in range(1 << (k - 1)):
            ub = [(uv >> t) & 1 for t in range(k - 1)]
            av = sum(bit << t for t, bit in enumerate(ca.evaluate(ub, ao)))
            assert av == (((1 << (k - 1)) - 1) ^ uv if uv else 0)
            checked += 1
        for ws in (4, 8):
            cr, ro = eoh_build_reconstruct(k, ws)
            assert cr.size([ro]) == 10 * ws + 2 * k - 1
        checked += 5
    ws, logw = 4, 2
    for k in (3, 4):
        d = (k - 1).bit_length()
        cp, a1o, b1o = eoh_build_preprocess_s1(k)
        cq, q1o, q2o = eoh_build_query(k)
        ca, ao = eoh_build_answer_addr(k)
        cr, ro = eoh_build_reconstruct(k, ws)
        h = 0x9E3779B97F4A7C15 ^ (k << 4)
        X, Y = [], []
        for _ in range(k):
            rx, ry = [], []
            for _ in range(ws):
                h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1); rx.append((h >> 33) & 1)
                h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1); ry.append((h >> 33) & 1)
            X.append(rx); Y.append(ry)
        n_even, n_odd = (1 << (k - 1)) - 1, 1 << (k - 1)
        A1_tbl = [[0] * ws for _ in range(n_even)]; B1_tbl = [[0] * ws for _ in range(n_odd)]
        A2_tbl = [[0] * ws for _ in range(n_odd)];  B2_tbl = [[0] * ws for _ in range(n_even)]
        for ci in range(ws):
            v1 = cp.evaluate([X[t][ci] for t in range(k)] + [Y[t][ci] for t in range(k)], a1o + b1o)
            v2 = cp.evaluate([Y[t][ci] for t in range(k)] + [X[t][ci] for t in range(k)], a1o + b1o)
            for idx in range(n_even): A1_tbl[idx][ci] = v1[idx]; B2_tbl[idx][ci] = v2[idx]
            for idx in range(n_odd):  B1_tbl[idx][ci] = v1[n_even + idx]; A2_tbl[idx][ci] = v2[n_even + idx]
        for b in (0, 1):
            for rv in range(k):
                rb = [(rv >> t) & 1 for t in range(d)]
                seen1, seen2 = set(), set()
                for uv in range(1 << (k - 1)):
                    ub = [(uv >> t) & 1 for t in range(k - 1)]
                    for vv in range(1 << (k - 1)):
                        vb = [(vv >> t) & 1 for t in range(k - 1)]
                        qo = cq.evaluate([b] + rb + ub + vb, q1o + q2o)
                        q1, q2 = qo[:2 * (k - 1)], qo[2 * (k - 1):]
                        seen1.add(tuple(q1)); seen2.add(tuple(q2))
                        a1_a = sum(bit << t for t, bit in enumerate(ca.evaluate(q1[:k - 1], ao)))
                        b1_a = sum(bit << t for t, bit in enumerate(q1[k - 1:]))
                        a2_a = sum(bit << t for t, bit in enumerate(q2[:k - 1]))
                        b2_a = sum(bit << t for t, bit in enumerate(ca.evaluate(q2[k - 1:], ao)))
                        for ci in range(ws):
                            cb = [(ci >> t) & 1 for t in range(logw)]
                            got = cr.evaluate([b] + cb + ub + vb + A1_tbl[a1_a] + A2_tbl[a2_a] + B1_tbl[b1_a] + B2_tbl[b2_a], [ro])[0]
                            assert got == (Y[rv][ci] if b else X[rv][ci])
                            checked += 1
                assert len(seen1) == (1 << (2 * (k - 1))) and len(seen2) == (1 << (2 * (k - 1)))
    return checked


def all_native_points(w=W):
    return [(f"hc_D{D}", point(D, w)) for D in D_PARAMS] + [(f"eoh_k{k}", eoh_point(k, w)) for k in EOH_K_PARAMS]


def _yukon_entrypoint():
    import json as _json, sys as _sys
    raw = _sys.stdin.read().strip()
    if not raw:
        for pid, p in all_native_points():
            s = p["servers"][0]
            print(pid, "n0=%.3g" % p["n0"], "W=%.4g" % (W * s["R"] + s["GA"]), "S=%.4g" % s["S"])
        for k_ds, ds_list in sorted(NOMINATED_DIRECT_SUMS.items()):
            print(f"nominated_direct_sums[10^{k_ds}]:", ds_list)
        return
    req = _json.loads(raw)
    mode = req.get("mode")
    if mode == "small_case_test":
        checked = small_case_test() + eoh_small_case_test()
        rows = branch_coverage_report()
        print(_json.dumps({
            "mode": "small_case_test",
            "passed": True,
            "checked": checked,
            "branches_covered": all(r["exhaustive_firings"] > 0 for r in rows if r["params_firings"] > 0),
            "branch_coverage": rows,
        }))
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
        ds_list = nominated_direct_sums(k)
        print(_json.dumps({"mode": "size", "k": k, "count": len(out), "pts": out, "direct_sums": ds_list}))
    else:
        raise ValueError(f"unknown mode: {mode}")


if __name__ == "__main__":
    _yukon_entrypoint()
