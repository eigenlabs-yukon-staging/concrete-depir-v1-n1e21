"""Cost script: Even-Degree Half-Storage Euler Finite-Difference Two-Server PIR (4 KiB records, rules.md rev 6.4).

Standard library only, exact integers, deterministic. Evaluates exactly the cost theorem of proof.md (§0, §5)
and lists 25 native points covering n = 10^9 .. 10^24. G_Q is a procedure-defined count (rules §3, §8):
the exact gate count of build_query(m, D). All other counts (G_P,j, G_A,j, G_R) are exact closed forms
verified against built circuits in small_case_test().

Parameters: integer m, even integer D with 4 <= D <= m/2, r = D / 2 >= 2, k = w = 32768 copies.
    R = V(m - 1, r) = sum_{s=0..r} C(m - 1, s)
    n0 = w * C(m, D)
    Symmetric servers j in {1, 2} (even-weight half-table):
      S_j = w * 2^(m - 1),   R_j = B_j = R,   U_j = w * R,   GA_j = m - 1,
      GP_j = w * Z_even(m, D),   Cq_j = m - 1,   Ca_j = w * R
    Client:
      GQ = Q(m, D)                                                              (§4.3)
      GR = G_pred(m, D) + w * (3R + (C(m, r) if r odd else 0) - 1) + 3*(w - 1) (§4.4)
    Errors: perfect correctness (kc = "p"), perfect privacy (kp = "p").
"""
from itertools import combinations
from math import comb

W = 32768
ZERO, ONE = -1, -2


def V(m, r):
    return sum(comb(m, s) for s in range(r + 1)) if r >= 0 else 0


def Z(m, D):
    """Gates of the full subset zeta transform from the degree-D layer."""
    return sum(comb(m - p - 1, t - 1) * (2 ** p - V(p, D - t))
               for p in range(m) for t in range(1, min(D, m - p) + 1))


def Z_even(m, D):
    """Gates of the even-weight-output subset zeta transform (dead gates pruned, §4.1)."""
    dead = sum(
        comb(p, a)
        for p in range(m - D, m)
        for a in range(D - (m - p) + 1, p + 1)
        if (a + (m - p)) % 2 == 1
    )
    return Z(m, D) - dead


# ----------------------------------------------------------------------------- gate-level circuit builder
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


# ----------------------------------------------------------------------------- query circuit (procedure-defined GQ)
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


def build_unrank(c, s_wires, m, D, _trace_out=None, _branch_counts=None):
    """Uniform structural colex unranking circuit for every even D with 4 <= D <= m/2 (proof.md §4.3)."""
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

    T = {D: ONE_L}
    bus_iv = {D: [(0, comb(m, D) - 1)]}
    r4b_msb_only = {}
    pending_shifts = {D: frozenset()}
    r5b_fired = False
    s = [(w, 0) for w in s_wires]
    member_lits = [ZERO_L] * m

    for p in range(m - 1, -1, -1):
        max_cap = max(comb(p + 1, t) for t in T)
        w_s = max(1, (max_cap - 1).bit_length()) if max_cap > 1 else 0
        s = s[:w_s]
        bus_iv = ({t: mod_iv_c(iv, 1 << w_s) for t, iv in bus_iv.items() if t == 0 or t in T}
                  if w_s > 0 else {t: [(0, 0)] for t in bus_iv if t == 0 or t in T})

        if _trace_out is not None:
            _trace_out.append((p, dict(T), list(s), {k: list(v) for k, v in bus_iv.items()},
                               dict(r4b_msb_only), dict(pending_shifts), r5b_fired, w_s))

        incs, inc_unguarded, new_s_terms = {}, {}, []
        for t, Tt in T.items():
            if Tt == ZERO_L:
                continue
            const = comb(p, t)
            if const == 0:
                _hit("const_zero")
                incs[t] = Tt
                inc_unguarded[t] = False
                continue
            cap_t = comb(p + 1, t)
            if const >= cap_t:
                continue
            w_t = min(len(s), max(1, (cap_t - 1).bit_length()))
            rem_cap = comb(p, t - 1)
            rem_w = max(1, (rem_cap - 1).bit_length()) if rem_cap > 1 else 0
            neg = (1 << (w_t + 1)) - const

            only_msb_ge = (t in r4b_msb_only and r4b_msb_only[t] == (w_t - 1, const))
            if only_msb_ge:
                _hit("rule3_only_msb_ge")
            has_pend_t = bool(pending_shifts.get(t))
            carry, carries, skipped_mask = ZERO_L, [], 0
            for j in range(w_t):
                kb = (neg >> j) & 1
                carries.append((carry, kb))
                if only_msb_ge and j >= rem_w:
                    if j == w_t - 1:
                        carry = s[w_t - 1]
                    continue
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
                if only_msb_ge:
                    if max((b_v for _, b_v in iv2), default=-1) < (1 << (w_t - 1)):
                        continue
                else:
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
            inc_unguarded[t] = can_omit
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

        r4_fold, r4b_applied = set(), {}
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
                    if j == rem_w - 1:
                        s_min = (const & ~((1 << j) - 1)) + (1 << j)
                        r4b_applied[t] = (j, s_min - const)

        newT, new_bus_iv, new_msb, new_pend = {}, {}, {}, {}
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
            skip_or_above = False
            if t in incs:
                if t == 1 and 0 not in bus_iv and p <= 4:
                    stay = (incs[1][0], 1 - incs[1][1])
                    r5b_fired = True
                    _hit("rule5b_stay1")
                    if not inc_unguarded.get(1, False):
                        skip_or_above = True
                        _hit("rule5b_skip_or_above")
                else:
                    if is_final_m0 and r5b_fired:
                        skip_or_above = True
                        _hit("rule5b_final_p1")
                    stay = lgate(0b0100, stay, incs[t],
                                 allow_neg_out=not (is_final_m0 and (inc_above == ZERO_L or skip_or_above)))
            newT[t] = stay if skip_or_above else lgate(0b1110, stay, inc_above, allow_neg_out=not is_final_m0)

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
                if has_true_above and not has_true_stay and (t + 1) in r4b_applied and not pending_shifts.get(t + 1):
                    new_msb[t] = r4b_applied[t + 1]

        T = {t: v for t, v in newT.items() if v != ZERO_L}
        bus_iv, r4b_msb_only, pending_shifts = new_bus_iv, new_msb, new_pend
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


def build_query(m, D):
    """Query circuit of proof.md §4.3: inputs rank s and m - 1 fair coins z_tail; outputs v and q2_tail."""
    c = Circuit()
    width = max(1, (comb(m, D) - 1).bit_length())
    s = [c.input() for _ in range(width)]
    z_tail = [c.input() for _ in range(m - 1)]
    v = build_unrank(c, s, m, D)
    q2_tail = [
        c.XNOR(zj, c.nodes[vj][1]) if (vj >= 0 and c.nodes[vj][0] == "not") else c.XOR(zj, vj)
        for zj, vj in zip(z_tail, v[1:])
    ]
    return c, s, z_tail, v, q2_tail


_Q = {}


def Q(m, D):
    if (m, D) not in _Q:
        c, _, _, v, q2_tail = build_query(m, D)
        _Q[(m, D)] = c.size(v + q2_tail)
    return _Q[(m, D)]


# ----------------------------------------------------------------------------- Reconstruct closed form & builder
def G_pred(m, D):
    """Exact closed-form gate count of the Even-Degree Reconstruct predicate circuit (§4.4)."""
    r = D // 2
    # 1. q1_0 (m-2) + u[2..m-D] (m-D-1) + h[0..m-D] (2*(m-D)) + beta (2m-1) = 6m - 3D - 4
    tot = 6 * m - 3 * D - 4
    # 2. pi[E] for 2 <= |E| <= r - 1 (or <= r when r odd)
    max_pi = r if (r & 1) else (r - 1)
    tot += sum(comb(m, s) for s in range(2, max_pi + 1))
    # 3. g[p] for r >= 3
    if r >= 3:
        tot += m
    # 4. alpha_1(F) for |F| = r: (2r - 1) * C(m, r), plus C(m, r) XORs for alpha_2(F) = alpha_1(F) ^ pi_F when r odd
    tot += (2 * r if (r & 1) else (2 * r - 1)) * comb(m, r)
    # 5. shared alpha(F) for |F| in {r-2, r-4, ...} with |F| >= 1 (F = empty absorbs ~beta into block mask!)
    for sz in range(r - 2, 0, -2):
        tot += (2 if sz == 1 else (2 * sz + 1)) * comb(m, sz)
    return tot


def build_reconstruct_preds(m, D):
    """Build exact Even-Degree Reconstruct predicate circuit (§4.4)."""
    r = D // 2
    c = Circuit()
    v = [c.input() for _ in range(m)]
    q1_tail = [c.input() for _ in range(m - 1)]

    q1_0 = c.XNOR(q1_tail[0], q1_tail[1]) if (r & 1) else c.XOR(q1_tail[0], q1_tail[1])
    for w_in in q1_tail[2:]:
        q1_0 = c.XOR(q1_0, w_in)
    q1 = [q1_0] + q1_tail

    u = [ZERO] * (m - D + 1)
    u[1] = v[0]
    for k in range(2, m - D + 1):
        u[k] = c.OR(u[k - 1], v[k - 1])

    h = [c.XOR(v[0], q1[0])]
    for a in range(1, m - D):
        h.append(c.XOR(c.gate(0b0100, v[a], u[a]), q1[a]))
    h.append(c.XNOR(u[m - D], q1[m - D]))
    for a in range(m - D + 1, m):
        h.append(q1[a])

    b_terms = [c.AND(v[p], q1[p]) for p in range(m)]
    beta = b_terms[0]
    for bt in b_terms[1:]:
        beta = c.XOR(beta, bt)

    pi = {(): ONE}
    for p in range(m):
        pi[(p,)] = v[p]
    max_pi = r if (r & 1) else (r - 1)
    for sz in range(2, max_pi + 1):
        for E in combinations(range(m), sz):
            pi[E] = c.AND(pi[E[:-1]], v[E[-1]])

    g = [c.gate(0b0010, v[p], q1[p]) for p in range(m)] if r >= 3 else []

    sets_F = [F for sz in range(r, -1, -2) for F in combinations(range(m), sz)]
    a1_wires, a2_wires = [], []
    neg_empty = (r % 2 == 0)
    for F in sets_F:
        sz = len(F)
        if sz == r:
            a = F[0]
            acc = c.AND(pi[F[1:]], h[a])
            for idx_p in range(1, r):
                p = F[idx_p]
                Fm = F[:idx_p] + F[idx_p + 1:]
                acc = c.XOR(acc, c.AND(pi[Fm], q1[p]))
            a1_wires.append(acc)
            a2_wires.append(c.XOR(acc, pi[F]) if (r & 1) else acc)
        elif sz == 0:
            a1_wires.append(beta)
            a2_wires.append(beta)
        elif sz == 1:
            p = F[0]
            w_out = c.XOR(c.AND(v[p], beta), g[p])
            a1_wires.append(w_out)
            a2_wires.append(w_out)
        else:
            acc = c.AND(pi[F], beta) if (r & 1) else c.gate(0b0100, pi[F], beta)
            for idx_p in range(sz):
                p = F[idx_p]
                Fm = F[:idx_p] + F[idx_p + 1:]
                acc = c.XOR(acc, c.AND(pi[Fm], g[p]))
            a1_wires.append(acc)
            a2_wires.append(acc)
    return c, v, q1_tail, sets_F, a1_wires, a2_wires, neg_empty


# ----------------------------------------------------------------------------- small-case test (rules §8.5)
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
    count = max(column.bit_length() for column in columns) if columns else 0
    mask = (1 << count) - 1 if count else 0
    val = {ZERO: 0, ONE: -1}
    for wire, column in zip(c.inputs, columns):
        val[wire] = column
    for i, node in enumerate(c.nodes):
        if node[0] == "g":
            val[i] = _slice(node[1], val[node[2]] & mask, val[node[3]] & mask, mask)
        elif node[0] == "not":
            val[i] = ~val[node[1]] & mask
    return [val[o] & mask for o in outputs], mask


def colex_subsets(m, D):
    return sorted(combinations(range(m), D), key=lambda S: tuple(reversed(S)))


SMALL_CASES = [(8, 4), (9, 4), (10, 4), (11, 4), (12, 4), (12, 6), (13, 6), (14, 6), (16, 4)]
REGIME_CASES = [(16, 6), (18, 8), (22, 10), (30, 14), (37, 18), (45, 18), (45, 20), (49, 16), (60, 24), (72, 28)]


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


def check_unrank_invariant(m, D):
    cap = comb(m, D)
    c = Circuit()
    width = max(1, (cap - 1).bit_length())
    s_wires = [c.input() for _ in range(width)]
    snaps = []
    _ = build_unrank(c, s_wires, m, D, _trace_out=snaps)
    mk = (1 << cap) - 1
    val = {ZERO: 0, ONE: mk}
    for bi, w in enumerate(s_wires):
        val[w] = int("".join("1" if (rk >> bi) & 1 else "0" for rk in range(cap - 1, -1, -1)), 2)
    for idx_n, nd in enumerate(c.nodes):
        if nd[0] == "g":
            val[idx_n] = _slice(nd[1], val[nd[2]], val[nd[3]], mk)
        elif nd[0] == "not":
            val[idx_n] = (~val[nd[1]]) & mk

    cur_t = [D] * cap
    cur_r = list(range(cap))
    for p, T_snap, s_snap, iv_snap, msb_snap, pend_snap, r5b_snap, w_s in snaps:
        t_cols = {tf: (val[w] ^ (mk if ng else 0)) for tf, (w, ng) in T_snap.items()}
        s_cols = [(val[w] ^ (mk if ng else 0)) for w, ng in s_snap]
        for rk in range(cap):
            ts, rs = cur_t[rk], cur_r[rk]
            for tf, col in t_cols.items():
                got = (col >> rk) & 1
                if tf >= 2 or not r5b_snap:
                    assert got == (1 if ts == tf else 0), ("I1", m, D, rk, p, tf, ts, got)
                else:
                    if ts == 1:
                        assert got == 1, ("I1-r5b-1", m, D, rk, p)
                    elif ts == 0:
                        assert got == 0, ("I1-r5b-0", m, D, rk, p)
                    elif rs < p:
                        assert got == 1, ("I1-r5b-hi", m, D, rk, p, ts, rs)
            s_bus = sum(((s_cols[bi] >> rk) & 1) << bi for bi in range(w_s))
            assert ts in iv_snap and any(a <= s_bus <= bv for a, bv in iv_snap[ts]), ("I3", m, D, rk, p)
            if ts >= 1:
                w_ts = min(w_s, max(1, (comb(p + 1, ts) - 1).bit_length()))
                s_lo = s_bus & ((1 << w_ts) - 1)
                if s_lo != rs:
                    diff = s_lo - rs
                    assert diff > 0 and (diff & (diff - 1)) == 0, ("I2-pow2", m, D, rk, p)
                    j_sh = diff.bit_length() - 1
                    assert j_sh in pend_snap.get(ts, ()), ("I2-pend", m, D, rk, p)
                    assert rs >= comb(p, ts) and rs < diff, ("I2-contract", m, D, rk, p)
                if ts in msb_snap:
                    j_m, th_m = msb_snap[ts]
                    if j_m < w_s:
                        assert ((s_bus >> j_m) & 1) == (1 if rs >= th_m else 0), ("I2-msb", m, D, rk, p)
                c_pt = comb(p, ts)
                if rs >= c_pt:
                    cur_r[rk] = rs - c_pt
                    cur_t[rk] = ts - 1
    return cap * len(snaps)


def branch_coverage_report(cases=SMALL_CASES, target_params=None):
    if target_params is None:
        target_params = PARAMS
    per_branch_exh, per_branch_cases = {}, {}
    for m, D in cases:
        bc = {}
        c = Circuit()
        sw = [c.input() for _ in range(max(1, (comb(m, D) - 1).bit_length()))]
        build_unrank(c, sw, m, D, _branch_counts=bc)
        for name, cnt in bc.items():
            per_branch_exh[name] = per_branch_exh.get(name, 0) + cnt
            per_branch_cases.setdefault(name, []).append(((m, D), cnt))
    per_branch_par = {}
    for m, D in target_params:
        bc = {}
        c = Circuit()
        sw = [c.input() for _ in range(max(1, (comb(m, D) - 1).bit_length()))]
        build_unrank(c, sw, m, D, _branch_counts=bc)
        for name, cnt in bc.items():
            per_branch_par[name] = per_branch_par.get(name, 0) + cnt
    missing = sorted(set(per_branch_par) - set(per_branch_exh))
    assert not missing, ("uncovered_branches_in_PARAMS", missing)
    return [{
        "branch": name,
        "exhaustive_firings": per_branch_exh.get(name, 0),
        "params_firings": per_branch_par.get(name, 0),
        "exhaustive_cases": per_branch_cases.get(name, []),
    } for name in sorted(set(per_branch_exh) | set(per_branch_par))]


def _verify_protocol_circuits():
    """Verify Z_even, block coverage/distinctness, G_pred across r=2..5, and exact end-to-end recovery."""
    # 1. Preprocess (Z_even)
    for m, D in [(8, 4), (9, 4), (10, 4), (12, 6)]:
        cp = Circuit()
        F = [ZERO] * (1 << m)
        for T in combinations(range(m), D):
            F[sum(1 << p for p in T)] = cp.input()
        for p in range(m):
            bit = 1 << p
            for y in range(1 << m):
                if y & bit:
                    F[y] = cp.XOR(F[y], F[y ^ bit])
        even_outs = [F[y] for y in range(1 << m) if (y.bit_count() & 1) == 0]
        assert cp.size(even_outs) == Z_even(m, D), ("Z_even", m, D)

    # 2. Reconstruct exact gate counts, block coverage/distinctness, and end-to-end recovery over all 2^{C(m,D)} DBs
    for m, D, full_enum in [(8, 4, True), (9, 4, False), (10, 4, False), (12, 6, False)]:
        r = D // 2
        c_rec, vw, q1tw, sets_F, a1w, a2w, neg_empty = build_reconstruct_preds(m, D)
        all_outs = list(dict.fromkeys(a1w + a2w))
        assert c_rec.size(all_outs) == G_pred(m, D), ("G_pred", m, D)
        assert sum(1 for nd in c_rec.nodes if nd[0] != "in") == G_pred(m, D), ("G_pred-dead", m, D)
        assert len(sets_F) == V(m - 1, r)

        # Verify full even-weight block coverage and distinctness on all q_tail for m <= 10
        if m <= 10:
            seen = set()
            for q_t in range(1 << (m - 1)):
                q0 = (r & 1) ^ (q_t.bit_count() & 1)
                q_full = q0 | (q_t << 1)
                cur = set()
                for F in sets_F:
                    y = q_full
                    for p in F:
                        y ^= (1 << p)
                    assert (y.bit_count() & 1) == 0
                    blk = y >> 1
                    cur.add(blk)
                    seen.add(blk)
                assert len(cur) == len(sets_F)
            assert len(seen) == (1 << (m - 1))

        # Exact linear functional table over all 2^{C(m,D)} databases simultaneously
        mons = list(combinations(range(m), D))
        f_vec = [0] * (1 << m)
        for idx_T, T in enumerate(mons):
            f_vec[sum(1 << p for p in T)] = 1 << idx_T
        for p in range(m):
            bit = 1 << p
            for y in range(1 << m):
                if y & bit:
                    f_vec[y] ^= f_vec[y ^ bit]

        pairs = []
        if full_enum:
            for S in mons:
                for zt in range(1 << (m - 1)):
                    pairs.append((S, zt))
        else:
            h = 0x517CC1B727220A95 ^ (m << 8) ^ D
            for start in range(m - D + 1):
                S = tuple(range(start, start + D))
                h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
                pairs.append((S, (h >> 17) & ((1 << (m - 1)) - 1)))
            for _ in range(48):
                h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
                pairs.append((mons[h % len(mons)], (h >> 17) & ((1 << (m - 1)) - 1)))

        nF = len(sets_F)
        for S, zt in pairs:
            vm = sum(1 << p for p in S)
            z0 = (r & 1) ^ (zt.bit_count() & 1)
            q1 = z0 | (zt << 1)
            q2 = q1 ^ vm
            rv = c_rec.evaluate([(vm >> j) & 1 for j in range(m)] + [(zt >> j) & 1 for j in range(m - 1)], a1w + a2w)
            a1v, a2v = list(rv[:nF]), list(rv[nF:])
            if neg_empty:
                a1v[-1] ^= 1
                a2v[-1] ^= 1
            acc = 0
            for F, b1, b2 in zip(sets_F, a1v, a2v):
                Fm = sum(1 << p for p in F)
                if b1:
                    acc ^= f_vec[q1 ^ Fm]
                if b2:
                    acc ^= f_vec[q2 ^ Fm]
            assert acc == (1 << mons.index(S)), ("e2e", m, D, S, zt)

    # 3. Structural exact gate count checks for higher even r = 4 and odd r = 5 (valid theorem range 2*D <= m)
    for m, D in [(16, 8), (20, 10)]:
        c_rec, _, _, _, a1w, a2w, _ = build_reconstruct_preds(m, D)
        all_outs = list(dict.fromkeys(a1w + a2w))
        assert c_rec.size(all_outs) == G_pred(m, D), ("G_pred-hi", m, D)
        assert sum(1 for nd in c_rec.nodes if nd[0] != "in") == G_pred(m, D), ("G_pred-hi-dead", m, D)


def small_case_test(cases=SMALL_CASES, regime_cases=None):
    if cases is SMALL_CASES:
        branch_coverage_report(cases, PARAMS)
    checked = 0
    for m, D in cases:
        check_unrank_invariant(m, D)
        subsets = colex_subsets(m, D)
        for s_value, S in enumerate(subsets):
            assert sum(comb(ct, t) for t, ct in enumerate(S, start=1)) == s_value
        c, s, z_tail, v, q2_tail = build_query(m, D)
        assert c.size(v + q2_tail) == Q(m, D)
        block = 1 << (m - 1)
        ones_blk = (1 << block) - 1
        z_cols = [int("".join("1" if (zv >> p) & 1 else "0" for zv in range(block - 1, -1, -1)), 2)
                  for p in range(m - 1)]
        z_flip = [ones_blk ^ zc for zc in z_cols]
        chunk = max(1, min(len(subsets), (1 << 18) // block))
        for off in range(0, len(subsets), chunk):
            end = min(len(subsets), off + chunk)
            cnt = end - off
            columns = []
            for bi in range(len(s)):
                col = 0
                for sv in range(end - 1, off - 1, -1):
                    col = (col << block) | (ones_blk if ((sv >> bi) & 1) else 0)
                columns.append(col)
            for p in range(m - 1):
                columns.append(_rep_bits(z_cols[p], block, cnt))
            outs, _ = evaluate_sliced(c, columns, v + q2_tail)
            for p in range(m):
                want_v = 0
                for sv in range(end - 1, off - 1, -1):
                    want_v = (want_v << block) | (ones_blk if (p in subsets[sv]) else 0)
                assert outs[p] == want_v, ("v", m, D, p, off)
                checked += cnt * block
            for p in range(1, m):
                want_q2 = 0
                for sv in range(end - 1, off - 1, -1):
                    want_q2 = (want_q2 << block) | (z_flip[p - 1] if (p in subsets[sv]) else z_cols[p - 1])
                assert outs[m + p - 1] == want_q2, ("q2_tail", m, D, p, off)
                checked += cnt * block

    if regime_cases is None:
        regime_cases = REGIME_CASES if cases is SMALL_CASES else ()
    for m, D in regime_cases:
        cap = comb(m, D)
        c, s_w, z_w, v_w, q2_w = build_query(m, D)
        assert c.size(v_w + q2_w) == Q(m, D)
        s_vals = list(range(min(32, cap))) + list(range(max(0, cap - 32), cap))
        h = 0x9E3779B97F4A7C15 ^ (m << 16) ^ D
        while len(s_vals) < 256:
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            s_vals.append(h % cap)
        s_vals = sorted(set(s_vals))[:256]
        z_vals = []
        for _ in range(len(s_vals)):
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            z_vals.append((h ^ (h >> 17)) & ((1 << (m - 1)) - 1))
        cols = [int("".join("1" if (sv >> bi) & 1 else "0" for sv in reversed(s_vals)), 2) for bi in range(len(s_w))]
        cols += [int("".join("1" if (zv >> p_i) & 1 else "0" for zv in reversed(z_vals)), 2) for p_i in range(m - 1)]
        outs, _ = evaluate_sliced(c, cols, v_w + q2_w)
        for idx_k, (sv, zv) in enumerate(zip(s_vals, z_vals)):
            S = [p_i for p_i in range(m) if (outs[p_i] >> idx_k) & 1]
            assert len(S) == D, ("weight", m, D, sv, S)
            assert sum(comb(ct, t_i) for t_i, ct in enumerate(S, start=1)) == sv, ("rank", m, D, sv, S)
            got_v_tail = sum(1 << (p_i - 1) for p_i in S if p_i >= 1)
            got_q2 = sum(((outs[m + p_i] >> idx_k) & 1) << p_i for p_i in range(m - 1))
            assert got_q2 == (zv ^ got_v_tail), ("q2_tail", m, D, sv, zv)
            checked += 2 * m - 1

    if cases is SMALL_CASES:
        _verify_protocol_circuits()
    return checked


# ----------------------------------------------------------------------------- the cost theorem (§5)
def point(m, D, w=W):
    if D % 2 != 0 or D < 4 or 2 * D > m:
        raise ValueError("needs even D with 4 <= D <= m/2")
    r = D // 2
    R = V(m - 1, r)
    s_rec = dict(
        S=w * (1 << (m - 1)),
        R=R,
        B=R,
        U=w * R,
        GA=m - 1,
        GP=w * Z_even(m, D),
        Cq=m - 1,
        Ca=w * R,
    )
    G_acc = w * (3 * R + (comb(m, r) if (r & 1) else 0) - 1) + 3 * (w - 1)
    GR = G_pred(m, D) + G_acc
    return dict(
        family="finite-differences",
        variant="fd-even-half-storage-euler-4KiB",
        params=dict(m=m, D=D, k=w),
        source_stated=True,
        n0=w * comb(m, D),
        servers=[s_rec, dict(s_rec)],
        GQ=Q(m, D),
        GR=GR,
        kc="perfect",
        kp="perfect",
    )


PARAMS = [
    (16, 6), (18, 8), (20, 8), (22, 10), (24, 10), (26, 12), (28, 12), (30, 14),
    (32, 14), (34, 16), (37, 18), (40, 16), (41, 20), (42, 16), (44, 18), (45, 18), (45, 20),
    (46, 16), (49, 16), (50, 18), (52, 20), (56, 22), (60, 24), (64, 24), (68, 26), (72, 28),
]


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(m, D, w) for m, D in PARAMS]


# Nominated direct sums (rules.md section 5.3) per grid size k (n = 10^k).
# n = 10^21: the W-minimal sum of two listed points within S <= 4n.
NOMINATED_DIRECT_SUMS = {
    21: [{"x": "m41D20", "a": 64204, "y": "m37D18", "b": 749092}],
}


def nominated_direct_sums(k=21):
    return [dict(ds) for ds in NOMINATED_DIRECT_SUMS.get(int(k), [])]


def _yukon_entrypoint():
    import json as _json, sys as _sys
    raw = _sys.stdin.read().strip()
    if not raw:
        for p in native_points():
            s1 = p["servers"][0]
            print(p["params"], "n0=%.3g" % p["n0"], "W=%.4g" % (W * s1["R"] + s1["GA"]),
                  "S=%.4g" % s1["S"], "P=%.4g" % (s1["S"] + s1["GP"]))
        return
    req = _json.loads(raw)
    mode = req.get("mode")
    if mode == "small_case_test":
        checked = small_case_test()
        out = {"mode": "small_case_test", "passed": True, "checked": checked}
        rows = branch_coverage_report()
        out["branches_covered"] = all(r["exhaustive_firings"] > 0 for r in rows if r["params_firings"] > 0)
        out["branch_coverage"] = rows
        print(_json.dumps(out))
    elif mode == "size":
        k = int(req["k"])
        pts = native_points()
        out = []
        for p in pts:
            s1, s2 = p["servers"][0], p["servers"][1]
            out.append({
                "id": f"m{p['params']['m']}D{p['params']['D']}",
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
        raise ValueError(f"unknown mode: {mode}")


if __name__ == "__main__":
    _yukon_entrypoint()
