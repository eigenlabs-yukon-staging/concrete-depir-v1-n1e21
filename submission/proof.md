# Finite differences with 4 KiB records at n = 10^21: direct sums for the S ≤ 4n, 16n and 64n budgets

> Written against `rules.md` revision 6.4, sections 2 to 8. The
> scheme is Henzinger–Ragavan's two-server finite-difference construction with odd degree, one 4 KiB record per
> evaluation point. Every cost below is exact for the circuits described. `costs.py` evaluates the cost theorem
> (§5), lists the 6 native points and the 3 nominated direct sums at `n = 10^21` (§6).
>
> The theorem, scheme, proofs and circuits (§0–§5) are those of the challenge's starter submission, reproduced
> here in full so that this submission is self-contained. This submission lists six instances, `(m, D) =
> (60, 23), (58, 23), (55, 21), (57, 25), (11, 5), (7, 3)`, and nominates three direct sums of them at `n = 10^21`
> (rules §5.3), one per storage budget `S ≤ 4n`, `16n`, `64n`. Its headline candidate is the direct sum
> `(60, 23) × 1 ⊕ (58, 23) × 1`. Besides §4.3's instance-specific tables, §6 and §7, the only change to the starter
> text is one added exhaustive small case, `(18, 5)`, evaluated through the cone split described in §4.3, so that
> the small cases execute every construction branch (down to the bytecode instruction) that the listed instances
> use.

Notation. `w = 32768` (one block). `C(a, b)` is a binomial coefficient, zero when `b < 0` or `b > a`.
`V(m, r) = Σ_{s=0..r} C(m, s)`. `[m] = {0, …, m−1}`. For `U ⊆ [m]`, `1_U ∈ {0,1}^m` is its indicator vector and
`int(x) = Σ_p x_p 2^p`. All arithmetic on bits is over F₂; ⊕ is XOR.

## 0. The theorem

**Theorem.** Let `m` and `D` be integers with `D` odd, `3 ≤ D ≤ m/2`, and put `r = (D−1)/2`. There is a
two-server PIR scheme for databases of `n0 = w·C(m, D)` bits, with perfect correctness and perfect one-server
privacy, whose circuits have, for each server `j ∈ {1, 2}`,

| Quantity | Value |
|---|---|
| `S_j` (bits stored) | `w·2^m` |
| `R_j` (read nodes) | `V(m, r)` |
| `B_j` (distinct blocks read) | `V(m, r)` |
| `U_j` (distinct stored bits used) | `w·V(m, r)` |
| `G_A,j` (answer gates) | `m` |
| `G_P,j` (preprocessing gates) | `w·Z(m, D)` |
| `C_q,j`, `C_a,j` (message lengths) | `m`, `w·V(m, r)` |

and, for the client,

    G_Q = Q(m, D),
    G_R = Σ_{s=2..r} C(m, s) + w·(4·V(m, r) − 3) + 3·(w − 1),

where

    Z(m, D) = Σ_{p=0..m−1} Σ_{t=1..min(D, m−p)} C(m−p−1, t−1) · (2^p − V(p, D−t)),

and `Q(m, D)` is the number of gates of the query circuit of §4.3, an integer computed exactly by `costs.py`.
Hence the scored costs are

    W = w·V(m, r) + m,      S = w·2^m,      C = m + w·V(m, r),
    L = Q(m, D) + Σ_{s=2..r} C(m, s) + w·(4·V(m, r) − 3) + 3·(w − 1),
    P = w·2^m + w·Z(m, D),

with error bounds ε_c = ε_p = 0 (perfect).

## 1. The scheme

**Index.** The index `i ∈ [n0]` arrives as `⌈log₂ n0⌉` binary wires. Its low 15 bits are the copy number
`c = i mod w`, and the remaining bits are the rank `s = ⌊i / w⌋ ∈ [C(m, D)]`. Because `w = 2^15`, both are wiring.
The rank names the `s`-th `D`-subset `S ⊆ [m]` in colex order, that is, the unique `S = {c_1 < … < c_D}` with
`s = Σ_{t=1..D} C(c_t, t)` (the combinatorial number system).

**Polynomials.** Write the database as `w` copies. Copy `c` has one coefficient `a^c_T = x_{w·rank(T) + c}` for
each `D`-subset `T ⊆ [m]`, and defines the homogeneous multilinear polynomial

    f_c(y) = ⊕_{|T| = D} a^c_T · Π_{p ∈ T} y_p,    y ∈ {0,1}^m.

**Stored structure (both servers identical).** For every `y ∈ {0,1}^m`, block number `int(y)` holds the `w` bits
`f_0(y), …, f_{w−1}(y)`, bit `c` of the block being `f_c(y)`. So `S_j = w·2^m`, and every block is one record.

**Query.** The client computes the membership vector `v = 1_S` from `s`, draws `z` uniformly from `{0,1}^m`
(m fair coins), and sends `q_1 = z` to server 1 and `q_2 = z ⊕ v` to server 2. It keeps `v` and `c`.

**Answer.** Server `j` receives `q_j`. For each set `E ⊆ [m]` with `|E| ≤ r`, in a fixed public order (by size,
then lexicographically), it reads block `int(q_j ⊕ 1_E)` and sends it. The answer is these `V(m, r)` blocks in
order, `w·V(m, r)` bits.

**Reconstruction.** For every listed `E`, the client forms the predicate `π_E = [E ⊆ S]`. It XORs, bitwise over the
`w` positions, all blocks (from both servers) whose `E` has `π_E = 1`, and outputs bit `c` of the result.

## 2. Correctness

Fix the database, the index (so `c` and `S`, `|S| = D`) and `z`.

**Lemma 1.** `⊕_{U ⊆ S} f_c(z ⊕ 1_U) = a^c_S`.

*Proof.* By linearity it suffices to treat one monomial `g(y) = Π_{p ∈ T} y_p` with `|T| = D`. If some
`p ∈ S \ T`, pair each `U ⊆ S` with `U △ {p}`: `g` does not depend on coordinate `p`, so the two terms are equal
and cancel. Otherwise `S ⊆ T`, and as `|S| = |T|`, `T = S`. Then the sum factors as
`Π_{p ∈ S} ((z_p ⊕ 0) ⊕ (z_p ⊕ 1)) = 1`. ∎

**Lemma 2.** The blocks the client XORs are exactly `f(z ⊕ 1_U)` for each `U ⊆ S`, each once.

*Proof.* From server 1, the block for `E` is `f(z ⊕ 1_E)`; with `E ⊆ S` this covers every `U ⊆ S` with
`|U| ≤ r`. From server 2, the block for `E` is `f(z ⊕ 1_S ⊕ 1_E)`; with `E ⊆ S` this is `f(z ⊕ 1_{S \ E})` and
covers every `U = S \ E` with `|U| = D − |E| ≥ D − r = r + 1`. Since `D = 2r + 1`, every `U ⊆ S` has exactly one
of `|U| ≤ r` and `|U| ≥ r + 1`. Different `E` on the same server give different `U`. ∎

Bit `c` of the XOR is therefore `a^c_S = x_i`, for every database, index and coin string: correctness is perfect.

## 3. Privacy

Server `j`'s view is its structure `DS_j`, which is a fixed function of the database, and the query `q_j`. The
blocks it reads and the answer it sends are deterministic functions of these two, and servers use no coins.
`q_1 = z` is uniform on `{0,1}^m`, and for every fixed `v`, `q_2 = z ⊕ v` is uniform too. So for every database
and every two indices, each server's complete view has exactly the same distribution: privacy is perfect.

## 4. Circuits and exact gate counts

A gate is any function of at most two input bits (cost 1); wires, fan-out and constants are free (rules §3).
Every circuit below folds constants, removes unreachable gates, and uses one uniform structural construction across all `(m, D)` (no size-capped pruning). Section 4.3 states plainly which `(m, D)` have been exhaustively verified to contain zero single-gate restricted-ODC removable gates (`{0, 1, a, ¬a, b, ¬b}` and absorbable `NOT`s) and which larger instances are covered by construction plus witness-targeted sampling.

### 4.1 Preprocessing: `G_P,j = w·Z(m, D)`

Per copy, start from `F(y) = a_y` when `|y| = D` (an input wire) and `F(y) = 0` otherwise (a constant). For
`p = 0, …, m−1` in turn, and every `y` with `y_p = 1`, replace `F(y)` by `F(y) ⊕ F(y ⊕ e_p)`. This is the subset
zeta transform; at the end `F(y) = ⊕_{T ⊆ y, |T| = D} a_T = f(y)`.

A step charges a gate exactly when both inputs are non-constant; otherwise the XOR is a wire or a constant.
Before step `p`, `F(y)` is the XOR of `a_T` over the `D`-sets `T` that agree with `y` on coordinates `p, …, m−1` and
lie inside `y` below `p`. So `F(y)` is non-constant iff, with `t = |y ∩ {p, …, m−1}|` and `a = |y ∩ {0, …, p−1}|`,
`t ≤ D` and `a ≥ D − t`. Step `p` combines `y` (with `y_p = 1`, upper weight `t ≥ 1`) and `y ⊕ e_p` (upper weight
`t − 1`, same lower part). Both are non-constant iff `t ≤ D` and `a ≥ D − t + 1`. Counting the upper part
(`y_p = 1` and `t − 1` more of the `m − p − 1` coordinates above `p`) and the lower parts of weight at least
`D − t + 1` gives `Z(m, D)` charged gates per copy. Their input pairs are distinct, so no two gates merge. The
`w` copies are independent, giving `w·Z(m, D)`. Every output is written to the structure (`S_j` bits), and every
block can be read (any `y` is a possible `q_j ⊕ 1_E`), so no stored bit is padding.

### 4.2 Answer: `G_A,j = m`, `R_j = B_j = V(m, r)`, `U_j = w·V(m, r)`

The read for `E` uses the address `int(q_j ⊕ 1_E)`, whose bits are `q_{j,p}` for `p ∉ E` and `¬q_{j,p}` for
`p ∈ E`, with constant base 0. The circuit computes `¬q_{j,p}` once for each `p` and reuses it, so it uses `m` NOT
gates; every coordinate lies in some `E` because `r ≥ 1`. There are `V(m, r)` read nodes. Their addresses are
distinct for every `q_j`, giving `B_j = V(m, r)`. Every bit of every block read is an answer output, giving
`U_j = w·V(m, r)`. The answer is the concatenation of the read outputs, which is wiring.

### 4.3 Query: `G_Q = Q(m, D)`

The circuit takes the rank `s` (`b = ⌈log₂ C(m, D)⌉` wires) and outputs `v = 1_S` and `q_2 = z ⊕ v`.

- **Unranking (uniform structural construction for all `(m, D)`).** Keep physical state flags `τ_1, …, τ_D`
  only for the non-zero remaining counts `t ∈ {1, …, D}` (initially `τ_D = 1`; the absorbing done state `t = 0`
  emits no gate and is tracked only at compile time) and a residual bus `s` on `b = ⌈log₂ C(m, D)⌉` wires.
  All internal wires are tracked as signed literals `(wire, polarity)` so every internal negation is absorbed into
  the 4-bit truth table of its consuming two-input gate (and outputs `v_p` are emitted non-negated, producing zero
  absorbable standalone NOT gates). At compile time the builder maintains, for each reachable *true* remaining
  count `t* ∈ {0, 1, …, D}`:
  - a union `I_{t*}` of closed integer intervals (merged via `merge_iv_c`, collapsing to the enclosing hull
    `[(res[0][0], res[-1][1])]` whenever `len(res) > IV_CAP = 8`, i.e., at least nine disjoint merged intervals;
    block splits via `split_blocks_c` over `width`-bit blocks collapse soundly to the enclosing block hull
    `[(k << width, ((ke + 1) << width) - 1)]` whenever the first and last block indices `k = a >> width`,
    `ke = b >> width` satisfy `ke − k > BLOCK_CAP = 4`, i.e., at least six blocks),
  - a set `P_{t*}` of bit indices `j` where a Rule-4b shift `+2^j` may currently be pending, and
  - an optional flag `msb_only[t*] = (w_{t*} − 1, C(p, t*))` recording when `t*` was entered solely via a 1-step
    Rule-4b shift that placed `[r* ≥ C(p, t*)]` directly on wire `s_{w_{t*} − 1}`.

  At each step `p = m − 1` down to `0`, the builder executes five uniform structural rules:
  - **Per-step bus trim.** Truncate `s` to `b_p = ⌈log₂ max_{t ∈ T} C(p + 1, t)⌉` wires (`0` if the maximum is `1`),
    and replace each `I_{t*}` (`t* ∈ {0} ∪ T`) by `I_{t*} mod 2^{b_p}`.
  - **Per-state comparison and Rule 3 (cap-prefix carry folding).** For each active `t ∈ T` (`t ≥ 1`):
    - If `C(p, t) = 0` (`p < t`), set `ι_t = τ_t`.
    - If `C(p, t) ≥ C(p + 1, t)`, element `p` is never taken at state `t`.
    - Otherwise let `w_t = min(b_p, ⌈log₂ C(p + 1, t)⌉)` and `r_t = ⌈log₂ C(p, t − 1)⌉` (`0` if `C(p, t − 1) ≤ 1`),
      and form the ripple carry chain of `s[:w_t] + (2^{w_t + 1} − C(p, t))`: `c_0 = 0`, `c_{j+1} = s_j ∨ c_j` if
      `k_j = 1` else `s_j ∧ c_j`, where `k_j` is bit `j` of `2^{w_t + 1} − C(p, t)`.
      - *Rule 3 (cap-prefix carry folding):* For `j ≥ r_t`, `c_{j+1}` feeds only `c_{w_t}`. If
        `msb_only[t] = (w_t − 1, C(p, t))`, omit all carry gates for `j ≥ r_t` and set `c_{w_t} = s_{w_t − 1}`.
        Otherwise, whenever `j ≥ r_t`, `P_t = ∅` (no pending Rule-4b shift), `k_j = 1`, bit `j` of `C(p, t)` is `0`,
        and `(C(p, t) & ¬(2^{j+1} − 1)) | 2^j ≥ C(p + 1, t)`, omit the OR gate (`c_{j+1} = c_j`) and set bit `j` in
        `M_skip`.
  - **Rule 5 (sound guard omission and `p ≤ 4` stay folding).**
    - *State-guard omission:* Set `ι_t = c_{w_t}` (omitting `τ_t`) iff for every other reachable true state
      `t' ∈ dom(I) \ {t}` (explicitly including `t' = 0` whenever `0 ∈ dom(I)`), either:
      (a) `max_{x ∈ I_{t'} mod 2^{w_t}} (x & ¬M_skip) < C(p, t)` (or `max(I_{t'} mod 2^{w_t}) < 2^{w_t − 1}` when
          `msb_only[t]` holds), or
      (b) `t = 1`, `t' ≥ 1`, and either `C(p, t') = 0` or (`C(p, t') ≤ C(p, 1)` and `w_{t'} ≥ w_1`).
      Otherwise set `ι_t = τ_t ∧ c_{w_t}`.
    - *Membership and state update:* Set `v_p = ∨_{t ∈ T} ι_t`. Update each `t ∈ {1, …, D}` reachable at `p − 1` by
      `τ'_t = stay_t ∨ ι_{t+1}` where normally `stay_t = τ_t ∧ ¬ι_t` (no `τ_0` wire is built). When `t = 1`,
      `0 ∉ dom(I)`, and `p ≤ 4` (which, since `D ≥ 3` is odd and `m ≥ 2D ⇒ m − D ≥ D`, holds iff
      `(m, D) ∈ {(6, 3), (7, 3)}` at `p = m − D`), set `stay_1 = ¬ι_1` and mark `r5b_fired = True` (omitting `∨ ι_2`
      when `ι_1` was guarded by `τ_1`, and omitting `∨ ι_2` at `p = 1` whenever `r5b_fired = True`).
  - **Rules 1, 2, and 4 (carry-delta residual update).** Truncate `s` to `b_{p−1} = ⌈log₂ max_{t ∈ T'} C(p, t)⌉`.
    - *Rule 1 (skip `t = 1`):* State `t = 1` transitions to `t* = 0`, which never reads `s` again; emit zero
      residual-update gates for `t = 1`.
    - *Rule 2 (no high-bit clearing):* For each `t ≥ 2` with a comparison above, update only bits
      `j < min(b_{p−1}, w_t, r_t)`.
    - *Rule 4 (multi-step carry-delta / MSB observability folding):* Normally bit `j < r_t` updates as
      `s_j ← s_j ⊕ (ι_t ∧ (c_j ⊕ k_j))` (one gate for `ι_t ∧ ¬c_j` when `k_j = 1`). Rule 4b is eligible at
      `(p, t, j)` only when every pending shift `j_1 ∈ P_t` satisfies either `(j_1 ≥ r_t ∧ j < j_1)` (the old shift
      `j_1` is strictly above bit `j` and dropped by the `r_t`-bit window at the end of step `p`) or
      `(j_1 = j ∧ k_j = 1)` (same bit `j` with `flip_j = 0`, which preserves the single `+2^j` shift without
      stacking). When eligible, `c_j ≠ 0`, and `low = C(p, t) mod 2^j > 0`, let
      `s_min = (C(p, t) & ¬(2^j − 1)) + 2^j`. (Note `j < r_t ⇒ 2^j < C(p, t − 1)`, so `s_min < C(p + 1, t)` always;
      and for any `j ≤ r_t − 2`, `s_min + 2^j < C(p, t) + 2^{j+1} ≤ C(p, t) + 2^{r_t − 1} < C(p, t) + C(p, t − 1) =
      C(p + 1, t)`, so ONLY `j = r_t − 1` can ever satisfy `s_min + 2^j ≥ C(p + 1, t)` — which together with the
      eligibility guard structurally enforces `|P_t| ≤ 1` for all `(m, D)`.) When `s_min + 2^j ≥ C(p + 1, t)`,
      `c_j = 0` occurs on `[C(p, t), C(p + 1, t))` only on the single block `[s_min, min(C(p + 1, t) − 1, s_min + low − 1)]`,
      whose true residual `y = s − C(p, t)` lies in `[y_min, y_max]` with `y_min = s_min − C(p, t)` and
      `y_max = min(C(p + 1, t) − 1, s_min + low − 1) − C(p, t)`. Require `y_max < 2^j` and test the forced-take chain
      `(p − k, t − k)` for `k = 1, 2, …` (updating `y_min ← y_min − C(p − k, t − k)`, `y_max ← y_max − C(p − k, t − k)`
      after each step): if at every step `y_min ≥ C(p − k, t − k)` and `y_max < 2^j` until `t − k = 1` or
      `⌈log₂ C(p − k, t − k − 1)⌉ ≤ j` (bit `j` dropped), replace `ι_t ∧ (c_j ⊕ k_j)` with `ι_t` when `k_j = 0`
      (`s_j ← s_j ⊕ ι_t`, 1 gate) and with `0` when `k_j = 1` (0 gates).
- **Whole-range simulation invariant and proof of correctness for all odd `D` (`3 ≤ D ≤ m/2`).**
  For any valid input rank `s_0 ∈ [0, C(m, D))`, let `S ⊆ [m]` be the `s_0`-th `D`-subset in colex order, and at the
  start of step `p` let `(t*, r*)` be the *exact mathematical greedy state*: `t* = |S ∩ {0, …, p}| ∈ {0, …, D}` and
  `r* = Σ_{u=1..t*} C(c_u, u) ∈ [0, C(p + 1, t*))`. Let `s_bus = int(s[:b_p])` be the integer on the physical bus.
  We prove by downward induction on `p = m − 1, …, 0` that every valid input satisfies:
  - **(I1 — State flags):** For every `t ∈ T` with `t ≥ 2`, `τ_t = [t* = t]`. For `1 ∈ T`: if `r5b_fired = False`
    (which holds at every step for all `(m, D) ∉ {(6, 3), (7, 3)}`, and for `p ≥ m − D` on `(6, 3)` and `(7, 3)`),
    `τ_1 = [t* = 1]`; if `r5b_fired = True` (which occurs only for `(m, D) ∈ {(6, 3), (7, 3)}` at steps `p < m − D`,
    i.e., `p ≤ 3`), `τ_1 = 1` when `t* = 1`, `τ_1 = 0` when `t* = 0`, and when `t* ≥ 2`, `τ_1 ∈ {0, 1}` with
    `τ_1 = 1` guaranteed whenever `r* < p`.
  - **(I2 — Residual and pending shift):** If `t* ≥ 1`, then `s_bus mod 2^{w_{t*}} = r* + δ`, where either `δ = 0`,
    or `δ = 2^j` with `j ∈ P_{t*}`, `j < w_{t*}`, and `(p, t*, r*, j)` satisfies the forced-take chain contract
    (`C(p − k, t* − k) ≤ r*_k < 2^j` until `t* − k = 1` or `r_{t* − k} ≤ j`). Moreover, if
    `msb_only[t*] = (w_{t*} − 1, C(p, t*))`, then `s_{w_{t*} − 1} = [r* ≥ C(p, t*)]`.
  - **(I3 — Sound true-state bus inclusion):** `t* ∈ dom(I)` and `s_bus ∈ I_{t*}` (indexed by the *true* state `t*`,
    never by a spurious flag).

  *Proof of induction.*
  - *Base (`p = m − 1`):* `t* = D`, `r* = s_0 ∈ [0, C(m, D))`, `τ_D = 1`, `s_bus = s_0 ∈ I_D = {[0, C(m, D) − 1]}`,
    `δ = 0`, `P_D = ∅`, `r5b_fired = False`. Thus (I1)–(I3) hold.
  - *Step `p` comparisons:* If `t* ≥ 1`, `c_{w_{t*}} = [r* ≥ C(p, t*)]`: when `msb_only[t*]` holds this is (I2);
    when `δ = 0`, `r* < C(p + 1, t*)` so every Rule-3 skipped bit `j ≥ r_{t*}` has `r*_j = 0` on the boundary prefix
    above `j`, leaving `c_{w_{t*}}` exact; when `δ = 2^j` (`P_{t*} ≠ ∅`), Rule 3 is disabled (`M_skip = 0`) and (I2)
    guarantees `C(p, t*) ≤ r* < 2^j`, so `s_lo = r* + 2^j ≥ r* ≥ C(p, t*)` (giving `c_{w_{t*}} = 1`) and agrees with
    `r*` on all bits `< j` (giving identical carries `c_0, …, c_{j−1}` and identical low-`j` difference bits).
  - *Step `p` guard omission:* For every active `t ≠ t*`, (I3) ensures `s_bus ∈ I_{t*}`. Under clause (a),
    `s_bus mod 2^{w_t} ∈ I_{t*} mod 2^{w_t}` has masked value `< C(p, t)` (or `< 2^{w_t − 1}` under `msb_only[t]`),
    forcing `c_{w_t} = 0` and hence `ι_t = 0 = τ_t ∧ c_{w_t}`. Under clause (b) (`t = 1`, `t* ≥ 1`), whenever
    `c_{w_1} = 1` we have `s_bus mod 2^{w_{t*}} ≥ s_bus mod 2^{w_1} ≥ C(p, 1) ≥ C(p, t*)`, so `ι_{t*} = 1` already
    sets `v_p = 1`; `t = 1` does not modify `s` (Rule 1), no `τ_0` wire exists, and `stay_1 = τ_1 ∧ ¬ι_1` is still
    `0` when `τ_1 = 0` (while if `r5b_fired`, `p ≤ 3` and `C(q, t') ≤ C(q, 1) = q` for every `q ≤ 3, t' ≥ 2`, so any
    `τ_1 = 1` during `t* ≥ 2` can fire `ι_1 = 1` only when `ι_{t*} = 1` already fires). Thus `v_p = [t* ≥ 1 ∧ r* ≥ C(p, t*)] = [p ∈ S]`,
    and for every `t ≥ 2`, `ι_t = [t* = t ∧ r* ≥ C(p, t)]` is exact!
  - *Preservation to `p − 1`:*
    - *(I1):* Exactness of `ι_t` for `t ≥ 2` immediately yields `τ'_t = [t*' = t]` for all `t ≥ 2`. For `t = 1`,
      when `r5b_fired = False` and Rule 5b does not fire, `ι_1` is `1` on `t* = 1` iff `r* ≥ C(p, 1)` and `τ_1 = 0`
      on `t* ≠ 1`, so `τ'_1 = [t*' = 1]`.
      - When Rule 5b fires (`0 ∉ dom(I)`, `p ≤ 4`, i.e., `(m, D) ∈ {(6, 3), (7, 3)}` at `p = m − D`), `stay_1 = ¬ι_1`
        yields `τ'_1 = 1` on `t*' = 1` (`t* = 1, ι_1 = 0` or `t* = 2, ι_2 = 1`), `τ'_1 = 0` on `t*' = 0` (`t* = 1,
        ι_1 = 1, ι_2 = 0`), and on `t*' ≥ 2`: if `ι_1` is guarded (`(7, 3)` at `p = 4`), `t* ≥ 2 ⇒ τ_1 = 0 ⇒ ι_1 = 0
        ⇒ stay_1 = ¬ι_1 = 1` (which also makes `∨ ι_2` redundant since `ι_2 = 1 ⇒ t* = 2 ⇒ stay_1 = 1`); if `ι_1` is
        unguarded (`(6, 3)` at `p = 3`), any `t*' ≥ 2` with `r*' < p − 1 = 2` had either `t* = t*' ≥ 2, r* = r*' < 2 < 3 = C(3, 1)`
        or `t* = 3, r* = r*' + C(3, 3) = r*' + 1 < 3 = C(3, 1)`, so in both cases `s_bus mod 2^{w_1} = r* < 3` (since
        `δ = 0` at `p = 3` on `(6, 3)`), giving `ι_1 = 0` and hence `τ'_1 = stay_1 = 1`.
      - At subsequent steps `p ≤ 3` with `r5b_fired = True` (i.e., `p ∈ {2, 1}` on `(6, 3)` and `p ∈ {3, 2, 1}` on
        `(7, 3)`), whenever `t*' ≥ 2` and `r*' < p − 1`: either `t* = t*' ≥ 2` stayed with `r* = r*' < p − 1 < p`
        (so by the induction hypothesis `τ_1 = 1`, and `s_bus mod 2^{w_1} = r* < p = C(p, 1)` gives `ι_1 = 0`), or
        `t* = t*' + 1 ≥ 3` took `p` (`C(p, t*) = 1` on `p = 3, t* = 3`, the only reachable case) with
        `r* = r*' + 1 < (p − 1) + 1 = p` (so again by the induction hypothesis `τ_1 = 1` and `ι_1 = 0`), yielding
        `τ'_1 = stay_1 = τ_1 ∧ ¬ι_1 = 1`. In particular, at `p = 1`, `t* = 2` implies `r* ∈ [0, C(2, 2)) = {0}`, so
        `r* = 0 < 1 = p` gives `τ_1 = 1` by (I1), and by (I2) the bus LSB satisfies `s_bus[0] = (r* + δ) mod 2 = 0`
        (since `C(1, 2) = 0` and `w_2 = 0`, no shift is active at `p = 1`), giving `ι_1 = τ_1 ∧ s_bus[0] = 0` and
        hence `stay_1 = τ_1 ∧ ¬ι_1 = 1`, making `∨ ι_2` redundant (`stay_1 ∨ ι_2 = stay_1`). (Both `(6, 3)` and `(7, 3)`
        are also verified exhaustively over all ranks and masks, and mechanically for the strengthened (I1), inside
        `costs.small_case_test()`.)
    - *(I2):* Only `ι_{t*}` (when `t* ≥ 2`) can fire among `t ≥ 2`, so `s` is unchanged on `t* ≤ 1` or on non-takes
      (`r* < C(p, t*)`, which by (I2) forces `δ = 0`). When `t* ≥ 2` takes `p`, bits `j < r_{t*}` receive
      `((r* + δ) − C(p, t*)) mod 2^{r_{t*}}` plus `+2^j` if Rule 4b folds bit `j` on `c_j = 0`; any shift bit `≥ r_{t*}`
      is dropped by the `r_{t*}`-bit window, any shift bit `< r_{t*}` is recorded in `P'_{t* − 1}` and continues the
      verified forced-take chain, and if `t*' = t* − 1` is entered exclusively via `j = r_{t*} − 1` with `P_{t*} = ∅`
      and `s_min − C(p, t*) = C(p − 1, t*')`, every `r*' ≥ C(p − 1, t*')` has `s'_{r_{t*} − 1} = 1` and every
      `r*' < C(p − 1, t*')` has `s'_{r_{t*} − 1} = 0`, establishing `msb_only[t*']`.
    - *(I3):* Each true transition into `t*'` is soundly mapped into `I'_{t*'}`: `t* = 0` stays or receives
      `t* = 1` taking `p` (`s_bus mod 2^{w_1} = p`); `t* = t` staying has `δ = 0` and `s_bus mod 2^{w_t} < C(p, t)`;
      `t* = t + 1` taking `p` has `s_bus mod 2^{w_{t+1}} ∈ [C(p, t + 1), C(p + 1, t + 1) − 1]` (or up to
      `2^{w_{t+1}} − 1` when `P_{t+1} ≠ ∅`), subtracts `C(p, t + 1)` mod `2^{r_{t+1}}` while preserving bits `≥ r_{t+1}`,
      and includes `+2^{sj}` for every `sj ∈ P'_{t*'}`. Because `split_blocks_c` (enclosing block hull whenever
      first and last block indices `k, ke` satisfy `ke − k > 4`, i.e., at least six blocks) and `merge_iv_c`
      (enclosing hull whenever `len(res) > 8`, i.e., at least nine disjoint merged intervals) are monotone
      over-approximations and step `p − 1` reduces mod `2^{b_{p−1}}`, `s'_bus ∈ I'_{t*'}` holds universally. ∎
- **Query.** `q_2 = z ⊕ v`, one XOR (or XNOR if a primary output `v_p` is emitted as a negated wire) per coordinate.

The gate builder (`Circuit.gate`) folds constant inputs, single-argument truth tables, equal inputs `f(x, x)`, and
complementary inputs `f(x, ¬x)` / `f(¬x, x)` to the resulting constant, wire, or NOT (cancelling double negations
`¬(¬x) = x`), canonicalizes argument order, and merges identical gates. `Q(m, D)` is the number of gates that feed an
output, and `costs.py` computes it by building this circuit (`build_query`) via one uniform code path at every `(m, D)`.
The construction is deterministic, so `Q` is a fixed integer for each `(m, D)`; it is a procedure-defined count
(rules §3, §8).

**Restricted-ODC verification scope (exhaustive vs. sampled):**
- *Exhaustively verified `0` removable gates (`{0, 1, a, ¬a, b, ¬b}` and absorbable `NOT`s):* all **83** odd-`D`
  parameter pairs with `3 ≤ D ≤ m/2` and `C(m, D) ≤ 50,000` (`D = 3, m = 6..67`; `D = 5, m = 10..24`;
  `D = 7, m = 14..18`; `D = 9, m = 18` — covering all 11 exhaustive small cases and the **two small listed instances**
  `(11, 5)` (`C(11, 5) = 462` ranks, in `D = 5, m = 10..24`) and `(7, 3)` (`35` ranks, in `D = 3, m = 6..67`;
  both are moreover themselves exhaustive `SMALL_CASES`).
- *Instances with `C(m, D) > 50,000`*, which here are the four large listed instances `(60, 23)`, `(58, 23)`,
  `(55, 21)` and `(57, 25)`, are covered as in the starter submission (whose listed instances at `10^16`–`10^24`,
  for example `(64, 21)`, `(56, 25)` and `(65, 29)`, are of this kind): by the uniform structural construction,
  whose rules omit a gate exactly when the interval invariant proves it constant or equal to another wire, and by
  the functional checks on `REGIME_CASES`, which now include these four instances. No all-`(m, D)` analytic proof
  is claimed that rules out an isolated multi-step arithmetic coincidence at unverified sizes; rules §5 assigns the
  mechanical single-gate scan at such sizes to the board checker. The two small listed instances `(11, 5)` and
  `(7, 3)` lie in the exhaustively verified set above.

**Exact `Q(m, D)` values for the 6 listed points:**

| `(m, D)` | `Q(m, D)` | `(m, D)` | `Q(m, D)` | `(m, D)` | `Q(m, D)` |
|---|---:|---|---:|---|---:|
| (60, 23) | 50,557 | (58, 23) | 46,163 | (55, 21) | 38,532 |
| (57, 25) | 44,662 | (11, 5) | 311 | (7, 3) | 71 |

**Exhaustive small-case, invariant, and branch-coverage test (rules §8.5).** `costs.small_case_test()`
exhaustively verifies all **11** cases in `SMALL_CASES` on **every** valid rank `s ∈ [0, C(m, D))` and **every**
mask `z ∈ {0, 1}^m`. The first 10 are evaluated directly on every `(s, z)` pair (2,058,670,336 output-wire checks
in ~4.5 s via chunked bit-slicing). The 11th, `(18, 5)` (`C(18, 5) = 8,568` ranks, `2^18` masks), is evaluated by
the **cone split** (`cone_split_test`): (a) a graph traversal of the built circuit checks that the cone of every
output `v_p` contains no `z` wire and that the cone of every `q2_p` contains exactly one `z` wire, `z_p`; (b) the
built circuit is evaluated, bit-sliced over all 8,568 ranks, once with `z = 0^m` and once with `z = 1^m`, and `v`,
`q2` are compared with `1_S` and `z ⊕ 1_S`. By (a), the value of every output at an arbitrary input `(s, z)` equals
its value at `(s, 0^m)` (for `v_p`, and for `q2_p` when `z_p = 0`) or at `(s, 1^m)` (for `q2_p` when `z_p = 1`), so
(b) evaluates every output on every valid input (616,896 output-wire checks). In addition `small_case_test()`
mechanically verifies the simulation invariant (I1)–(I3) (`check_unrank_invariant`) at every step `p = m − 1, …, 0`
and every valid rank `s ∈ [0, C(m, D))` (covering `(6, 3, 3)` within the exhaustive `(6, 3)` sweep, where at `p = 2`
`T = {2: 1, 1: 0, 3: 0}`, no `τ_0` wire exists, and `s_bus = 2 ∈ I_2 = {[0, 3]}`).

**Construction-branch coverage relationship (`SMALL_CASES` vs. listed `PARAMS`):**
- *Rule-level tags:* The 21 firing `_hit(tag)` tags in `build_unrank` and its interval helpers mark every
  **rule-level** construction decision: `block_hull_collapse`, `carry_kb0`, `carry_kb1`, `const_zero`,
  `iv_hull_collapse`, `rule1_skip_t1`, `rule2_trim_rem_w`, `rule3_cap_prefix_skip`, `rule3_only_msb_ge`,
  `rule4_normal_kb0`, `rule4_normal_kb1`, `rule4b_1step_kb0`, `rule4b_1step_kb1`, `rule4b_multistep_kb1`,
  `rule4b_pend_skip`, `rule5_guarded`, `rule5_t1_dom`, `rule5_unguarded`, `rule5b_final_p1`, `rule5b_skip_or_above`,
  and `rule5b_stay1`. (The formatted tag at `costs.py` Rule 4b can also synthesize a 22nd string,
  `rule4b_multistep_kb0`, which never fires in `SMALL_CASES` or any listed `PARAMS`.)
- *Line- and instruction-level backing (covering low-level gate simplification too):* Low-level gate simplification
  and helper internals that are not individually tagged (`lgate` folds, single-argument tables, polarity choices,
  `Circuit.gate` canonicalization/deduplication, output negation, `_check_multistep_r4b` returns, `r4b_msb_only`
  setup) are backed by source-line and bytecode-instruction coverage, measured with `sys.settrace` (with
  `f_trace_opcodes = True`) as the sets of `(co_qualname, f_lineno)` and `(co_qualname, f_lasti)` pairs executed
  inside `costs.py`:
  - *during `build_unrank`:* **315** lines / **2,490** instructions executed by the 11 exhaustive `SMALL_CASES`
    alone vs. **309** lines / **2,490** instructions executed by the 6 listed `PARAMS` (**0** missing lines,
    **0** missing instructions);
  - *during full `build_query`:* **332** lines / **2,628** instructions by `SMALL_CASES` vs. **326** lines /
    **2,628** instructions by the 6 listed `PARAMS` (**0** missing lines, **0** missing instructions).
  - Each set is measured in a fresh interpreter (so that no memoised value hides executed code). Without `(18, 5)`,
    the 10 original small cases miss 27 instructions that the large listed instances execute: the second operand of
    `only_msb_ge = (t in r4b_msb_only and r4b_msb_only[t] == (w_t − 1, const))` and the msb-only hand-over
    `new_msb[t] = r4b_applied[t + 1]` after a 1-step Rule-4b shift. `(18, 5)` is the smallest odd-`D` instance that
    executes them, which is why it is added.
- *Executable subset assertion:* `costs.branch_coverage_report(SMALL_CASES, PARAMS)` — invoked and asserted inside
  `costs.small_case_test()` — verifies mechanically that the set of rule-level tags fired by the 6 listed
  `PARAMS` is a subset of the set fired by the 11 exhaustive `SMALL_CASES` alone (`missing == []`).

| Exhaustive `(m, D)` | `C(m, D)` | Masks `2^m` | Output checks | New construction branches covered |
|---|---:|---:|---:|---|
| `(6, 3)` | 20 | 64 | 15,360 | `const_zero`, `carry_kb0/1`, `rule3_only_msb_ge`, Rules 1 & 2, `rule4_normal_kb0/1`, `rule4b_1step_kb0/1`, `rule5_guarded/unguarded/t1_dom`, `rule5b_stay1` & `rule5b_final_p1` |
| `(7, 3)` | 35 | 128 | 62,720 | `rule5b_skip_or_above` (`ι_1` guarded at `p=4`) |
| `(8, 3)` | 56 | 256 | 229,376 | `rule3_cap_prefix_skip` (`M_skip`) |
| `(9, 3), (10, 3), (10, 5), (11, 3), (11, 5)` | 84..462 | 512..2,048 | 36,642,816 | All remaining odd `D` with `6 ≤ m ≤ 11` |
| `(14, 7)` | 3,432 | 16,384 | 1,574,436,864 | `rule4b_multistep_kb1` (`p=7, t=7` & `p=6, t=6`, `j=2`) and `rule4b_pend_skip` |
| `(15, 3)` | 455 | 32,768 | 447,283,200 | `merge_iv_c` interval hull collapse (`len(res) > 8`, at least nine disjoint intervals) and `split_blocks_c` block hull collapse (first and last block indices `k, ke` with `ke − k > 4`, at least six blocks) |
| `(18, 5)` (cone split) | 8,568 | 262,144 | 616,896 | msb-only hand-over of Rule 4b (`new_msb[t] = r4b_applied[t + 1]`) and the `r4b_msb_only[t]` comparison of Rule 3 |

**Per-branch coverage report (`costs.branch_coverage_report()`, asserted inside `small_case_test()`):**

| Construction branch | Exhaustive firings (`SMALL_CASES`) | Listed `PARAMS` firings (6 pts) | Exhaustive `(m, D)` cases firing it |
|---|---:|---:|---|
| `block_hull_collapse` | 30 | 2,583 | `(15,3)`×8, `(18,5)`×22 |
| `carry_kb0` | 746 | 37,783 | `(6,3)`×8, `(7,3)`×16, `(8,3)`×22, … (11 cases) |
| `carry_kb1` | 731 | 35,218 | `(6,3)`×15, `(7,3)`×22, `(8,3)`×29, … (11 cases) |
| `const_zero` | 43 | 100 | `(6,3)`×3, `(7,3)`×3, `(8,3)`×3, … (11 cases) |
| `iv_hull_collapse` | 2 | 39 | `(15,3)`×1, `(18,5)`×1 |
| `rule1_skip_t1` | 76 | 148 | `(6,3)`×3, `(7,3)`×4, `(8,3)`×5, … (11 cases) |
| `rule2_trim_rem_w` | 228 | 3,064 | `(6,3)`×6, `(7,3)`×8, `(8,3)`×10, … (11 cases) |
| `rule3_cap_prefix_skip` | 29 | 435 | `(8,3)`×1, `(9,3)`×1, `(10,3)`×1, … (9 cases) |
| `rule3_only_msb_ge` | 1 | 0 | `(6,3)`×1 |
| `rule4_normal_kb0` | 505 | 35,352 | `(6,3)`×5, `(7,3)`×8, `(8,3)`×11, … (11 cases) |
| `rule4_normal_kb1` | 478 | 32,598 | `(6,3)`×7, `(7,3)`×11, `(8,3)`×16, … (11 cases) |
| `rule4b_1step_kb0` | 16 | 215 | `(6,3)`×1, `(7,3)`×1, `(8,3)`×1, … (11 cases) |
| `rule4b_1step_kb1` | 17 | 256 | `(6,3)`×1, `(7,3)`×1, `(8,3)`×1, … (11 cases) |
| `rule4b_multistep_kb1` | 2 | 130 | `(14,7)`×2 |
| `rule4b_pend_skip` | 4 | 933 | `(14,7)`×4 |
| `rule5_guarded` | 286 | 3,204 | `(6,3)`×7, `(7,3)`×10, `(8,3)`×13, … (11 cases) |
| `rule5_t1_dom` | 12 | 4 | `(6,3)`×2, `(7,3)`×2, `(8,3)`×2, … (6 cases) |
| `rule5_unguarded` | 18 | 8 | `(6,3)`×2, `(7,3)`×2, `(8,3)`×2, … (11 cases) |
| `rule5b_final_p1` | 2 | 1 | `(6,3)`×1, `(7,3)`×1 |
| `rule5b_skip_or_above` | 1 | 1 | `(7,3)`×1 |
| `rule5b_stay1` | 2 | 1 | `(6,3)`×1, `(7,3)`×1 |

In addition, `small_case_test()` runs supplementary functional checks on `REGIME_CASES` (14 larger instances:
the starter's six `10^9`/`10^{16}`/`10^{24}` launch points and `(18, 9)`, plus the five listed instances
`(55, 21)`, `(57, 25)`, `(58, 23)`, `(60, 23)` and `(11, 5)`; up to 256 deduplicated deterministic `(s, z)` inputs
per case, chosen to hit both sides of every comparison threshold `C(p, t)` for `t ∈ {1, D}`, +246,182 output-wire
checks → 2,059,533,414 total in ~7 s); **no** §8.5 branch coverage is claimed from `REGIME_CASES`.

### 4.4 Reconstruction: `G_R`

- **Predicates.** `π_∅ = 1`, and `π_{{p}} = v_p` is a wire. For `|E| ≥ 2`, `π_E = π_{E \ {max E}} ∧ v_{max E}`
  is one AND: `Σ_{s=2..r} C(m, s)` gates.
- **Accumulation.** There are `N = 2·V(m, r)` blocks, `V(m, r)` from each server. For every block except the two
  with `E = ∅`, AND each of its `w` bits with `π_E`: `w·(N − 2)` gates. XOR the `N` masked blocks bitwise:
  `w·(N − 1)` gates. Together that is `w·(2N − 3) = w·(4·V(m, r) − 3)`.
- **Selection.** Output bit `c` with a tree of `w − 1` two-way multiplexers `a ⊕ (sel ∧ (a ⊕ b))`, 3 gates each,
  on the 15 wires of `c`: `3·(w − 1)`.

No gate here has a constant input, and all input pairs differ, so the total is exact.

## 5. The cost theorem

Collecting §4, each server has `S_j = w·2^m`, `R_j = B_j = V(m, r)`, `U_j = w·V(m, r)`, `G_A,j = m`,
`G_P,j = w·Z(m, D)`, `C_q,j = m` and `C_a,j = w·V(m, r)`. The client has `G_Q = Q(m, D)` and `G_R` as in §4.4. Both
servers are identical, so each maximum in the scored costs is that server's value:

    W = w·V(m, r) + m,   S = w·2^m,   C = m + w·V(m, r),   L = G_Q + G_R,   P = w·2^m + w·Z(m, D),

with perfect correctness and perfect privacy. These are exact values, not bounds, for the circuits described.
`costs.py` evaluates exactly these expressions (`point(m, D)`).

## 6. Native points and nominated direct sums

`costs.py` declares 6 instances `(m, D)` (`PARAMS = [(60, 23), (58, 23), (55, 21), (57, 25), (11, 5), (7, 3)]`).
All satisfy the side conditions (`D` odd, `3 ≤ D ≤ m/2`: `23 ≤ 30`, `23 ≤ 29`, `21 ≤ 27.5`, `25 ≤ 28.5`,
`5 ≤ 5.5`, `3 ≤ 3.5`). With `r = (D − 1)/2`, the quantities of §0 are (both servers identical):

| Quantity (per server, both identical) | `(60, 23)`, `r = 11` | `(58, 23)`, `r = 11` | `(55, 21)`, `r = 10` | `(57, 25)`, `r = 12` | `(11, 5)`, `r = 2` | `(7, 3)`, `r = 1` |
|---|---:|---:|---:|---:|---:|---:|
| `C(m, D)` | 23,385,332,420,868,600 | 8,799,226,775,309,880 | 841,728,816,603,675 | 9,929,472,283,517,787 | 462 | 35 |
| `n0 = w·C(m, D)` | 766,290,572,767,022,284,800 | 288,333,062,973,354,147,840 | 27,581,769,862,469,222,400 | 325,368,947,786,310,844,416 | 15,138,816 | 1,146,880 |
| `S_j = w·2^m` | 37,778,931,862,957,161,709,568 | 9,444,732,965,739,290,427,392 | 1,180,591,620,717,411,303,424 | 4,722,366,482,869,645,213,696 | 67,108,864 | 4,194,304 |
| `R_j = B_j = V(m, r)` | 435,878,172,349 | 292,783,628,656 | 37,060,382,822 | 945,931,970,288 | 67 | 8 |
| `U_j = C_a,j = w·V(m, r)` | 14,282,855,951,532,032 | 9,593,933,943,799,808 | 1,214,394,624,311,296 | 30,996,298,802,397,184 | 2,195,456 | 262,144 |
| `G_A,j = C_q,j = m` | 60 | 58 | 55 | 57 | 11 | 7 |
| `Z(m, D)` | 25,291,291,691,673,245,526 | 6,138,711,323,793,251,184 | 716,962,627,981,504,296 | 2,833,587,682,128,679,800 | 5,120 | 192 |
| `G_P,j = w·Z(m, D)` | 828,745,046,152,748,909,395,968 | 201,153,292,658,057,254,797,312 | 23,493,431,393,697,932,771,328 | 92,851,001,167,992,579,686,400 | 167,772,160 | 6,291,456 |
| `G_Q = Q(m, D)` | 50,557 | 46,163 | 38,532 | 44,662 | 311 | 71 |
| `G_R` | 57,131,859,684,300,413 | 38,376,028,558,827,826 | 4,857,615,557,627,947 | 123,986,141,141,558,963 | 8,781,876 | 1,048,573 |

Every declared integer is below `10^60`. The ids used by `costs.py` and the checker are `m60D23`, `m58D23`,
`m55D21`, `m57D25`, `m11D5`, `m7D3`.

**Nominated direct sums at `n = 10^21` (rules §5.3).** `costs.py` (`nominations()`, printed by mode `size` at
`k = 21`) nominates three sums `(X, a, Y, b)`; each satisfies `a, b ≥ 1` and `a·n_X + b·n_Y ≥ n`, and both parts are
perfect, so the privacy errors sum to 0:

| nomination | `a·n_X + b·n_Y` | budget | `S / n` |
|---|---:|---|---:|
| `(m60D23, 1, m58D23, 1)` | 1,054,623,635,740,376,432,640 | `S ≤ 64n` | 47.224 |
| `(m55D21, 1, m57D25, 3)` | 1,003,688,613,221,401,755,648 | `S ≤ 16n` | 15.348 |
| `(m11D5, 29,194,111,726,721, m7D3, 486,568,528,778,712)` | 1,000,000,000,000,000,720,896 | `S ≤ 4n` | 4.000 |

With the per-server values of rules §5.3 (`S_j = a·S̄_X + (b − 1)·S̄_Y + S_Y`, every `S_X`, `S_Y` here being a
multiple of `w`; `R_j`, `G_A,j`, `G_P,j`, `C_a,j` add with weights `a`, `b`; `C_q,j = m_X + m_Y`) and
`L = G_Q,X + G_Q,Y + D(n, n_X) + E(n, a·n_X) + D(n, n_Y) + Sel(X, a) + Sel(Y, b) + 3`:

| nomination | `D(n, n_X)` | `E(n, a n_X)` | `D(n, n_Y)` | `Sel(X, a)` | `Sel(Y, b)` |
|---|---:|---:|---:|---:|---:|
| `(m60D23, 1, m58D23, 1)` | 153 | 103 | 441 | 57,131,859,684,300,413 | 38,376,028,558,827,826 |
| `(m55D21, 1, m57D25, 3)` | 892 | 109 | 320 | 4,857,615,557,627,947 | 371,958,423,424,676,895 |
| `(m11D5, …, m7D3, …)` | 1,077 | 107 | 800 | 256,379,156,696,544,888,756 | 510,204,081,632,666,714,109 |

| nomination | W | S | C | L | P |
|---|---:|---:|---:|---:|---:|
| `(m60D23, 1, m58D23, 1)` | 23,876,789,895,331,958 | 47,223,664,828,696,452,136,960 | 23,876,789,895,331,958 | 95,507,888,243,225,659 | 1,077,122,003,639,502,616,330,240 |
| `(m55D21, 1, m57D25, 3)` | 94,203,291,031,503,074 | 15,347,691,069,326,346,944,512 | 94,203,291,031,502,960 | 376,816,038,982,389,360 | 317,394,125,967,002,018,775,040 |
| `(m11D5, …, m7D3, …)` | 191,649,135,278,197,103,219 | 3,999,999,999,999,991,611,392 | 191,645,408,163,266,658,322 | 766,583,238,329,211,605,234 | 11,959,183,673,469,303,783,424 |

**Headline candidate (the declared `depir_point` check): `(m60D23, 1, m58D23, 1)`.** Worked out:
`W = 32768·(435,878,172,349 + 292,783,628,656) + 60 + 58 = 23,876,789,895,331,958`;
`S = w·2^60 + w·2^58 = 47,223,664,828,696,452,136,960` (`≈ 47.2n`, inside `S ≤ 64n` and the limits of rules §4.3);
`C = (60 + 58) + w·(435,878,172,349 + 292,783,628,656) = 23,876,789,895,331,958` (the server's two queries are
`60 + 58` bits and its answer `w·(V(60, 11) + V(58, 11))` bits);
`L = 50,557 + 46,163 + 153 + 103 + 441 + 57,131,859,684,300,413 + 38,376,028,558,827,826 + 3 = 95,507,888,243,225,659`
(`Sel(X, 1) = G_R,X`);
`P = (w·2^60 + w·2^58) + w·(Z(60, 23) + Z(58, 23)) = 1,077,122,003,639,502,616,330,240`.

The other candidates at `n = 10^21` (rules §5.4) are the copies of each instance (rules §5.2):

| candidate | W | S | C | L | P |
|---|---:|---:|---:|---:|---:|
| copies `(60, 23)` × 2 | 28,565,711,903,064,184 | 75,557,863,725,914,323,419,136 | 28,565,711,903,064,124 | 114,263,719,368,651,539 | 1,733,047,956,031,412,142,211,072 |
| copies `(58, 23)` × 4 | 38,375,735,775,199,464 | 37,778,931,862,957,161,709,568 | 38,375,735,775,199,290 | 153,504,114,235,357,917 | 842,392,102,495,186,180,898,816 |
| copies `(55, 21)` × 37 | 44,932,601,099,519,987 | 43,681,889,966,544,218,226,688 | 44,932,601,099,518,007 | 179,731,775,632,273,571 | 912,938,851,533,367,730,765,824 |
| copies `(57, 25)` × 4 | 123,985,195,209,588,964 | 18,889,465,931,478,580,854,784 | 123,985,195,209,588,793 | 495,944,564,566,280,843 | 390,293,470,603,448,899,600,384 |
| copies `(11, 5)` × 66,055,363,906,927 | 145,022,371,630,649,299,909 | 4,432,900,432,900,472,700,928 | 145,021,645,021,646,323,723 | 580,090,213,131,600,177,218 | 15,515,151,515,151,654,453,248 |
| copies `(7, 3)` × 871,930,803,571,429 | 228,577,532,087,053,683,779 | 3,657,142,857,142,858,940,416 | 228,571,428,571,428,683,783 | 914,285,714,285,714,735,972 | 9,142,857,142,857,147,351,040 |

Of these, the `S ≤ 64n` sum has the fewest `W` that this theorem reaches within `64n` among the sums and copies
we searched (all pairs of instances with `m ≤ 71`, every feasible `a` near the budget boundary), the `S ≤ 16n` sum
the fewest within `16n`, and the `S ≤ 4n` sum the fewest within `4n`. The starter's own best candidates at
`10^21` are `(64, 21)` padded (`W = 6.03·10^15`, `S ≈ 604n`) and 6 copies of `(56, 25)` (`W = 1.479·10^17`,
`S ≈ 14.2n`), which is also the starter's best within `64n`.

## 7. Relation to published work

- **Source.** The protocol is Henzinger and Ragavan, *Two-Server Private Information Retrieval in Sublinear Time and
  Quasilinear Space* (EUROCRYPT 2026; ePrint 2025/2008): Construction 3.1 / Fig. 3 with Theorem 3.8 for odd `D`,
  binary field, truth-table storage, with `w` copies sharing one query as in the authors' record implementation.
- **What is new here.** The theorem, layout, circuits and exact gate counts are the challenge starter's (reproduced
  verbatim in §0–§5). This submission contributes parameter choices at `n = 10^21`: four large instances
  `(60, 23)`, `(58, 23)`, `(55, 21)`, `(57, 25)` and two small ones `(11, 5)`, `(7, 3)`, none of them among the
  starter's 31 listed points, and three nominated direct sums that fill the storage budgets `S ≤ 64n`
  (`W = 2.39·10^16`, against `1.48·10^17` for the starter's best within `64n`), `S ≤ 16n` (`W = 9.42·10^16`, against
  `1.48·10^17`) and `S ≤ 4n` (`W = 1.92·10^20`; the starter has no point within `4n`). It also adds one exhaustive
  small case, `(18, 5)`, through the cone split of §4.3, so that the exhaustive small cases execute every
  instruction of the query builder that the large instances execute. No new mathematical claim about the scheme is
  made. The `(11, 5)`/`(7, 3)` pairing for `S ≤ 4n` also appears, for `n = 10^9`, in earlier submissions to
  the `10^9` and theorems boards.
- **Known improvements, deliberately not claimed.** A cheaper client (about 25% fewer reconstruction gates in the
  project's cube lane), shared heterogeneous Hasse tables (the wy lane, 21–24% fewer `W` within `16n` from `10^12`),
  and answering with a basis of the ball values. These are left to solvers.
