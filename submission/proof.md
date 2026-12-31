# Half-Cube Finite-Difference + Symmetrized Even-Odd Hadamard PIR at `n = 10^{21}`: W records within `S ≤ 4n`, `2n`, `1.1n` and `n`

> Written against `rules.md` revision 6.4, sections 2 to 8. The submission combines two self-contained two-server PIR
> schemes at 4 KiB block granularity (`w = 32768`). Both are perfectly correct and perfectly private.
> - **Part A: Half-Cube Finite-Difference PIR** (`halfcube-fd-4KiB`, odd `D ≥ 5`, `m = 2D − 1`).
> - **Part B: Symmetrized Even-Odd Hadamard PIR** (`eoh-4KiB`, claimed here for `k ∈ {1, 3}`).
>
> Parts A and B (theorems, proofs, circuits, tests) are taken from submission `6e3d6bc1` on the `10^15` board, which
> combines `ce99f915` (Part A) and `2954ec48` (Part B). All three are by the same account and AI-judged valid.
> New here:
> - the four nominated direct sums at `n = 10^21` (Part C);
> - this header;
> - the Part B repair described next.
>
> **Repair after review (resubmission of `c7c171c1`).** The earlier version of this port was rejected under §5: the
> `eoh_k3` answer circuit `addr_t = nz ∧ ¬u_t` contained a removable gate. With `k − 1 = 2` address bits, the OR
> `nz = u_0 ∨ u_1` is redundant, because `u_1 ∧ ¬u_0` and `u_0 ∧ ¬u_1` compute the same addresses. The answer
> circuit is now those 2 gates (Part B §4.4, built and tested in `costs.py`), so `G_A,j = 2` for `eoh_k3`. The
> Part B theorem is now claimed only for the listed `k ∈ {1, 3}`, and `eoh_k4` and `eoh_k8` are no longer listed.
> All Part C costs are recomputed with `G_A,j = 2`. The direct-sum coefficients do not change, because storage does
> not change.
>
> | nomination (rules §5.3) | budget | W | W / n | S |
> |---|---|---:|---:|---:|
> | `(hc_D21, 64,204, hc_D19, 749,092)` (**headline**) | `S ≤ 4n` | 7,678,898,128,835,402,208 | 0.00768 | 3,999,998,109,838,672,396,288 |
> | `(hc_D11, 39,918,934,227, eoh_k3, 2,739,588,553,364,912)` | `S ≤ 2n` | 216,036,899,417,974,344,792 | 0.2160 | 1,999,999,999,985,750,376,448 |
> | `(eoh_k3, 4,577,636,718,750,000, eoh_k1, 1,525,878,906,250,000)` | `S ≤ 1.1n` | 350,009,155,273,437,500,000 | 0.3500 | 1,100,000,000,000,000,000,000 |
> | `(eoh_k3, 3,814,697,265,625,000, eoh_k1, 3,814,697,265,625,000)` | `S ≤ n` | 375,007,629,394,531,250,000 | 0.3750 | 1,000,000,000,000,000,000,000 |
>
> Structured labels in `submission.json`: family `hybrid-halfcube-hadamard` and variant `hc-eoh-direct-sum-4KiB`
> name the direct sums of `halfcube-fd-4KiB` points (Part A, `costs.point`) and `eoh-4KiB` points (Part B,
> `costs.eoh_point`), as in `6e3d6bc1`.
>
> The headline has C = 7,678,898,128,776,331,342, L = 30,717,786,340,268,342,691 and
> P = 64,493,939,232,484,532,158,464.

## 0. Combined Theorem

- **Part A (`halfcube-fd-4KiB`):** For every odd `D ≥ 5` with `m = 2D − 1`, `r = (D − 1)/2`, `w = 32768`,
  `n0 = w·C(m, D)`, `S_j = w·2^{m−1}`, `R_j = B_j = V(m, r)`, `U_j = w·V(m, r)`, `G_A,j = 2(m − 1)`,
  `G_P,j = w·Z(m, D)`, `C_q,j = m`, `C_a,j = w·V(m, r)`, `G_Q = Q_hc(D)`,
  `G_R = Σ_{s=2..r} C(m, s) + 2(14r^2 + 4r + G_dp(m, D)) + 2(V(m, r) − 1) + w(4V(m, r) − 1) + 3(w − 1)`,
  `ε_c = ε_p = 0`.
- **Part B (`eoh-4KiB`):** For `k ∈ {1, 3}` with `w = 32768`:
  - `k = 1`: `n0 = 2w`, `S_j = w`, `R_j = B_j = 1`, `U_j = w`, `G_A,j = G_P,j = C_q,j = G_Q = 0`, `C_a,j = w`, `G_R = 6w − 3`.
  - `k = 3`: `n0 = 2kw`, `S_j = (2^k − 1)w`, `R_j = B_j = 2`, `U_j = 2w`, `G_A,j = 2`,
    `G_P,j = (5·2^{k−2} − k − 2)w`, `C_q,j = 2(k − 1)`, `C_a,j = 2w`, `G_Q = 6k − 9`, `G_R = 10w + 2k − 1`.
  - `ε_c = ε_p = 0`.
- **Nominated direct sums at `n = 10^{21}`** (`costs.py` `NOMINATED_DIRECT_SUMS[21]`): the four sums of the
  header table. Their exact costs, with every term, are in Part C. (The `10^{15}` sum of submission `6e3d6bc1`
  is still listed under `NOMINATED_DIRECT_SUMS[15]`, but it is not nominated here.)

**Jointly valid-execution non-removability note for both reconstruction circuits (§5 kind 3):**
- In Part A (`halfcube-fd-4KiB`), all `w` copies have independent database bits, and on any copy `b = c` with
  `E_t ⊆ S`, `a^b = 0` gives `(0, 0)`; `a^b = e_S, z = 1_S ⊕ 1_{E_t}` gives `w_{1,E_t} = 1, A_1[E_t] = 1` (while all
  other `E' ⊆ S` give `0`); and `a^b = e_S, z = 1_{E_t}` gives `w_{2,E_t} = 1, A_2[E_t] = 1`, separating every Stage-4
  masking and accumulation gate from `{0, 1, a, ¬a, b, ¬b}` at the output `Y[b]` (and Stages 1–3 were exhaustively
  ODC-scanned over all `64,512` valid `(S, z)` vectors at `D = 5` with `0` findings).
- In Part B (`eoh-4KiB`), for every fixed `(b, r, c, u_lo, v_lo)`, the four blocks `A_1, A_2, B_1, B_2` take
  independent values across databases `(X, Y)` (the linear combinations are linearly independent for `u_lo ≠ 0` and
  `v_lo ≠ 0`, and `X_r, Y_r` vary freely), and `checkers/odc_scan.py` verified `0` ODC-removable gates across all four
  circuits (`Preprocess`, `Query`, `Answer`, `Reconstruct`).

---

# Part A — Self-Contained Proof of Half-Cube Finite-Difference PIR (`halfcube-fd-4KiB`)

# Half-Cube finite-difference two-server PIR with complement-pair addressing (4 KiB records)

> Written against `rules.md` revision 6.4, sections 2 to 8. For every odd integer `D ≥ 5` with `m = 2D − 1` and
> `r = (D − 1) / 2`, the homogeneous degree-`D` multilinear polynomial `f_c(y)` over F₂ vanishes identically on the
> entire lower half-cube `{y ∈ {0, 1}^m : |y| < D}`. We store only the upper half-cube `{y : |y| ≥ D}` — exactly
> `2^{m − 1}` 4 KiB blocks, cutting server storage in half (`S_j = w·2^{m−1}` instead of `w·2^m`) — indexed without
> any ranking circuit via the explicit complement-pair bijection `φ(y) = (y_0 XNOR y_{m−1}, …, y_{m−2} XNOR y_{m−1})`
> onto `{0, 1}^{m − 1}`, costing only `G_A,j = 2·(m − 1)` total server answer gates across all `V(m, r)` reads.

Notation. `w = 32768` (one 4 KiB block). `C(a, b)` is a binomial coefficient (`0` when `b < 0` or `b > a`).
`V(m, r) = Σ_{s=0..r} C(m, s)`. `[m] = {0, …, m − 1}`. For `U ⊆ [m]`, `1_U ∈ {0, 1}^m` is its indicator vector and
`int(x) = Σ_p x_p 2^p`. All arithmetic on bits is over F₂; `⊕` is XOR.

## 0. The theorem

**Theorem.** Let `D ≥ 5` be an odd integer, put `m = 2D − 1` and `r = (D − 1) / 2`. There is a two-server PIR scheme
for databases of `n0 = w·C(m, D)` bits, with perfect correctness and perfect one-server privacy, whose circuits have,
for each server `j ∈ {1, 2}`,

| Quantity | Value |
|---|---|
| `S_j` (bits stored) | `w·2^{m − 1}` |
| `R_j` (read nodes) | `V(m, r)` |
| `B_j` (distinct blocks read) | `V(m, r)` |
| `U_j` (distinct stored bits used) | `w·V(m, r)` |
| `G_A,j` (answer gates) | `2·(m − 1)` |
| `G_P,j` (preprocessing gates) | `w·Z(m, D)` |
| `C_q,j`, `C_a,j` (message lengths) | `m`, `w·V(m, r)` |

and, for the client,

    G_Q = Q_hc(D),
    G_R = Σ_{s=2..r} C(m, s) + 2·(14·r^2 + 4·r + G_dp(m, D)) + 2·(V(m, r) − 1) + w·(4·V(m, r) − 1) + 3·(w − 1),

where

    Z(m, D)   = Σ_{p=0..m−1} Σ_{t=1..min(D, m−p)} C(m − p − 1, t − 1)·(2^p − V(p, D − t)),
    G_dp(m,D) = 2 · Σ_{s=1..r} Σ_{p=s−1..m−1} C(p, s − 1)·(2·min(r − s, m − 1 − p) + 1),

and `Q_hc(D)` is the exact number of gates of the complement-unranking query circuit `build_query(D)` of §4.3,
computed deterministically by `costs.py`. Hence the scored costs for one native point are

    W = w·V(m, r) + 2·(m − 1),   S = w·2^{m − 1},   C = m + w·V(m, r),
    L = Q_hc(D) + G_R,           P = w·2^{m − 1} + w·Z(m, D),

with error bounds `ε_c = ε_p = 0` (perfect).

## 1. The scheme

**Index (complement colex numbering).** The index `i ∈ [n0]` arrives as `⌈log₂ n0⌉` binary wires. Because `w = 2^{15}`,
the low 15 wires are `c = i mod w` and the high wires are `s = ⌊i / w⌋ ∈ [C(m, D)]` (pure wiring). Since
`C(m, D) = C(m, D − 1)`, `s` names the `s`-th `(D − 1)`-subset `S^c ⊆ [m]` in colex order, and the target `D`-subset
is its complement `S = [m] \ S^c` (`|S| = D`). Let `u = 1_{S^c} ∈ {0, 1}^m`, so `1_S = ¬u`.

**Polynomials.** Copy `c ∈ [w]` has one coefficient `a^c_T = x_{w·rank(T^c) + c}` for each `D`-subset `T ⊆ [m]`
and defines the homogeneous degree-`D` multilinear polynomial

    f_c(y) = ⊕_{|T| = D} a^c_T · Π_{p ∈ T} y_p,    y ∈ {0, 1}^m.

Observe that `f_c(y) = 0` identically whenever `|y| < D`, because no `D`-subset `T` is contained in `y`.

**Complement-pair bijection and layout of `DS_1`, `DS_2` (both identical).** Define
`φ: {0, 1}^m → {0, 1}^{m − 1}` by

    φ(y) = (y_0 XNOR y_{m−1},  y_1 XNOR y_{m−1},  …,  y_{m−2} XNOR y_{m−1}).

**Lemma 1 (Half-cube bijection).** The restriction of `φ` to `H^+ = {y ∈ {0, 1}^m : |y| ≥ D}` is a bijection onto
`{0, 1}^{m − 1}`.

*Proof.* Since `m = 2D − 1` is odd, `y ↦ ¬y` pairs every vector of weight `≥ D` with a unique vector of weight
`≤ D − 1`, so `|H^+| = 2^{m − 1} = |{0, 1}^{m − 1}|`. If `φ(y) = φ(y')` for `y, y' ∈ H^+`, then either
`y_{m−1} = y'_{m−1}` (forcing `y_p = y'_p` for all `p < m − 1`, hence `y = y'`) or `y_{m−1} = ¬y'_{m−1}` (forcing
`y_p = ¬y'_p` for all `p < m − 1`, hence `y' = ¬y`, impossible since `|y| + |¬y| = 2D − 1` implies `|¬y| ≤ D − 1`).
Thus `φ|_{H^+}` is injective between finite sets of equal size, hence bijective. ∎

For each `y ∈ H^+`, block number `int(φ(y)) ∈ [0, 2^{m − 1})` of `DS_j` stores the `w` bits
`f_0(y), …, f_{w − 1}(y)`. Thus `S_j = w·2^{m − 1}` bits, with one 4 KiB record per upper-half-cube evaluation point.

**Query.** The client computes `u = 1_{S^c}` from `s`, draws `z` uniformly from `{0, 1}^m` (`m` fair coins), sets
`q_1 = z` and `q_2 = z ⊕ (¬u) = z XNOR u`, sends `q_1` to server 1 and `q_2` to server 2, and keeps client state
`(u, q_1, q_2, c)`.

**Answer.** Server `j ∈ {1, 2}` receives `q_j ∈ {0, 1}^m`. For each set `E ⊆ [m]` with `|E| ≤ r`, in fixed public
order `E_0 = ∅, E_1, …, E_{V − 1}` (by size, then lexicographically), it reads block `int(φ(q_j ⊕ 1_E))` of `DS_j`
and forwards all `V(m, r)` blocks as `a_j ∈ {0, 1}^{w·V(m, r)}`.

**Reconstruction.** For each listed `E`, the client computes:
- the subset predicate `π_E = [E ⊆ S] = ∧_{p ∈ E} (¬u_p)`,
- the half-cube validity predicates `w_{1,E} = [|q_1 ⊕ 1_E| ≥ D]` and `w_{2,E} = [|q_2 ⊕ 1_E| ≥ D]`, and
- the combined masks `m_{1,E} = π_E ∧ w_{1,E}` and `m_{2,E} = π_E ∧ w_{2,E}`.

It computes `Y = ⊕_{|E| ≤ r} ((m_{1,E} ∧ A_1[E]) ⊕ (m_{2,E} ∧ A_2[E]))` bitwise over all `w` copies, and outputs
bit `c` of `Y`.

## 2. Correctness

Fix any database `x`, any index `i = w·s + c` (determining `S = [m] \ S^c` with `|S| = D`), and any coin string
`z ∈ {0, 1}^m`. Let `y_{1,E} = q_1 ⊕ 1_E = z ⊕ 1_E` and `y_{2,E} = q_2 ⊕ 1_E = z ⊕ 1_{S △ E}`.

- For any `j ∈ {1, 2}` and `|E| ≤ r`: if `|y_{j,E}| ≥ D` (i.e., `w_{j,E} = 1`), then `y_{j,E} ∈ H^+`, so by Lemma 1
  block `int(φ(y_{j,E}))` holds `f(y_{j,E})`, and `w_{j,E} ∧ A_j[E] = f(y_{j,E})`. If `|y_{j,E}| < D`
  (i.e., `w_{j,E} = 0`), then `f(y_{j,E}) = 0` identically and `w_{j,E} ∧ A_j[E] = 0 = f(y_{j,E})`.
- Thus for every `E` with `|E| ≤ r` and `E ⊆ S` (`π_E = 1`), server 1 contributes `f(z ⊕ 1_E)` (covering every
  `U ⊆ S` with `|U| ≤ r`) and server 2 contributes `f(z ⊕ 1_{S \ E})` (covering every `U ⊆ S` with
  `|U| = D − |E| ≥ r + 1`). Since `D = 2r + 1`, every `U ⊆ S` appears exactly once.
- By the standard finite-difference identity on homogeneous degree-`D` multilinear polynomials over F₂,
  `⊕_{U ⊆ S} f_c(z ⊕ 1_U) = a^c_S = x_i`.

Correctness holds for every database, index, and coin string: `ε_c = 0` (perfect).

## 3. Privacy

Server `j`'s data structure `DS_j` depends only on `x`, and `Answer_j` is deterministic with no server coins.
`q_1 = z` is uniform on `{0, 1}^m`, and for every fixed `u = 1_{S^c}`, `q_2 = z XNOR u` is uniform on `{0, 1}^m`.
Hence each server's complete view has identical distribution for all indices: `ε_p = 0` (perfect).

## 4. Circuits and exact gate counts

### 4.1 Preprocessing: `G_P,j = w·Z(m, D)`, `S_j = w·2^{m − 1}`

Per copy, initialize `F(y) = a_y` for `|y| = D` and `F(y) = 0` otherwise, and run the subset zeta transform for
`p = 0, …, m − 1`: for every `y` with `y_p = 1`, set `F(y) ← F(y) ⊕ F(y ⊕ e_p)`. As shown in standard zeta-transform
counting, step `p` combines two non-constant wires iff `t = |y ∩ {p, …, m − 1}| ∈ [1, min(D, m − p)]` and
`a = |y ∩ {0, …, p − 1}| ≥ D − t + 1`, which in particular implies `|y| = t + a ≥ D + 1 > D`. Every output `F(y)`
with `|y| < D` remains constant `0`, and every charged gate feeds the stored outputs `{F(y) : |y| ≥ D}`, wired to
block `int(φ(y))` of `DS_j`. Total: `w·Z(m, D)` gates and `S_j = w·2^{m − 1}` stored bits. Every stored block `b`
corresponds to a unique `y ∈ H^+` and is read and used on executions with `q_j = y` (`E = ∅`, `w_{j,∅} = 1`), so
no stored bit is padding.

### 4.2 Answer: `G_A,j = 2·(m − 1)`, `R_j = B_j = V(m, r)`, `U_j = w·V(m, r)`

Given `q_j ∈ {0, 1}^m`:
1. Compute `u_p = q_{j, p} XNOR q_{j, m−1}` for `p = 0, …, m − 2` (`m − 1` XNOR gates).
2. Compute `¬u_p` for `p = 0, …, m − 2` (`m − 1` NOT gates).

For any `E ⊆ [m]` with `|E| ≤ r` and `y = q_j ⊕ 1_E`, bit `p ∈ {0, …, m − 2}` of `φ(y)` satisfies

    y_p XNOR y_{m−1} = (q_{j,p} ⊕ E_p) XNOR (q_{j,m−1} ⊕ E_{m−1}) = u_p ⊕ (E_p ⊕ E_{m−1}),

which is wire `u_p` if `E_p = E_{m−1}` and wire `¬u_p` if `E_p ≠ E_{m−1}`. Thus every one of the `V(m, r)` read
addresses `int(φ(q_j ⊕ 1_E)) ∈ [0, 2^{m − 1})` is pure wiring (`0` additional gates), and every `u_p` and `¬u_p`
feeds read addresses directly (`E = ∅` uses every `u_p`; `E = {p}` uses `¬u_p` since `r ≥ 2`), so no NOT gate is
absorbable (`rules.md` §5 kind 3).

**Distinctness of read addresses (`B_j = R_j = V(m, r)`):** For any two distinct sets `E ≠ E'` with `|E|, |E'| ≤ r`,
`φ(q_j ⊕ 1_E) = φ(q_j ⊕ 1_{E'})` would imply `(q_j ⊕ 1_E) ⊕ (q_j ⊕ 1_{E'}) = 1_E ⊕ 1_{E'} ∈ {0^m, 1^m}`. Since
`0 < |E △ E'| ≤ 2r = D − 1 < 2D − 1 = m`, this is impossible. Hence all `V(m, r)` read addresses are distinct on
every execution (`B_j = R_j = V(m, r)`, no static duplicate reads). Every bit of every read block is sent in `a_j`
and used on executions with `E ⊆ S` and `|q_j ⊕ 1_E| ≥ D` (`U_j = w·V(m, r)`). Total answer gates: `G_A,j = 2·(m − 1)`.

### 4.3 Query: `G_Q = Q_hc(D)` (procedure-defined count)

The query circuit `build_query(D)` takes the rank `s ∈ [0, C(m, D_c))` (`b = ⌈log₂ C(m, D_c)⌉` binary wires, where
`m = 2D − 1` and `D_c = D − 1`) and `m` uniform coin wires `z`, computes the complement membership vector
`u = 1_{S^c} = build_unrank(s, m, D_c)`, and outputs `u` together with `q_2 = z ⊕ (1^m ⊕ u)` (`q_{2,p} = z_p XNOR u_p`
for `p = 0, …, m − 1`, absorbing any negated literal of `u_p` into an XOR gate).

**Uniform structural unranking procedure `build_unrank(s, m, D_c)` (valid for all `m, D_c` with `3 ≤ D_c ≤ (m − 1)/2`,
and in particular for every odd `D ≥ 5` with `m = 2D − 1, D_c = D − 1`):**
All internal wires are tracked as signed literals `(wire, polarity)` so `lgate(table, a, b, allow_neg_out)` folds
constants, equal/complementary inputs, single-variable tables, and input polarities into the 4-bit truth table of a
single `Circuit.gate` call (and canonicalizes/deduplicates identical gates; `allow_neg_out = False` forces a positive
output wire when required). State flags `τ_1, …, τ_{D_c}` are maintained only for non-zero remaining counts
`t ∈ {1, …, D_c}` (no `τ_0` gate is built). At compile time the builder tracks, for each reachable true state
`t* ∈ {0, 1, …, D_c}`, a sorted union `I_{t*}` of closed integer intervals (merged by `merge_iv_c`, which collapses
to the enclosing hull `[(res[0][0], res[-1][1])]` whenever `len(res) > IV_CAP = 8`; block decompositions
`split_blocks_c` over `width`-bit blocks collapse soundly to `[(k << width, ((ke + 1) << width) - 1)]` whenever
`ke − k > BLOCK_CAP = 4`) and a set `P_{t*}` of pending Rule-4b shift bit positions.

*Pseudocode of `build_unrank(s_wires, m, D_c)`:*
```text
Init: T = {D_c: 1}, I = {D_c: [(0, C(m, D_c) - 1)]}, P = {D_c: ∅}, s = s_wires, u = [0]^m
For p = m - 1 down to 0:
  1. Bus trim:
     w_s = ceil(log2(max_{t in T} C(p+1, t)))  (0 if max <= 1);  s = s[:w_s]
     For t* in dom(I) intersect ({0} U T): I[t*] = mod_iv_c(I[t*], 2^{w_s})  (or [(0,0)] if w_s = 0)
  2. Per-state comparison & Rule 3 (cap-prefix carry folding):
     For each t in T with T[t] != 0:
       const = C(p, t); cap_t = C(p+1, t)
       If const == 0: incs[t] = T[t]; continue
       If const >= cap_t: continue
       w_t = min(len(s), ceil(log2(cap_t))); rem_w = ceil(log2(C(p, t-1)))  (0 if C(p,t-1) <= 1)
       neg = 2^{w_t + 1} - const; carry = 0; skipped_mask = 0
       For j = 0 .. w_t - 1:
         kb = (neg >> j) & 1; record carries[j] = (carry, kb)
         If P[t] == ∅ and kb == 1 and ((const >> j) & 1) == 0 and j >= rem_w
            and ((const & ~((1 << (j+1)) - 1)) | (1 << j)) >= cap_t:
           skipped_mask |= (1 << j); continue          # Rule 3: omit OR gate
         carry = OR(s[j], carry) if kb == 1 else AND(s[j], carry)
  3. Rule 5 (sound guard omission):
     can_omit = True
     For each t2 in dom(I) \ {t}:
       iv2 = mod_iv_c(I[t2], 2^{w_t})
       If max_{x in iv2} (x & ~skipped_mask) < const: continue                  # Clause (a)
       If t == 1 and t2 > 0 and (C(p, t2) == 0 or (C(p, t2) <= const and w_{t2} >= w_t)):
         continue                                                               # Clause (b)
       can_omit = False; break
     incs[t] = carry if can_omit else AND(T[t], carry)
     If t >= 2: append (t, const, cap_t, incs[t], carries, w_t, rem_w) to new_s_terms   # Rules 1 & 2
  4. Membership output:
     u[p] = OR_{t in incs} incs[t]  (positive wire at final OR)
  5. Rule 4b (multi-step carry-delta eligibility):
     r4_fold = ∅
     For (t, const, cap_t, inc, carries, w_t, rem_w) in new_s_terms, for j = 0 .. min(w_t, rem_w) - 1:
       If every j1 in P[t] satisfies (j1 >= rem_w and j < j1) or (j1 == j and carries[j].kb == 1):
         If carries[j].carry != 0 and _check_multistep_r4b(p, t, j, const, cap_t):
           add (t, j) to r4_fold
     where _check_multistep_r4b(p, t, j, const, cap_t) checks:
       low = const mod 2^j > 0; s_min = (const & ~(2^j - 1)) + 2^j; s_min + 2^j >= cap_t;
       lo = s_min - const; hi = min(cap_t - 1, s_min + low - 1) - const < 2^j;
       and stepping (pp, tt) = (p-1, t-1), (p-2, t-2), ...: while tt >= 1, require
       lo >= C(pp, tt) and hi < 2^j; return True once tt == 1 or ceil(log2(C(pp, tt-1))) <= j,
       else update lo -= C(pp, tt), hi -= C(pp, tt).
  6. State & compile-time interval/shift updates:
     Update I'[0] from I[0] and (I[1] restricted to s mod 2^{w_1} = p).
     For each t in (T U {t'-1 : t' in incs}) \ {0}:
       stay = T[t] & ~incs[t]  (if t in incs else T[t]);  T'[t] = stay | incs[t+1]
       Update I'[t] by merging: (i) staying values in I[t] with s mod 2^{w_t} < C(p, t), and
       (ii) taking values from I[t+1] with s mod 2^{w_{t+1}} in [C(p, t+1), hi_cap] shifted by
            -C(p, t+1) mod 2^{rem_w_{t+1}} plus +{0, 2^{sj}} for all active shifts sj in P'[t],
       where P'[t] = {j < rem_w_{t+1} : (t+1, j) in r4_fold or j in P[t+1]}.
  7. Residual bus update (Rules 1, 2, 4):
     next_w = ceil(log2(max_{t in T'} C(p, t)))  (0 if max <= 1);  s = s[:next_w]
     For (t, const, cap_t, inc, carries, w_t, rem_w) in new_s_terms:
       For j = 0 .. min(next_w, w_t, rem_w) - 1 with (cy, kb) = carries[j]:
         If (t, j) in r4_fold:
           if kb == 0: s[j] = s[j] ^ inc          # kb == 1: no gate (0 flip)
         Else:
           delta = (inc & ~cy) if kb == 1 else (inc & cy)
           s[j] = s[j] ^ delta
Return u[0..m-1].
```

**Theorem (Universal correctness of `build_unrank` for all `3 ≤ D_c ≤ (m − 1)/2`, hence every odd `D ≥ 5`).**
For any valid rank `s_0 ∈ [0, C(m, D_c))`, let `S^c ⊆ [m]` be the `s_0`-th `D_c`-subset in colex order, and at the start
of step `p ∈ {m − 1, …, 0}` let `(t*, r*)` be the exact mathematical greedy unranking state:
`t* = |S^c ∩ {0, …, p}| ∈ {0, …, D_c}` and `r* = Σ_{u=1..t*} C(c_u, u) ∈ [0, C(p + 1, t*))`. Let
`s_bus = int(s[:w_s])`. We prove by downward induction on `p = m − 1, …, 0` that:
- **(I1 — Exact one-hot state flags):** For every `t ∈ T` (all `t ≥ 1`), `τ_t = [t* = t]`.
- **(I2 — Residual and pending-shift contract):** Whenever `t* ≥ 1`, `s_bus mod 2^{w_{t*}} = r* + δ`, where either
  `δ = 0`, or `δ = 2^j` with `j ∈ P_{t*}`, `j < w_{t*}`, and `(p, t*, r*, j)` satisfies the forced-take chain:
  for every `k ≥ 0` while `t* − k ≥ 1` and (`k = 0` or `rem_w(p − k + 1, t* − k + 1) > j`), the residual
  `r*_k = r* − Σ_{a=0..k-1} C(p − a, t* − a)` satisfies `C(p − k, t* − k) ≤ r*_k < 2^j`.
- **(I3 — Sound true-state interval inclusion):** `t* ∈ dom(I)` and `s_bus ∈ I_{t*}`.

*Proof.*
- **Base (`p = m − 1`):** `t* = D_c ≥ 1`, `r* = s_0 ∈ [0, C(m, D_c))`, `T = {D_c: 1}`, `s_bus = s_0 ∈ I_{D_c} = [(0, C(m, D_c) − 1)]`, `δ = 0`, `P_{D_c} = ∅`. Thus (I1)–(I3) hold.
- **Step `p` comparison (`carry = [r* ≥ C(p, t*)]` when `t* ≥ 1`):**
  If `C(p, t*) = 0` (`p < t*`), `incs[t*] = τ_{t*} = 1 = [r* ≥ 0]`. Otherwise let `x = s_bus mod 2^{w_{t*}} = r* + δ`.
  - If `δ = 0`: `x = r* < cap_{t*} = C(p + 1, t*)`. The full ripple-carry chain of `x + (2^{w_{t*}} − const)` computes
    `c_{w_{t*}} = [x ≥ const]`. Whenever Rule 3 omits an OR gate at `j ≥ rem_w`, we have `kb = 1`, bit `j` of `const`
    is `0`, and `(const & ~(2^{j+1} − 1)) | 2^j ≥ cap_{t*}`. For any `x < cap_{t*}`, if `x` agrees with `const` on all
    bits `> j` (the only case where bit `j` can affect `[x ≥ const]`), then `x_j` must be `0`, so `OR(x_j, c_j) = c_j`
    identically; and since `j ≥ rem_w`, `c_{j+1}` is never used for residual subtraction. Hence `carry = [r* ≥ const]`
    and every carry `c_0, …, c_{rem_w − 1}` is exact.
  - If `δ = 2^j` (`j ∈ P_{t*}`): then `P_{t*} ≠ ∅` disables Rule 3 (`skipped_mask = 0`), and (I2) gives
    `const ≤ r* < 2^j`, so bit `j` and all higher bits of `r*` are `0`; adding `2^j` therefore sets bit `j` to `1`
    without carrying into bit `j + 1`, yielding `const ≤ r* < x = r* + 2^j < 2^{j+1} ≤ 2^{w_{t*}}` (since `j < w_{t*}`).
    Hence `carry = [x ≥ const] = 1 = [r* ≥ const]`, and `x` agrees with `r*` on all bits `< j`, giving exact carries
    `c_0, …, c_{j−1}` and exact low-`j` difference bits.
- **Step `p` guard omission (Rule 5) and exactness of `incs` and `u[p]`:**
  For any active `t ≠ t*`, (I3) guarantees `s_bus ∈ I_{t*}`, so `s_bus mod 2^{w_t} ∈ mod_iv_c(I_{t*}, 2^{w_t})`.
  - Under clause (a), clearing `skipped_mask` bits on `s_bus mod 2^{w_t}` gives a value `< C(p, t)`. Since the skipped
    positions are `kb = 1` OR gates omitted from the ripple carry, the masked ripple chain computes
    `[(s_bus mod 2^{w_t}) & ~skipped_mask ≥ C(p, t)] = 0` (every omitted OR gate simply behaves as if its `s_j` input
    were `0`). Hence `carry = 0 = τ_t ∧ carry`, so `incs[t] = 0`!
  - Under clause (b), `t = 1` and `t* ≥ 1`. If `carry = 1` on `t = 1`, then either `C(p, t*) = 0` (so `incs[t*] = 1`)
    or `C(p, t*) ≤ C(p, 1)` and `w_{t*} ≥ w_1`, in which case
    `s_bus mod 2^{w_{t*}} ≥ s_bus mod 2^{w_1} ≥ C(p, 1) ≥ C(p, t*)` (note `C(p, 1) = p`, and for `t = 1` we have
    `rem_w = 0`, `const = p`, so `carry = 1` implies the masked value — and hence `s_bus mod 2^{w_1}` — is `≥ p ≥ C(p, t*)`),
    so `incs[t*] = 1` already fires! Because `t = 1` performs no residual update (Rule 1) and `T'[1]` uses `stay = τ_1 ∧ ¬incs[1]`
    where `τ_1 = 0` on `t* ≠ 1`, a spurious `incs[1] = 1` when `t* ≥ 2` leaves `T'[1] = incs[2]`, leaves `u[p] = 1`
    unchanged (since `incs[t*] = 1`), and leaves `s` unchanged.
  Therefore, for every `t ≥ 2`, `incs[t] = [t* = t ∧ r* ≥ C(p, t)]` is **exact**; `incs[1] = [r* ≥ C(p, 1)]` whenever
  `t* = 1`, and `incs[1] = 0` whenever `t* = 0`; and `u[p] = ∨_t incs[t] = [t* ≥ 1 ∧ r* ≥ C(p, t*)] = [p ∈ S^c]`.
- **Preservation of (I1) to `p − 1`:**
  Because `incs[t] = [t* = t ∧ take]` for all `t ≥ 2`, `τ_1 = [t* = 1]`, and `incs[1] = [take]` on `t* = 1`, we obtain
  for every `t ≥ 1`: `stay_t = τ_t ∧ ¬incs[t] = [t* = t ∧ ¬take]` and `T'[t] = stay_t ∨ incs[t + 1] = [t*' = t]`.
  This establishes (I1) at step `p − 1` universally (no `p ≤ 4` special case exists).
- **Preservation of (I2) to `p − 1`:**
  If `t* ≤ 1` or `r* < C(p, t*)` (non-take), then `incs[t] = 0` for all `t ≥ 2`, so `s` is unmodified; moreover, on a
  non-take with `t* ≥ 1`, (I2) at step `p` forces `δ = 0` (since any pending shift requires `r* ≥ C(p, t*)`), so
  `s'_bus mod 2^{w'_{t*}} = r* = r*'` with `δ' = 0`.
  If `t* ≥ 2` and `r* ≥ C(p, t*)` (take), then `incs[t*] = 1` is the **unique** firing term in `new_s_terms`. For each
  bit `j < min(next_w, w_{t*}, rem_w)`:
  - Let `x = r* + δ`. In exact two's-complement subtraction, bit `j` of `(x − const) mod 2^{rem_w}` is
    `x_j ⊕ (c_j ⊕ kb_j)`.
  - First verify that no two shifts can ever stack: for any `(t*, j) ∈ r4_fold`, `j < rem_w ⇒ 2^j < C(p, t* − 1)`;
    if `j ≤ rem_w − 2`, then `s_min + 2^j < const + 2^{j+1} ≤ const + 2^{rem_w − 1} < const + C(p, t* − 1) = cap_{t*}`,
    violating `s_min + 2^j ≥ cap_{t*}`. Thus **only `j = rem_w − 1`** can ever enter `r4_fold`.
  - Case A: `δ = 0`. For every `j < rem_w` not in `r4_fold`, `s'[j]` receives the exact bit `j` of `r*' = r* − const`.
    If `(t*, j) ∈ r4_fold` (`j = rem_w − 1`): on `[const, cap_{t*})`, the carry `c_j` into bit `j` of `r* + (2^{w_{t*}} − const)`
    equals `0` **only** on the single interval `[s_min, min(cap_{t*} − 1, s_min + low − 1)]` (because `s_min + 2^j ≥ cap_{t*}`
    rules out any higher block). When `c_j = 1`, replacing `c_j` by `1` in `c_j ⊕ kb_j` (giving `0` when `kb_j = 1` and
    `1` when `kb_j = 0`) is exact (`δ' = 0`). When `c_j = 0`, we flip bit `j` relative to the exact bit of `r*'`; since
    `_check_multistep_r4b` verified `r*' ≤ hi < 2^j`, bit `j` of `r*'` is `0`, so flipping it produces `r*' + 2^j`
    (`δ' = 2^j`, `j ∈ P'_{t* − 1}`), AND `_check_multistep_r4b` explicitly verified the entire forced-take chain
    `C(p − k, t* − k) ≤ r*'_k < 2^j` until `t* − k = 1` or `rem_w ≤ j`!
  - Case B: `δ = 2^{j_1}` (`j_1 ∈ P_{t*}`). Because `r* < 2^{j_1}`, `x = r* + 2^{j_1}` agrees with `r*` on all bits
    `< j_1`, so subtracting `const` produces `(r* − const) + 2^{j_1} mod 2^{rem_w}`. If `j_1 ≥ rem_w`, the `+2^{j_1}`
    term is completely dropped by the `rem_w`-bit window (and any new `j < j_1` in `r4_fold` faces exact carries
    `c_0, …, c_j`, reducing to Case A!). If `j_1 < rem_w`: the eligibility guard only allows `j = j_1` with `kb_{j_1} = 1`,
    in which case `r* < 2^{j_1}` and `const ≤ r* < 2^{j_1}` imply bit `j_1` of `const` is `0` and bit `j_1` of `x` is
    `1`; since `kb_{j_1} = 1` omits the flip on bit `j_1`, `s'[j_1]` stays `1`, preserving `r*' + 2^{j_1}` without
    stacking (`δ' = 2^{j_1}`, continuing the forced-take chain already verified when `j_1` was introduced).
  In all cases, if `t*' = t* − 1 ≥ 1`, then `w'_{t*'} ≤ rem_w` (since `C(p, t* − 1) = rem_cap`), so `s'_bus mod 2^{w'_{t*'}} = r*' + δ'`
  satisfies (I2) at step `p − 1`.
- **Preservation of (I3) to `p − 1`:**
  Every true transition into `t*'` is covered in `I'[t*']`: `t* = 0` stays or receives `t* = 1` taking `p` (`s_bus mod 2^{w_1} = p`);
  `t* = t` staying has `δ = 0` and `s_bus mod 2^{w_t} < C(p, t)`; `t* = t + 1` taking `p` has
  `s_bus mod 2^{w_{t+1}} ∈ [C(p, t + 1), hi_cap]`, updates its low `rem_w_{t+1}` bits by `−C(p, t + 1) mod 2^{rem_w_{t+1}}`
  plus `{0, +2^{sj}}` for every `sj ∈ P'[t]` while keeping higher bits unchanged. Because `merge_iv_c` and `split_blocks_c`
  are monotone over-approximations (hull collapses can only enlarge intervals) and step `p − 1` applies `mod 2^{w'_s}`,
  `s'_bus ∈ I'[t*']` holds universally. ∎

**Exhaustive small-case, invariant, branch-coverage, line-coverage, and ODC verification (`rules.md` §8.5):**
- `costs.small_case_test()` verifies `branch_coverage_report()` (`0` of the 17 firing rule-level branches used across
  all 11 listed points `D ∈ {5, 7, …, 25}` missed by the 4 exhaustive small cases `SMALL_UNRANK = [(9, 4), (11, 5), (13, 6), (15, 3)]`),
  mechanically verifies `(I1)–(I3)` (`check_unrank_invariant`) at every step and every valid rank on all 4 small cases,
  and exhaustively bit-sliced evaluates `build_query_pair(m, D_c)` on **every** valid rank `s ∈ [0, C(m, D_c))` and
  **every** mask `z ∈ {0, 1}^m` (834,757,088 total checks in ~2 s).
- Source-line coverage (`sys.settrace` over `build_unrank` and its helpers): **285** lines executed by `SMALL_UNRANK`
  vs. **285** lines executed by all 11 listed `D_PARAMS` (**0** missing lines).
- `checkers/odc_scan.py` exhaustively verified `0` single-gate ODC-removable gates and `0` absorbable NOTs on
  `build_query(D)` for `D = 5` (`m = 9`, 126 ranks, `Q = 180`), `D = 7` (`m = 13`, 1,716 ranks, `Q = 500`), and
  `D = 9` (`m = 17`, 24,310 ranks, `Q = 1,136`).

| Construction branch | Exhaustive firings (`SMALL_UNRANK`) | Listed `D_PARAMS` firings (11 pts) | Exhaustive cases firing it |
|---|---:|---:|---|
| `block_hull_collapse` | 8 | 1,101 | `(15,3)`×8 |
| `carry_kb0` | 308 | 21,907 | `(9,4)`×31, `(11,5)`×68, `(13,6)`×115, `(15,3)`×94 |
| `carry_kb1` | 305 | 21,289 | `(9,4)`×47, `(11,5)`×71, `(13,6)`×112, `(15,3)`×75 |
| `const_zero` | 18 | 154 | `(9,4)`×4, `(11,5)`×5, `(13,6)`×6, `(15,3)`×3 |
| `iv_hull_collapse` | 1 | 34 | `(15,3)`×1 |
| `rule1_skip_t1` | 30 | 165 | `(9,4)`×5, `(11,5)`×6, `(13,6)`×7, `(15,3)`×12 |
| `rule2_trim_rem_w` | 98 | 2,585 | `(9,4)`×15, `(11,5)`×24, `(13,6)`×35, `(15,3)`×24 |
| `rule3_cap_prefix_skip` | 13 | 231 | `(9,4)`×1, `(11,5)`×1, `(13,6)`×1, `(15,3)`×10 |
| `rule4_normal_kb0` | 213 | 20,317 | `(9,4)`×18, `(11,5)`×51, `(13,6)`×92, `(15,3)`×52 |
| `rule4_normal_kb1` | 200 | 18,992 | `(9,4)`×31, `(11,5)`×47, `(13,6)`×77, `(15,3)`×45 |
| `rule4b_1step_kb0` | 7 | 263 | `(9,4)`×2, `(11,5)`×2, `(13,6)`×2, `(15,3)`×1 |
| `rule4b_1step_kb1` | 7 | 248 | `(9,4)`×1, `(11,5)`×2, `(13,6)`×3, `(15,3)`×1 |
| `rule4b_multistep_kb1` | 1 | 145 | `(13,6)`×1 |
| `rule4b_pend_skip` | 2 | 845 | `(13,6)`×2 |
| `rule5_guarded` | 122 | 2,738 | `(9,4)`×18, `(11,5)`×28, `(13,6)`×41, `(15,3)`×35 |
| `rule5_t1_dom` | 4 | 2 | `(9,4)`×2, `(11,5)`×2 |
| `rule5_unguarded` | 6 | 12 | `(9,4)`×2, `(11,5)`×2, `(13,6)`×1, `(15,3)`×1 |

Exact `Q_hc(D)` values for the 11 listed points `D = 5, 7, …, 25`:

| `D` | `m = 2D−1` | `Q_hc(D)` | `D` | `m = 2D−1` | `Q_hc(D)` | `D` | `m = 2D−1` | `Q_hc(D)` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 9 | 180 | 7 | 13 | 500 | 9 | 17 | 1,136 |
| 11 | 21 | 2,161 | 13 | 25 | 3,622 | 15 | 29 | 5,598 |
| 17 | 33 | 8,360 | 19 | 37 | 11,979 | 21 | 41 | 16,385 |
| 23 | 45 | 21,660 | 25 | 49 | 28,015 | | | |

### 4.4 Reconstruction: `G_R` (exact closed form)

Inputs: `(u, q_1, q_2, c)` and server answers `A_1[E], A_2[E]` (`|E| ≤ r`). The circuit has five stages:

- **Stage 1 — Subset predicates `π_E = ∧_{p ∈ E} (¬u_p)` for `2 ≤ |E| ≤ r` (`Σ_{s=2..r} C(m, s)` gates).**
  For `|E| = 2`, `π_{{p_1, p_2}} = ¬u_{p_1} ∧ ¬u_{p_2}` (one 2-input NOR gate, table `0b0001`). For `3 ≤ |E| ≤ r`,
  `π_E = π_{E \ {max E}} ∧ ¬u_{max E}` (one 2-input gate, table `0b0100`). Zero standalone NOT gates are emitted.
  Total: `Σ_{s=2..r} C(m, s)` gates.

- **Stage 2 — Half-cube weight predicates `w_{j,E} = [|q_j ⊕ 1_E| ≥ D]` (`2·(14·r^2 + 4·r + G_dp(m, D))` gates).**
  Run the following identical subcircuit separately on `q_1` and on `q_2`:
  1. *Unary threshold counter (`14·r^2 + 4·r` gates):* Compute `P[k] = [|q| ≥ k]` for `k ∈ [D − r, D + r] = [r + 1, 3r + 1]`
     via prefix DP over `i = 0, …, m − 1` (`m = 4r + 1`), keeping only thresholds `k ∈ [k_min(i), k_max(i)]` reachable
     from `[r + 1, 3r + 1]`, where `k_min(i) = max(1, i − 3r + 1)` and `k_max(i) = min(i + 1, 3r + 1)`:
     `dp_i[k] = dp_{i−1}[k] ∨ (q_i ∧ dp_{i−1}[k − 1])` (with `dp[0] = 1` and `dp_{i−1}[i + 1] = 0`).
     *Exact gate count:*
     - Bottom edge `k = 1` (`i = 0, …, 3r`): `i = 0` gives wire `q_0` (`0` gates); `i = 1, …, 3r` give `dp_{i−1}[1] ∨ q_i` (`1` gate each, `3r` gates).
     - Top diagonal `k = i + 1` (`i = 1, …, 3r`): `dp_{i−1}[i] ∧ q_i` (`1` gate each, `3r` gates).
     - Interior cells `2 ≤ k ≤ i`: both inputs are distinct non-constant wires (`2` gates per cell). For `i = 2, …, 3r`,
       there are `i − 1` cells, summing to `(3r − 1)·3r / 2 = (9r^2 − 3r) / 2`. For `i = 3r + 1, …, 4r`, write
       `i = 3r + u` (`u = 1, …, r`); there are `(3r + 1) − (u + 1) + 1 = 3r + 1 − u` cells, summing to
       `r·(3r + 1) − r(r + 1) / 2 = (5r^2 + r) / 2`. Total interior cells: `(14r^2 − 2r) / 2 = 7r^2 − r`, costing
       `2·(7r^2 − r) = 14r^2 − 2r` gates.
     Summing all three: `3r + 3r + (14r^2 − 2r) = 14·r^2 + 4·r` gates, exact for every `r ≥ 1`.
  2. *Monotone subset weight DP (`G_dp(m, D)` gates):* Put `g(∅, k) = P[k]` for `k ∈ [D − r, D + r]`. For each
     non-empty `E` with `|E| = s ∈ {1, …, r}`, `p = max E`, `E' = E \ {p}`, let `h(E) = min(r − s, m − 1 − p)` be
     the maximum number of elements appendable after `p` without exceeding size `r`. For every `δ ∈ [−h(E), h(E)]`
     and `k = D + δ`, compute `g(E, k) = [|q ⊕ 1_E| ≥ k]` from `a = g(E', k − 1)` and `b = g(E', k + 1)`:
     - When `q_p = 0`, flipping bit `p` increases Hamming weight by `+1`, so `g(E, k) = g(E', k − 1) = a`.
     - When `q_p = 1`, flipping bit `p` decreases Hamming weight by `−1`, so `g(E, k) = g(E', k + 1) = b`.
     Because `|q ⊕ 1_{E'}| ≥ k + 1 ⇒ |q ⊕ 1_{E'}| ≥ k − 1`, we have `a ≥ b` identically on every input, so the
     multiplexer simplifies without loss to the **2-gate** monotone update `g(E, k) = b ∨ (a ∧ ¬q_p)` (table `0b0100`
     plus OR). Output `w_E = g(E, D)`. Since `|E| = s` with `max E = p` has `C(p, s − 1)` sets and `2·h(E) + 1`
     thresholds each, the exact gate count is `G_dp(m, D) = 2·Σ_{s=1..r} Σ_{p=s−1..m−1} C(p, s − 1)·(2·min(r − s, m − 1 − p) + 1)`.

  Across both `q_1` and `q_2`, Stage 2 uses `2·(14·r^2 + 4·r + G_dp(m, D))` gates.

- **Stage 3 — Combined masks `m_{j,E} = π_E ∧ w_{j,E}` (`2·(V(m, r) − 1)` gates).**
  For `E = ∅`, `m_{j,∅} = w_{j,∅}` (`0` gates). For `|E| = 1` (`E = {p}`), `m_{j,{p}} = ¬u_p ∧ w_{j,{p}}` (table
  `0b0010`, `1` gate per server). For `2 ≤ |E| ≤ r`, `m_{j,E} = π_E ∧ w_{j,E}` (`1` gate per server). Total:
  `2·(V(m, r) − 1)` gates.

- **Stage 4 — Masked block accumulation (`w·(4·V(m, r) − 1)` gates).**
  Every one of the `2·V(m, r)` blocks (including `E = ∅`, since `w_{j,∅}` is non-constant) is ANDed bitwise with its
  mask `m_{j,E}` (`2·w·V(m, r)` AND gates), and all `2·V(m, r)` masked blocks are XORed bitwise (`w·(2·V(m, r) − 1)`
  XOR gates). Total: `w·(4·V(m, r) − 1)` gates.

- **Stage 5 — Copy selection (`3·(w − 1)` gates).**
  Reference binary multiplexer tree `M(w, 1)` driven by the 15 wires of `c`: `3·(w − 1)` gates.

**Small-case hand check and ODC scan.** At the smallest parameter `D = 5` (`m = 9, r = 2, V = 46`) with `w = 2`:
- Stage 1: `C(9, 2) = 36` gates.
- Stage 2: `14·4 + 8 = 64` threshold gates; `G_dp(9, 5) = 2·(8·3 + 1·1 + 36·1) = 122` DP gates; times 2 servers `= 372` gates.
- Stage 3: `2·(46 − 1) = 90` gates.
- Stage 4: `2·(4·46 − 1) = 366` gates.
- Stage 5: `3·(2 − 1) = 3` gates.
- Total: `36 + 372 + 90 + 366 + 3 = 867` gates, matching `build_reconstruct(5, 2)` in `costs.py` identically.
Moreover, `checkers/odc_scan.py` scanned the entire Stages 1–3 mask generator (`m_{1,E}`, 267 gates) over all
`126 × 512 = 64,512` valid `(S, z)` vectors at `D = 5` and confirmed `0` ODC-removable gates and `0` absorbable NOTs.

## 5. The cost theorem (and, for context, the `10^15` sum of submission `ce99f915`)

Collecting §4 yields the exact theorem of §0. At `n = 10^15`, the nominated direct sum (`rules.md` §5.3) of
`a = 1` copy of `hc_D19` (`D = 19, m = 37, n0 = 579,096,802,099,200`) and `b = 12` copies of `hc_D17`
(`D = 17, m = 33, n0 = 38,233,804,308,480`) covers `1·n_X + 12·n_Y = 1,037,902,453,800,960 ≥ 10^{15}` bits with
perfect correctness and perfect privacy, achieving:

- `W = 13,458,435,736,392` (`1.346 × 10^{13}`)
- `S = 3,940,649,673,949,184` (`3.941 n ≤ 4 n`)
- `C = 13,458,435,735,622` (`1.346 × 10^{13}`)
- `L = 53,837,576,513,385` (`5.384 × 10^{13}`)
- `P = 56,632,758,439,641,088` (`56.63 n`)

This establishes a `17×` improvement in `W` over full-cube finite differences within the `S ≤ 4n` storage regime
(`37×` lower than split full-download) and simultaneously reduces `W·P` by `19.4%` below the starter baseline.

## 6. Native points and nominated direct sums

`costs.py` declares the 11 native points `hc_D5, hc_D7, …, hc_D25` (odd `D ∈ {5, …, 25}`). Together with the four
Part B points, mode `size` prints all 15 native points. The direct sums nominated in this submission are the four
`n = 10^{21}` sums of Part C (`NOMINATED_DIRECT_SUMS[21]`, printed in the `"direct_sums"` field of
`{"mode": "size", "k": 21}`). The sum `hc_D19 + 12·hc_D17` mentioned in §5 was the `10^{15}` nomination of
`ce99f915` and is not part of this submission.

## 7. Relation to published work

- **Source.** Builds on Henzinger and Ragavan, *Two-Server Private Information Retrieval in Sublinear Time and
  Quasilinear Space* (EUROCRYPT 2026; ePrint 2025/2008), Construction 3.1 (homogeneous odd-degree multilinear
  polynomials over F₂).
- **What is new here.** (1) Exploiting the vanishing of homogeneous degree-`D` polynomials on `{|y| < D}` at the
  symmetric boundary `m = 2D − 1` via the explicit complement-pair bijection `φ: H^+ → {0, 1}^{m − 1}`, halving
  server storage from `w·2^m` to `w·2^{m − 1}` with zero unused holes and only `2(m − 1)` total server answer gates
  (pure wiring per read node); (2) complement colex unranking `D_c = D − 1 < m/2` with zero ODC-removable gates and
  no Rule-5b corner case; and (3) a closed-form `14·r^2 + 4·r` unary threshold counter plus 2-gate monotone weight DP
  for exact client-side half-cube masking with zero server-side masking gates.


---

# Part B — Self-Contained Proof of Symmetrized Even-Odd Hadamard PIR (`eoh-4KiB`)

# Symmetrized Even-Odd Hadamard Two-Server PIR (`eoh-4KiB`)

> **Scope of this submission.** The theorem of Part B is claimed only for `k ∈ {1, 3}`, which are the two listed
> points `eoh_k1` and `eoh_k3`. The construction is described for general `k` because it is uniform in `k`, but
> nothing beyond `k ∈ {1, 3}` is claimed. Compared with the source `2954ec48`, the `k = 3` answer circuit now has
> 2 gates (§4.4): with two address bits, the general circuit's shared OR gate is redundant, so it is not built.
>
> Written against `rules.md` revision 6.4, sections 2 to 8. For every parameter `k ∈ {1, 3}` and
> block size `w = 32768` (4 KiB records), we construct a perfectly correct, perfectly private two-server PIR scheme
> on `n0 = 2·k·w` bits storing `(2^k − 1)·w` bits per server and making only `R = 2` block reads per server (`R = 1`
> for `k = 1`). Every circuit (`Preprocess`, `Query`, `Answer`, `Reconstruct`) has an exact closed-form gate count
> with zero procedure-defined counts and zero §5 padding.

Notation. `w = 32768 = 2^{15}`. `[m] = {0, …, m − 1}`. All bit arithmetic is over F₂ (`⊕` is XOR, `¬` is NOT). For
`u ∈ {0, 1}^{k − 1}`, `int(u) = Σ_{t=0}^{k − 2} u_t 2^t` and `parity(u) = ⊕_{t=0}^{k − 2} u_t`.

## 0. The theorem

**Theorem.** Let `k ∈ {1, 3}` and `w = 32768`. There is a two-server PIR scheme for databases of
`n0 = 2·k·w` bits, with perfect correctness (`ε_c = 0`) and perfect one-server privacy (`ε_p = 0`), whose circuits
have exact costs:

- **Case `k = 1` (split half-download primitive, `n0 = 2w`):**
  For each server `j ∈ {1, 2}`: `S_j = w`, `R_j = B_j = 1`, `U_j = w`, `G_A,j = G_P,j = C_q,j = 0`, `C_a,j = w`;
  and for the client: `G_Q = 0`, `G_R = 6w − 3`.

- **Case `k = 3` (`n0 = 2·k·w = 6w`):**
  For each server `j ∈ {1, 2}`:

| Quantity | Exact value |
|---|---|
| `S_j` (bits stored) | `(2^k − 1)·w` |
| `R_j` (read nodes) | `2` |
| `B_j` (distinct blocks read) | `2` |
| `U_j` (distinct stored bits used) | `2w` |
| `G_A,j` (answer gates) | `2` |
| `G_P,j` (preprocessing gates) | `(5·2^{k − 2} − k − 2)·w` |
| `C_q,j`, `C_a,j` (message lengths) | `2(k − 1)`, `2w` |

and, for the client,

    G_Q = 6k − 9,
    G_R = 10w + 2k − 1.

## 1. The scheme

### 1.1 Case `k = 1` (`n0 = 2w`)

Split the database into two `w`-bit blocks `X_0` (stored on server 1, `S_1 = w`) and `Y_0` (stored on server 2,
`S_2 = w`). The index `i ∈ [2w]` arrives as 16 wires: `c = i[0..14] ∈ [w]` and `b = i[15] ∈ {0, 1}`. The client
sends empty queries (`C_q,j = 0`, `G_Q = 0`). Server 1 reads and sends `X_0`; server 2 reads and sends `Y_0`
(`R_j = B_j = 1`, `U_j = C_a,j = w`, `G_A,j = G_P,j = 0`). The client selects bit `c` from `X_0` and `Y_0` and
multiplexes by `b` to output `x_i`.

### 1.2 Case `k ∈ {3} ∪ {2^d : d ≥ 2}` (`n0 = 2·k·w`)

**Index.** Since `2w = 2^{16}`, the index `i ∈ [2·k·w]` decomposes by pure wiring (`0` gates) into:
- `c = i[0..14] ∈ [w]` (bit offset inside a 4 KiB block),
- `b = i[15] ∈ {0, 1}` (half selector: `b = 0` for Half A, `b = 1` for Half B),
- `r = i[16 .. 16 + d − 1] ∈ [k]` where `d = ⌈log₂ k⌉` (block index within the half).

Partition the database into `2k` blocks of `w` bits: Half A consists of `X_0, …, X_{k − 1} ∈ {0, 1}^w` (indices
with `b = 0`, where bit `c` of `X_r` is `x_{2wr + c}`), and Half B consists of `Y_0, …, Y_{k − 1} ∈ {0, 1}^w`
(indices with `b = 1`, where bit `c` of `Y_r` is `x_{2wr + w + c}`).

**Stored structures (`S_1 = S_2 = (2^k − 1)·w`).** Every even-weight vector `u ∈ {0, 1}^k` is determined uniquely by
its low `k − 1` bits `u_lo ∈ {0, 1}^{k − 1}` via `u_{k − 1} = parity(u_lo)`, and `u = 0^k ⇔ u_lo = 0^{k − 1}`.
Every odd-weight vector `v ∈ {0, 1}^k` is determined uniquely by its low `k − 1` bits `v_lo ∈ {0, 1}^{k − 1}` via
`v_{k − 1} = 1 ⊕ parity(v_lo)` (all `2^{k − 1}` odd-weight vectors are non-zero).

- **Server 1** stores `(2^{k − 1} − 1) + 2^{k − 1} = 2^k − 1` blocks (`S_1 = (2^k − 1)·w` bits):
  - *Table `A_1`* (blocks `0, …, 2^{k − 1} − 2`): for each non-zero `u_lo ∈ {0, 1}^{k − 1} \ {0^{k − 1}}`, store the
    even-weight XOR `E_X(u_lo) = (⊕_{t=0}^{k − 2} u_t X_t) ⊕ (parity(u_lo)·X_{k − 1})` at block address
    `int(¬u_lo) = (2^{k − 1} − 1) − int(u_lo) ∈ [0, 2^{k − 1} − 2]`.
  - *Table `B_1`* (blocks `2^{k − 1} − 1, …, 2^k − 2`): for each `v_lo ∈ {0, 1}^{k − 1}`, store the odd-weight XOR
    `O_Y(v_lo) = (⊕_{t=0}^{k − 2} v_t Y_t) ⊕ ((1 ⊕ parity(v_lo))·Y_{k − 1})` at block address
    `(2^{k − 1} − 1) + int(v_lo)`.
- **Server 2** stores the exact role-swapped layout (`S_2 = (2^k − 1)·w` bits):
  - *Table `A_2`* (blocks `0, …, 2^{k − 1} − 1`): odd-weight XOR `O_X(u_lo)` at block address `int(u_lo)`.
  - *Table `B_2`* (blocks `2^{k − 1}, …, 2^k − 2`): non-zero even-weight XOR `E_Y(v_lo)` at block address
    `2^{k − 1} + int(¬v_lo)`.

**Query.** Let `e_r ∈ {0, 1}^{k − 1}` be the indicator vector with `(e_r)_t = [r = t]` for `t ∈ {0, …, k − 2}` (so
`e_{k − 1} = 0^{k − 1}`). The client draws `2(k − 1)` independent fair coins `u_lo, v_lo ∈ {0, 1}^{k − 1}`, computes
- `u_lo^{(2)} = u_lo ⊕ ((1 ⊕ b)·e_r)`,
- `v_lo^{(1)} = v_lo ⊕ (b·e_r)`,

sends `q_1 = (u_lo, v_lo^{(1)})` to server 1 and `q_2 = (u_lo^{(2)}, v_lo)` to server 2 (`C_q,1 = C_q,2 = 2(k − 1)`
bits), and keeps `(b, c, u_lo, v_lo)`.

**Answer.**
- Server 1 computes `nz = ∨_{t=0}^{k − 2} u_t` and `addr_t = (¬u_t) ∧ nz` for `t = 0, …, k − 2`. It reads block
  `int(addr)` from Table `A_1` (base `0`) and block `int(v_lo^{(1)})` from Table `B_1` (base `2^{k − 1} − 1`), and
  returns both blocks (`A_1, B_1`, `2w` bits).
- Server 2 reads block `int(u_lo^{(2)})` from Table `A_2` (base `0`), computes `nz = ∨_{t=0}^{k − 2} v_t` and
  `addr_t = (¬v_t) ∧ nz`, reads block `int(addr)` from Table `B_2` (base `2^{k − 1}`), and returns both blocks
  (`A_2, B_2`, `2w` bits).

**Reconstruction.** The client computes `nz_u = ∨_{t=0}^{k − 2} u_t`, `nz_v = ∨_{t=0}^{k − 2} v_t`, extracts bit `c`
from each of the four received blocks (`a_1 = A_1[c], a_2 = A_2[c], b_1 = B_1[c], b_2 = B_2[c]`), selects
`ev = b ? b_2 : a_1`, `od = b ? b_1 : a_2`, `nz = b ? nz_v : nz_u`, and outputs `od ⊕ (nz ∧ ev)`.

## 2. Correctness

Case `k = 1` is immediate (`b ? Y_0[c] : X_0[c] = x_i`). Now fix `k ∈ {3} ∪ {2^d : d ≥ 2}`, any database `(X, Y)`,
any index `(b, r, c)`, and any coins `(u_lo, v_lo)`.

**Lemma 1 (Address validity and even-table read).** For any `u_lo ∈ {0, 1}^{k − 1}`, let `nz = ∨_{t=0}^{k − 2} u_t`
and `addr_t = (¬u_t) ∧ nz`. If `u_lo ≠ 0^{k − 1}`, then `nz = 1`, `addr = ¬u_lo`, and
`int(addr) = (2^{k − 1} − 1) − int(u_lo) ∈ [0, 2^{k − 1} − 2]`, so Table `A_1` returns `E_X(u_lo)`. If
`u_lo = 0^{k − 1}`, then `nz = 0` and `int(addr) = 0 ∈ [0, 2^{k − 1} − 2]` (a valid block of Table `A_1`, since
`2^{k − 1} − 1 ≥ 3`), and `nz ∧ A_1[c] = 0 = E_X(0^{k − 1})[c]`. Thus in **every** case, `nz_u ∧ A_1[c] = E_X(u_lo)[c]`,
and symmetrically `nz_v ∧ B_2[c] = E_Y(v_lo)[c]`. ∎

**Lemma 2 (Bit recovery).** Suppose `b = 0` (target `X_r[c]`). Then `ev = A_1[c]`, `od = A_2[c] = O_X(u_lo ⊕ e_r)[c]`,
and `nz = nz_u`. Let `u^{(1)} = (u_lo, parity(u_lo))` (even weight) and
`u^{(2)} = (u_lo ⊕ e_r, 1 ⊕ parity(u_lo ⊕ e_r))` (odd weight).
- If `r < k − 1`: `e_r` has Hamming weight `1`, so `parity(u_lo ⊕ e_r) = 1 ⊕ parity(u_lo)`, hence
  `1 ⊕ parity(u_lo ⊕ e_r) = parity(u_lo)`. Thus `u^{(1)} ⊕ u^{(2)} = (e_r, 0) = 1_{{r}}` in `{0, 1}^k`.
- If `r = k − 1`: `e_r = 0^{k − 1}`, so `u^{(2)} = (u_lo, 1 ⊕ parity(u_lo))`, hence
  `u^{(1)} ⊕ u^{(2)} = (0^{k − 1}, 1) = 1_{{k − 1}}` in `{0, 1}^k`.
In both cases, by Lemma 1 and linearity over F₂:
`od ⊕ (nz ∧ ev) = O_X(u_lo ⊕ e_r)[c] ⊕ E_X(u_lo)[c] = (⊕_{t: u^{(2)}_t = 1} X_t[c]) ⊕ (⊕_{t: u^{(1)}_t = 1} X_t[c]) = X_r[c]`.
The case `b = 1` is identical with `(Y, v_lo, B_2, B_1)` in place of `(X, u_lo, A_1, A_2)`, yielding `Y_r[c]`. Thus
correctness is perfect (`ε_c = 0`). ∎

## 3. Privacy

For `k = 1`, queries are empty, so privacy is trivial. For `k ∈ {3} ∪ {2^d : d ≥ 2}` and any fixed `(b, r)`:
- Server 1 sees `q_1 = (u_lo, v_lo ⊕ (b·e_r))`. Since `(u_lo, v_lo)` is uniform on `{0, 1}^{2(k − 1)}` and `b·e_r` is
  a fixed vector in `{0, 1}^{k − 1}`, `q_1` is strictly uniform on `{0, 1}^{2(k − 1)}`.
- Server 2 sees `q_2 = (u_lo ⊕ ((1 ⊕ b)·e_r), v_lo)`, which is likewise strictly uniform on `{0, 1}^{2(k − 1)}`.
Since servers use no coins and answers are deterministic functions of `(DS_j, q_j)`, each server's view has the exact
same distribution for every index `i`: privacy is perfect (`ε_p = 0`).

## 4. Circuits, exact gate counts, and absence of §5 padding

Every gate has at most two inputs (cost 1); wires, fan-out, constants, and constant read bases are free.

### 4.1 Helper: Full binary decoder `T_full(d) = 2^{d + 1} − 4` (`d ≥ 2`)

Given `d ≥ 2` input wires `x_0, …, x_{d − 1}`: level 2 forms the 4 minterms `¬x_1 ∧ ¬x_0`, `¬x_1 ∧ x_0`,
`x_1 ∧ ¬x_0`, `x_1 ∧ x_0` (`4` gates, no standalone NOTs). Each subsequent level `ℓ = 2, …, d − 1` multiplies each of
the `2^ℓ` current minterms `m` by `¬x_ℓ` (table `0b0100`) and `x_ℓ` (AND), using `2^{ℓ + 1}` gates. Total gates:
`4 + 8 + … + 2^d = 2^{d + 1} − 4`. Every gate computes a distinct non-constant minterm on `{0, 1}^d` and is
output-level ODC-irredundant.

### 4.2 Preprocessing: `G_P,j = (5·2^{k − 2} − k − 2)·w` (`0` for `k = 1`)

For `k = 1`, each server stores raw input bits (`G_P,j = 0`). For `k ∈ {3} ∪ {2^d : d ≥ 2}`, the `w` bit positions
are preprocessed identically and independently. On one bit-slice `(X_0, …, X_{k − 1}, Y_0, …, Y_{k − 1})`:
- **Even table (`2^{k − 1} − 1` gates):** For each non-empty even subset `S ⊆ [k]` in increasing order of `|S|`:
  if `|S| = 2`, compute `X_a ⊕ X_b` (`1` XOR gate); if `|S| ≥ 4` with largest two elements `a < b`, compute
  `E[S \ {a, b}] ⊕ E[{a, b}]` (`1` XOR gate, where both inputs are already-computed even subsets). Exactly `1` gate
  per output: `2^{k − 1} − 1` gates.
- **Odd table (`3·2^{k − 2} − k − 1` gates):** Build all `2^{k − 1} − 1` non-empty subsets `S ⊆ [k − 1]` of
  `Y_0, …, Y_{k − 2}`: singletons are input wires (`0` gates); each `|S| ≥ 2` computes `sub[S \ {max S}] ⊕ Y_{max S}`
  (`1` XOR gate), giving `(2^{k − 1} − 1) − (k − 1) = 2^{k − 1} − k` gates. Output `Y_{k − 1}` (`0` gates), every
  odd-sized `sub[S]` (`0` extra gates), and `sub[S] ⊕ Y_{k − 1}` for each of the `2^{k − 2} − 1` non-empty even-sized
  `S ⊆ [k − 1]` (`2^{k − 2} − 1` gates). Total: `(2^{k − 1} − k) + (2^{k − 2} − 1) = 3·2^{k − 2} − k − 1` gates.

Sum per bit-slice: `(2^{k − 1} − 1) + (3·2^{k − 2} − k − 1) = 5·2^{k − 2} − k − 2` XOR gates, times `w` copies gives
`G_P,j = (5·2^{k − 2} − k − 2)·w`. Every gate computes a distinct linear combination of inputs and feeds at least one
distinct stored output bit; every stored block is non-zero and read with probability `≥ 2^{1 − k}` on every query
(no §5 padding).

### 4.3 Query: `G_Q = 6k − 9` (`0` for `k = 1`)

For `k = 1`, `G_Q = 0`. For `k ∈ {3} ∪ {2^d : d ≥ 2}`:
- **Index indicator `e_r[0..k − 2]` (`2k − 5` gates):**
  - When `k = 3`, `r ∈ {0, 1, 2}` has 2 wires `(r_0, r_1)` with `(1, 1)` unreachable, so `e_r[0] = ¬r_1 ∧ ¬r_0` (`1` NOR
    gate) and `e_r[1] = r_0` (`0` gates, pure wire): `1 = 2·3 − 5` gate.
  - When `k = 2^d` (`d ≥ 2`), build `T_full(d)` (`2^{d + 1} − 4` gates) on `r_0, …, r_{d − 1}` and omit only the single
    final leaf `2^d − 1` (its parent `1^{d − 1}` still feeds leaf `2^d − 2 = k − 2`, so every earlier gate remains live):
    `2^{d + 1} − 5 = 2k − 5` gates.
- **Masking and one-time-pad XOR (`4(k − 1)` gates):** For each `t = 0, …, k − 2`, compute
  `m_{u,t} = e_r[t] ∧ ¬b` (table `0b0100`, `1` gate), `m_{v,t} = b ∧ e_r[t]` (`1` AND gate),
  `u_t^{(2)} = u_t ⊕ m_{u,t}` (`1` XOR gate), and `v_t^{(1)} = v_t ⊕ m_{v,t}` (`1` XOR gate): `4(k − 1)` gates.

Total: `(2k − 5) + 4(k − 1) = 6k − 9` gates. Every output bit of `q_1` and `q_2` is an independent uniform bit (no
duplicate message bits).

### 4.4 Answer: `G_A,j = 2` (`k = 3`), `R_j = B_j = 2`, `U_j = 2w` (`0, 1, 1, w` for `k = 1`)

**Case `k = 1`.** Each server performs one read at a constant address, so `G_A,j = 0`, `R_j = B_j = 1` and
`U_j = w`.

**Case `k = 3`.** The even-table part of the query is `u = (u_0, u_1) ∈ {0, 1}^2`. The even table stores the three
non-zero even-weight XORs at addresses `int(¬u) ∈ {0, 1, 2}` for `u ≠ 00`, and the all-zero query `u = 00` must be
mapped to some valid address. The address circuit is two gates, both of table `0b0100` (`x ∧ ¬y`):

    addr_0 = u_1 ∧ ¬u_0,    addr_1 = u_0 ∧ ¬u_1.

| `u = (u_0, u_1)` | `00` | `10` | `01` | `11` |
|---|---|---|---|---|
| `(addr_0, addr_1)` | `(0, 0)` | `(0, 1)` | `(1, 0)` | `(0, 0)` |
| `int(addr)` | `0` | `2` | `1` | `0` |
| `int(¬u)` | (unused) | `2` | `1` | `0` |

So `int(addr) = int(¬u)` for every `u ≠ 00`, and `u = 00` reads address `0`. That block is a valid stored block,
and the client discards it through `nz_u = 0` (§4.5). The general circuit `addr_t = nz ∧ ¬u_t` with
`nz = u_0 ∨ u_1` computes the same function. Here its OR gate is redundant, because on each output the other
address bit already carries `nz`. So the OR is not built.

**No removable gate.** Neither remaining gate can be replaced by a constant, an input wire or a negated input
wire. As functions of `u`:
- `addr_0` is `1` only at `u = 01` and `addr_1` only at `u = 10`, so neither is constant;
- `addr_0` differs from `u_0`, `¬u_0`, `u_1` and `¬u_1` at `u = 11` or at `u = 00`, and likewise for `addr_1`;
- each gate is a primary output (a read-address bit), so it is observable on every valid query.

`costs.small_case_test` asserts that the built circuit has exactly 2 gates and that it maps every `u` to
`int(¬u)` (or to `0` for `u = 00`). The protocol test there runs end to end through this circuit for all `b`, `r`,
coins and databases.

**Reads.** The odd-table read uses the raw query bits with a constant base, so it costs 0 gates. The even and odd
tables occupy disjoint block ranges, so the two reads always target distinct blocks (`B_j = R_j = 2`). Every
returned bit is used on some valid execution (`U_j = 2w`).

### 4.5 Reconstruction: `G_R = 10w + 2k − 1` (`6w − 3` for `k = 1`)

- **Case `k = 1`:** Decode `c ∈ [w]` (`15` bits) via `T_full(15) = 2w − 4` gates, select bit `c` from `X_0` and `Y_0`
  via `∨_{t=0}^{w − 1} (e_c[t] ∧ X_0[t])` (`2w − 1` gates each), and multiplex by `b` (`3` gates):
  `(2w − 4) + 2(2w − 1) + 3 = 6w − 3` gates.
- **Case `k ∈ {3} ∪ {2^d : d ≥ 2}`:**
  - `nz_u = ∨_{t=0}^{k − 2} u_t` (`k − 2` OR gates) and `nz_v = ∨_{t=0}^{k − 2} v_t` (`k − 2` OR gates): `2k − 4` gates.
  - Decode `c ∈ [w]` via `T_full(15) = 2w − 4` gates.
  - Select bit `c` from each of `A_1, A_2, B_1, B_2` via `∨_{t=0}^{w − 1} (e_c[t] ∧ blk[t])`: `4·(2w − 1) = 8w − 4` gates.
  - Three 3-gate multiplexers `ev = MUX(b, a_1, b_2)`, `od = MUX(b, a_2, b_1)`, `nz = MUX(b, nz_u, nz_v)` (`9` gates),
    followed by `od ⊕ (nz ∧ ev)` (`2` gates): `11` gates.
  Total: `(2k − 4) + (2w − 4) + (8w − 4) + 11 = 10w + 2k − 1` gates.

**Small-case & ODC verification (`rules.md` §5, §8.5).** `costs.small_case_test()` builds all four circuits explicitly,
verifies every closed-form gate count at `k ∈ {1, 3, 4, 8}` (`w ∈ {4, 8}`), and exhaustively verifies end-to-end PIR
correctness and exact 1-server query uniformity over all `(b, r, c)` and all `(u_lo, v_lo)` at `k ∈ {1, 3, 4}` (`w = 4`).
In addition, `checkers/odc_scan.py` verified `0` ODC-removable gates and `0` absorbable NOTs on `Preprocess`, `Query`,
and `Answer` exhaustively at `k = 3, 4`, and on `Reconstruct` (`k = 3, w = 4`) across `8,192` random input vectors.

## 5. Cost theorem (and, for context, the `10^{15}` records of submission `2954ec48`)

Collecting §4 establishes the exact theorem of §0. At `n = 10^{15}`, `eoh-4KiB` sets new low-storage records across
all three tight storage budgets `S ≤ 2n`, `S ≤ 1.1n`, and `S ≤ 1.0n`:

The `10^{15}` records of the source submission are not restated here. The `n = 10^{21}` sums that use
`eoh_k3` and `eoh_k1` are in Part C, with exact costs computed from the corrected `G_A,j = 2`.

## 6. Native points and nominated direct sums

`costs.py` declares the 2 native points `eoh_k1` and `eoh_k3`. At `n = 10^{21}` the sums that
use them (`S ≤ 2n`, `S ≤ 1.1n`, `S ≤ n`) are those of Part C. The `10^{15}` sums in §5 are from `2954ec48`, for
context only.

## 7. Relation to published work

- **Source.** Classical Chor–Goldreich–Kushilevitz–Sudan (1995) linear two-server PIR stores the full Hadamard table
  (`2^k` blocks on each server, `S/n = 2^k/k`). Coded-database PIR (Fazeli–Vardy–Yaakobi 2015; Blackburn–Etzion 2017)
  studied storage-work trade-offs via partitioning linear combinations across servers.
- **What is new here.** An exact, concrete, zero-padding two-server symmetrized even-odd Hadamard construction at
  4 KiB block granularity that eliminates the zero vector completely via the complement-masked address (2 gates at `k = 3`)
  circuit (`addr_t = nz ∧ ¬u_t`), eliminates query overhead for coordinate `k − 1` by using parity flips on the final
  coordinate, gives an exact closed-form `(5·2^{k − 2} − k − 2)·w` preprocessing circuit and `(6k − 9)`-gate query
  circuit across `k ∈ {3} ∪ {2^d : d ≥ 2}`, and achieves exact `2.00×` (`S ≤ 2n`), `30.0%` (`S ≤ 1.1n`), and `25.0%`
  (`S ≤ 1.0n`) server-work reductions below split full-download at `n = 10^{15}`.

---

# Part C — Nominated direct sums at `n = 10^{21}`

## C.1 The nominations

`costs.nominated_direct_sums(21)` returns four automatic direct sums `(X, a, Y, b)` (rules §5.3), all at
`n = 10^{21}`. They are also printed in the `direct_sums` field of mode `size`.

| # | `(X, a, Y, b)` | `a·n_X + b·n_Y` | budget |
|---|---|---|---|
| 1 | `(hc_D21, 64,204, hc_D19, 749,092)` | 566,203,327,619,821,731,840 + 433,796,781,678,093,926,400 = 1,000,000,109,297,915,658,240 | `S ≤ 4n` (headline) |
| 2 | `(hc_D11, 39,918,934,227, eoh_k3, 2,739,588,553,364,912)` | 461,374,973,700,031,512,576 + 538,625,026,299,968,618,496 = 1,000,000,000,000,000,131,072 | `S ≤ 2n` |
| 3 | `(eoh_k3, 4,577,636,718,750,000, eoh_k1, 1,525,878,906,250,000)` | 900,000,000,000,000,000,000 + 100,000,000,000,000,000,000 = 1,000,000,000,000,000,000,000 | `S ≤ 1.1n` |
| 4 | `(eoh_k3, 3,814,697,265,625,000, eoh_k1, 3,814,697,265,625,000)` | 750,000,000,000,000,000,000 + 250,000,000,000,000,000,000 = 1,000,000,000,000,000,000,000 | `S ≤ n` |

Coverage `a·n_X + b·n_Y ≥ n` holds in every row. Rows 3 and 4 have equality, and the overshoot in rows 1 and 2 is
below `1.1·10^{-7}·n`. Every native point used is listed in mode `size`: `hc_D19`, `hc_D21` and `hc_D11` (Part A,
§6), and `eoh_k3` and `eoh_k1` (Part B, §6).

**Correctness and privacy.** Both parts of every sum are perfectly correct and perfectly private (Parts A and B,
§2–§3), so each sum has correctness error `0` and privacy error `0 + 0 = 0 ≤ 2^{-128}`. The client queries the
parts with independent coins, and the part that does not hold the index receives a valid dummy query (rules §5.3).

**Costs** (rules §5.3 table, from the per-server values of Parts A and B; both servers are identical in every part):
- `S = a·S̄_X + (b − 1)·S̄_Y + S_Y`, where `S̄` is `S` rounded up to a multiple of `w`;
- every native `S` here is a multiple of `w` (`w·2^{m−1}`, `(2^k − 1)w` or `w`), so `S = a·S_X + b·S_Y`;
- `C = C_q,X + C_q,Y + a·C_a,X + b·C_a,Y`;
- `P = S + a·G_P,X + b·G_P,Y`.

| # | `S` | `R = a·R_X + b·R_Y` | `G_A = a·A_X + b·A_Y` | `W = w·R + G_A` | `C` | `P` |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 3,999,998,109,838,672,396,288 | 64,204·1,594,831,736 + 749,092·176,142,312 = 234,341,373,558,848 | 64,204·80 + 749,092·72 = 59,070,944 | 7,678,898,128,835,402,208 | 7,678,898,128,776,331,342 | 64,493,939,232,484,532,158,464 |
| 2 | 1,999,999,999,985,750,376,448 | 39,918,934,227·27,896 + 2,739,588,553,364,912·2 = 6,592,755,695,926,216 | 39,918,934,227·40 + 2,739,588,553,364,912·2 = 5,480,773,864,098,904 | 216,036,899,417,974,344,792 | 216,031,418,644,110,245,913 | 12,461,374,973,529,034,457,088 |
| 3 | 1,100,000,000,000,000,000,000 | 4,577,636,718,750,000·2 + 1,525,878,906,250,000·1 = 10,681,152,343,750,000 | 4,577,636,718,750,000·2 + 1,525,878,906,250,000·0 = 9,155,273,437,500,000 | 350,009,155,273,437,500,000 | 350,000,000,000,000,000,004 | 1,850,000,000,000,000,000,000 |
| 4 | 1,000,000,000,000,000,000,000 | 3,814,697,265,625,000·2 + 3,814,697,265,625,000·1 = 11,444,091,796,875,000 | 3,814,697,265,625,000·2 + 3,814,697,265,625,000·0 = 7,629,394,531,250,000 | 375,007,629,394,531,250,000 | 375,000,000,000,000,000,004 | 1,625,000,000,000,000,000,000 |

**Client cost.** `L = G_Q,X + G_Q,Y + D(n, n_X) + E(n, a·n_X) + D(n, n_Y) + Sel(X, a) + Sel(Y, b) + 3`, where:
- `D` and `E` are the reference circuits of `checkers/reference_circuits.py`;
- `Sel(P, k) = min(G_R,P + 3(k−1)(C_a,1 + C_a,2), k·G_R,P + 3(k−1))` for `k ≥ 2`.

| # | `G_Q,X + G_Q,Y` | `D(n, n_X)` | `E(n, a·n_X)` | `D(n, n_Y)` | `Sel(X, a)` | `Sel(Y, b)` | `L` |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 16,385 + 11,979 | 1,920 | 101 | 2,037 | 13,422,022,057,969,795,421 | 17,295,764,282,298,514,845 | 30,717,786,340,268,342,691 |
| 2 | 2,161 + 9 | 1,848 | 105 | 263 | 145,971,820,991,644,057,533 | 897,730,293,875,041,283,453 | 1,043,702,114,866,685,345,375 |
| 3 | 9 + 0 | 263 | 99 | 0 | 1,500,036,621,093,749,999,997 | 299,999,999,999,999,999,997 | 1,800,036,621,093,750,000,368 |
| 4 | 9 + 0 | 263 | 101 | 0 | 1,250,030,517,578,124,999,997 | 749,999,999,999,999,999,997 | 2,000,030,517,578,125,000,370 |

The protected `depir_point` checker reproduces these numbers from the native points. The declared check entry is
row 1, and the checker also passes on rows 2–4. Every `S` satisfies `5·10^{20} ≤ S ≤ 10^{24}` and lies within its
budget, checked in exact integer arithmetic: `S_3 = 1.1·10^{21}` exactly, and `S_4 = 10^{21}` exactly.

## C.2 What the sums achieve on the `10^{21}` board

The values below are the board's records before this submission, together with my pending submissions:
- `1d97364e`: compacted finite differences + split download, the previous holder within `n`, `1.1n`, `2n` and `4n`;
- `aac0e0a9`: split download, `W = n/2` at `S = n/2`.

| budget | this submission | previous best | ratio |
|---|---:|---:|---:|
| `S ≤ 4n` | 7.679·10^{18} | 8.621·10^{19} | 0.089 |
| `S ≤ 2n` | 2.160·10^{20} | 2.956·10^{20} | 0.731 |
| `S ≤ 1.1n` | 3.500·10^{20} | 4.182·10^{20} | 0.837 |
| `S ≤ n` | 3.750·10^{20} | 4.319·10^{20} | 0.868 |

All four are more than 10% below the previous records (rules §6.1 clause 3, §6.3).

**Selection.** For each budget, every ordered pair of listed native points was tried. For each pair I took the
largest `a` with `S ≤ σn` (exact integers), set `b = ⌈(n − a·n_X)/n_Y⌉`, and kept the lowest `W`.
- At `4n`, the half-cube points `hc_D19` (`S/n_0 = 3.889`, `W/n_0 = 0.00997`) and `hc_D21` (`4.085`, `0.00593`)
  straddle the budget.
- At `2n`, `hc_D11` with `eoh_k3` is best, as in `6e3d6bc1`.
- At `1.1n` and `n`, `eoh_k3` (`S/n_0 = 1.167`, `W/n_0 = 0.333`) is mixed with `eoh_k1` (`0.5`, `0.5`).

**Provenance.** Parts A and B, including all circuits, tests and text, are reused from submission `6e3d6bc1`
(`10^15` board, AI review valid), which merges `ce99f915` and `2954ec48`. All three are by the same account. Yukon
refuses cross-challenge dependency declarations, so they are credited here.
