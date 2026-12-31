# Even-Degree Half-Storage Euler Finite-Difference Two-Server PIR (4 KiB Records) at `n = 10^{21}`: `W = 0.0059n` within `S ≤ 4n`

> Port to the `10^{21}` board of submission `10e5ecf5` (`n = 10^{17}` board, AI-judged valid, by the same account). The
> scheme, circuits, proofs and tests below are unchanged. What is new is the listed point `m41D20`, the
> nominated direct sum `(m41D20, 64,204, m37D18, 749,092)` at `n = 10^{21}` (§0), and this header.

> Written against `rules.md` revision 6.4. Every circuit, correctness proof, privacy proof, no-padding proof, and
> exact integer cost below is completely self-contained over the entire declared parameter range.

Notation. `w = 32768 = 2^15` (one 4 KiB block). `C(a, b)` is a binomial coefficient (`0` if `b < 0` or `b > a`).
`V(m, r) = Σ_{s=0..r} C(m, s)` (`0` if `r < 0`). `[m] = {0, …, m − 1}`. For `U ⊆ [m]`, `1_U ∈ {0, 1}^m` is its
indicator vector, `e_p = 1_{p}`, and `|y|` is Hamming weight. All bit arithmetic is over `F_2` (`⊕` is XOR).

---

## 0. Theorem Statement

**Theorem (Even-degree half-storage Euler finite-difference two-server PIR, 4 KiB records).**
Let `m` and `D` be integers with `D` even, `4 ≤ D ≤ m/2`, and put `r = D / 2 ≥ 2`, `w = 32768`,
`n_0 = w · C(m, D)`, and `R = V(m − 1, r)`. The symmetric two-server PIR protocol of Sections 1–4 below has
**perfect correctness** (`ε_c = 0`, declared `"p"`) and **perfect privacy** (`ε_p = 0`, declared `"p"`) for
database size `n_0`, with exact symmetric per-server quantities (`j ∈ {1, 2}`):

| Quantity | Server 1 (`j = 1`) | Server 2 (`j = 2`) |
|---|---|---|
| `S_j` (bits stored) | `w · 2^(m−1)` | `w · 2^(m−1)` |
| `R_j` (read nodes) | `R = V(m − 1, r)` | `R = V(m − 1, r)` |
| `B_j` (distinct blocks read) | `R` | `R` |
| `U_j` (stored bits used) | `w · R` | `w · R` |
| `G_A,j` (answer gates) | `m − 1` | `m − 1` |
| `G_P,j` (preprocessing gates) | `w · Z_even(m, D)` | `w · Z_even(m, D)` |
| `C_q,j`, `C_a,j` (message bits) | `m − 1`, `w · R` | `m − 1`, `w · R` |

and exact client gate counts:
- `G_Q = Q(m, D)` (procedure-defined exact size of `build_query(m, D)`, §4.3),
- `G_R = G_pred(m, D) + w · (3R + 1[r odd] · C(m, r) − 1) + 3 · (w − 1)` (exact closed form, §4.4),

where:
- `Z(m, D) = Σ_{p=0..m−1} Σ_{t=1..min(D, m−p)} C(m − p − 1, t − 1) · (2^p − V(p, D − t))`,
- `Z_even(m, D) = Z(m, D) − Σ_{p=m−D..m−1} Σ_{a=D−(m−p)+1..p, a≡m−p+1 (mod 2)} C(p, a)`,
- `G_pred(m, D)` is the exact closed form (§4.4):

      G_pred(m, D) = (6m − 3D − 4)
                   + Σ_{s=2..r−1+1[r odd]} C(m, s) + 1[r ≥ 3] · m
                   + (2r − 1 + 1[r odd]) · C(m, r)
                   + Σ_{s ∈ {r−2, r−4, …}, s ≥ 1} (2 if s = 1 else 2s + 1) · C(m, s).

**Headline at `n = 10^{21}`: nominated direct sum (`rules.md` §5.3) `(X, a, Y, b) = (m41D20, 64,204, m37D18, 749,092)`
within `S ≤ 4n`.** (`costs.nominated_direct_sums(21)`; also printed as `direct_sums` by `{"mode": "size", "k": 21}`.)
- `m41D20` (`m = 41, D = 20, r = 10`): `n_0 = w·C(41, 20) = 8,818,817,014,824,960`, `S_j = w·2^40 = 36,028,797,018,963,968`, `R_j = B_j = V(40, 10) = 1,221,246,132`, `U_j = C_a,j = 40,017,793,253,376`, `G_A,j = 40`, `C_q,j = 40`, `G_P,j = 696,001,236,742,897,664`, `G_Q = Q(41, 20) = 16,384`, `G_R = 120,076,838,135,661`.
- `m37D18` (`m = 37, D = 18, r = 9`): `n_0 = w·C(37, 18) = 579,096,802,099,200`, `S_j = w·2^36 = 2,251,799,813,685,248`, `R_j = B_j = V(36, 9) = 135,142,796`, `U_j = C_a,j = 4,428,359,139,328`, `G_A,j = 36`, `C_q,j = 36`, `G_P,j = 38,976,095,544,082,432`, `G_Q = Q(37, 18) = 11,978`, `G_R = 17,364,109,992,723`.
- Coverage: `a·n_X + b·n_Y = 566,203,327,619,821,731,840 + 433,796,781,678,093,926,400 = 1,000,000,109,297,915,658,240 ≥ 10^21`.
- Both components are perfectly correct and perfectly private, so the sum is too (`ε_c = 0`, `ε_p = 0 + 0`); the
  component not holding the index receives an independent valid dummy query.
- `S = a·S̄_X + (b − 1)·S̄_Y + S_Y = 64,204·36,028,797,018,963,968 + 749,092·2,251,799,813,685,248 = 3,999,998,109,838,672,396,288` (`= 3.999998 n ≤ 4n`; both `S` are multiples of `w`).
- `R = a·R_X + b·R_Y = 179,643,274,000,160`, `G_A = a·40 + b·36 = 29,535,472`.
- **Exact scored costs:**
  - `W = w·R + G_A = 5,886,550,802,466,778,352` (`0.005887 n`)
  - `S = 3,999,998,109,838,672,396,288`
  - `C = C_q,X + C_q,Y + a·C_a,X + b·C_a,Y = 5,886,550,802,437,242,956`
  - `L = G_Q,X + G_Q,Y + D(n, n_X) + E(n, a·n_X) + D(n, n_Y) + Sel(X, a) + Sel(Y, b) + 3`
    `= 16,384 + 11,978 + 1,920 + 101 + 2,037 + 7,709,413,315,662,171,453 + 13,007,315,882,671,104,789 + 3 = 20,716,729,198,333,308,665`,
    with `Sel(P, k) = min(G_R + 3(k − 1)(C_a,1 + C_a,2), k·G_R + 3(k − 1))` and `D`, `E` the reference circuits of
    `checkers/reference_circuits.py`
  - `P = S + a·G_P,X + b·G_P,Y = 77,882,742,876,987,471,167,488`
- `checkers/depir_point.py` reproduces these five integers from the two native points.
- Selection: an exhaustive search over the Pareto set of points `(m, D)` with `16 ≤ m ≤ 71`, even `4 ≤ D ≤ m/2`,
  over all ordered pairs and every feasible `a` (exact integers) gives this sum as the `W`-minimum within `S ≤ 4n`.
  On the `10^21` board this is `23.3%` below the previous `S ≤ 4n` record `W = 7,678,898,128,835,402,208`
  (half-cube FD sum `(hc_D21, 64,204, hc_D19, 749,092)`, submission `c7c171c1`) and `93%` below the compacted-FD
  sum of `1d97364e`. `m41D20` has the same `n_0` and `S` as `hc_D21`, since `C(41, 20) = C(41, 21)`, but reads `V(40, 10)`
  instead of `V(41, 10)` blocks.

*(For context, the `n = 10^17` headline of the source submission `10e5ecf5` was copies(`m45D18`, `k = 2`) with
`W = 61,130,588,094,552`; it is not nominated here.)*

---

## 1. Storage Layout and Protocol Overview

### 1.1 Index and Polynomials
The index `i ∈ [n_0]` arrives as `⌈log₂ n_0⌉` unsigned binary wires (LSB first): its low 15 wires are the copy index
`c = i mod w ∈ [w]`, and its remaining wires are the colex rank `s = ⌊i / w⌋ ∈ [C(m, D)]` (pure wiring since
`w = 2^15`), naming the unique `D`-subset `S = {c_1 < … < c_D} ⊆ [m]` with `s = Σ_{t=1..D} C(c_t, t)`.
For each copy `c ∈ [w]`, define the homogeneous even-degree-`D` multilinear polynomial over `F_2`:

    f_c(y) = ⊕_{|T| = D} a^c_T · Π_{p ∈ T} y_p,     a^c_T = x_{w · rank(T) + c},     y ∈ {0, 1}^m,

and let `f(y) = (f_0(y), …, f_{w−1}(y)) ∈ {0, 1}^w` be the 4 KiB block at `y ∈ {0, 1}^m`.

### 1.2 Storage Layout (`DS_1 = DS_2`, Half Storage on Both Servers)
Both servers store the **identical even-weight half-table** of size `S_1 = S_2 = w · 2^(m−1)` bits (`2^(m−1)` blocks):
for every **even-weight** `y ∈ {0, 1}^m`, `f(y)` sits at block index
`addr_even(y) = Σ_{j=1..m−1} y_j · 2^(j−1) ∈ [0, 2^(m−1))` (bit `y_0 = y_1 ⊕ … ⊕ y_{m−1}` is uniquely fixed by
even parity). Every block is aligned to 4 KiB (`w = 32768`).

### 1.3 Protocol
1. **`Query(s; z_tail)`:** Draw `m − 1` fair coins `z_tail = (z_1, …, z_{m−1})`. Unrank `v = 1_S ∈ {0, 1}^m` from `s`
   (§4.3). Send `q_1 = z_tail` to Server 1 (wiring) and `q_2 = z_tail ⊕ v_tail` to Server 2 (`m − 1` XOR/XNOR gates).
   Keep `(v, z_tail, c)` in client state (`q_2` is not even needed in `Reconstruct`!). Implicitly define the full
   `m`-bit masked vectors `q^(1) = (z_0, z_1, …, z_{m−1})` where `z_0 = (r mod 2) ⊕ z_1 ⊕ … ⊕ z_{m−1}` (so
   `|q^(1)| ≡ r (mod 2)`), and `q^(2) = q^(1) ⊕ v`. Because `|v| = D = 2r` is **even**, **`|q^(2)| ≡ r (mod 2)` as well!**
2. **`Answer_j(DS_j, q_j)` (`j ∈ {1, 2}`, identical circuits):** For every subset `F ⊆ [m]` with
   `|F| ∈ {r, r − 2, …}` (count: `Σ_{s≡r (2), s≤r} C(m, s) = Σ_{s=0..r} C(m − 1, s) = V(m − 1, r) = R`), the vector
   `y = q^(j) ⊕ 1_F` has **even weight** (`|y| ≡ r + r ≡ 0 (mod 2)`). Read block `addr_even(y)` from `DS_j` at base `0`
   using wires `q^(j)_k` (`k ∉ F`) and `¬q^(j)_k` (`k ∈ F`) for `1 ≤ k ≤ m − 1`, and forward the `R` blocks in public order.
3. **`Reconstruct(state, a_1, a_2)`:** Compute the 1-bit masks `α_1(F)` (and `α_2(F) = α_1(F) ⊕ π_F` for `|F| = r`
   when `r` is odd; for all other `F`, `α_2(F) = α_1(F)` identically!), factor the shared-mask blocks as
   `α(F) ∧ (b_1(F) ⊕ b_2(F))`, bitwise-XOR all masked blocks, and select bit `c` via a `w`-to-1 multiplexer tree.

---

## 2. Correctness (Perfect, `ε_c = 0`)

**Lemma 1 (Symmetric even-degree finite-difference partition).** For any `S ⊆ [m]` with `|S| = D = 2r` (`r ≥ 2`) and
`q^(2) = q^(1) ⊕ 1_S`, define the collection `M(S) = { E ⊆ S : |E| ≤ r − 1 } ∪ { E ⊆ S : |E| = r and min(S) ∈ E }`.
Then `a^c_S = Σ_1 ⊕ Σ_2`, where `Σ_j = ⊕_{E ∈ M(S)} f_c(q^(j) ⊕ 1_E)`.

*Proof.* By linearity, `⊕_{U ⊆ S} f_c(q^(1) ⊕ 1_U) = a^c_S` (the standard degree-`D` finite-difference identity:
monomials `T ≠ S` cancel by pairing `U` with `U △ {p}` for `p ∈ S \ T`, while `T = S` factors as
`Π_{p ∈ S} ((q^(1)_p ⊕ 0) ⊕ (q^(1)_p ⊕ 1)) = 1`). Now partition `2^S`:
- `U ⊆ S` with `|U| ≤ r − 1` appear as `E = U ∈ M(S)` in `Σ_1`;
- `U ⊆ S` with `|U| ≥ r + 1` appear as `E = S \ U ∈ M(S)` (`|E| ≤ r − 1`) in `Σ_2` (`q^(2) ⊕ 1_E = q^(1) ⊕ 1_U`);
- `U ⊆ S` with `|U| = r`: if `min(S) ∈ U`, then `E = U ∈ M(S)` appears in `Σ_1`; if `min(S) ∉ U`, then
  `E = S \ U` has `|E| = r` and `min(S) ∈ E`, so `E ∈ M(S)` appears in `Σ_2` (`q^(2) ⊕ 1_E = q^(1) ⊕ 1_U`).
Every `U ⊆ S` appears in `Σ_1 ⊕ Σ_2` exactly once. ∎

**Lemma 2 (Euler's homogeneous identity for even degree over `F_2`).** For every `y ∈ {0, 1}^m` and homogeneous
even-degree-`D` multilinear polynomial `f_c`:

    ⊕_{p ∈ supp(y)} f_c(y ⊕ e_p) = (|y| − D mod 2) · f_c(y) = { f_c(y) if |y| is odd; 0 if |y| is even.

*Proof.* Fix a monomial `T` (`|T| = D`). If `T ⊈ supp(y)`, `a^c_T` appears `0` times on both sides. If `T ⊆ supp(y)`,
`T ⊆ supp(y ⊕ e_p)` iff `p ∈ supp(y) \ T`, which occurs `|y| − D` times. Since `D` is even, `(|y| − D) mod 2 = 1`
iff `|y|` is odd. ∎

**Lemma 3 (Exact recovery of `Σ_1` and `Σ_2`, and shared-mask identity `α_1 = α_2`).**
For each server `j ∈ {1, 2}`, every `E ∈ M(S)` with `|E| ∈ {r − 1, r − 3, …}` has **odd** weight
`|q^(j) ⊕ 1_E| ≡ r + (r − 1) ≡ 1 (mod 2)`. Applying Lemma 2 to every such odd-weight `E` replaces `f(q^(j) ⊕ 1_E)`
by `⊕_{p ∈ [m]} (q^(j)_p ⊕ [p ∈ E]) · f(q^(j) ⊕ 1_{E △ {p}})`, where every neighbor `F = E △ {p}` has
`|F| ∈ {r, r − 2, …}` (even weight `|q^(j) ⊕ 1_F|`, all among the `R` blocks read by server `j`!). Collecting the
coefficient `α_j(F)` of each read set `F`:
1. **`|F| = r`:** `α_j(F) = [F ⊆ S ∧ min(S) ∈ F] ⊕ ⊕_{p ∈ F} [F \ {p} ⊆ S] · q^(j)_p`.
   Let `a = min(F)` and `u_k = v_0 ∨ … ∨ v_{k−1}` (`u_0 = 0`). Then `[F ⊆ S ∧ min(S) ∈ F] = π_{F \ {a}} ∧ (v_a ∧ ¬u_a)`,
   where `v_a ∧ ¬u_a = 0` identically for `a > m − D` (since `|S| = D ⇒ min(S) ≤ m − D`), and at `a = m − D`,
   `u_{m−D} = 0 ⇒ S = {m − D, …, m − 1} ⇒ v_{m−D} = 1`, so `v_{m−D} ∧ ¬u_{m−D} = ¬u_{m−D}`.
   Setting `h_0 = v_0 ⊕ q^(1)_0`, `h_a = (v_a ∧ ¬u_a) ⊕ q^(1)_a` (`1 ≤ a ≤ m − D − 1`),
   `h_{m−D} = ¬(u_{m−D} ⊕ q^(1)_{m−D})`, and `h_a = q^(1)_a` (`a > m − D`) gives
   `α_1(F) = (π_{F \ {a}} ∧ h_a) ⊕ ⊕_{p ∈ F \ {a}} (π_{F \ {p}} ∧ q^(1)_p)`.
   Comparing `α_2(F)` and `α_1(F)`: if `|F \ S| ≥ 2`, both are `0`; if `F \ S = {u}`, `q^(2)_u = q^(1)_u`, so
   `α_2(F) = α_1(F)`; if `F ⊆ S`, `⊕_{p ∈ F} q^(2)_p = (|F| mod 2) ⊕ ⊕_{p ∈ F} q^(1)_p = (r mod 2) ⊕ ⊕_{p ∈ F} q^(1)_p`.
   Hence **`α_2(F) = α_1(F)` identically if `r` is even**, and **`α_2(F) = α_1(F) ⊕ π_F` identically if `r` is odd!**
2. **`|F| ≤ r − 2`:** Every `E = F △ {p}` (`|E| = |F| ± 1 ≤ r − 1`) lies in `M(S)` iff `E ⊆ S`, so
   `α_j(F) = [F ⊆ S] ⊕ ⊕_{p ∈ F} [F \ {p} ⊆ S] · q^(j)_p ⊕ ⊕_{p ∉ F} [F ∪ {p} ⊆ S] · (¬q^(j)_p)`.
   - If `|F \ S| ≥ 2`, `α_j(F) = 0`.
   - If `F \ S = {u}`, `α_j(F) = q^(j)_u = g_u := (¬v_u) ∧ q^(1)_u` (identical for `j = 1, 2`).
   - If `F ⊆ S`, with `β_j = ⊕_{p ∈ S} q^(j)_p`: since `|S| = D = 2r` is even, `β_2 = β_1 ⊕ (D mod 2) = β_1 =: β`, and
     `α_j(F) = 1 ⊕ ⊕_{p ∈ F} q^(j)_p ⊕ ⊕_{p ∈ S \ F} (1 ⊕ q^(j)_p) = 1 ⊕ (D − |F|) ⊕ β = (1 ⊕ (r mod 2)) ⊕ β`.
   Hence **`α_2(F) = α_1(F)` identically for ALL `|F| ≤ r − 2` (for both even and odd `r`)**:
   - `F = ∅` (even `r`): `α(∅) = ¬β` (absorbed into block masking `(¬β) ∧ (b_1(∅) ⊕ b_2(∅))`, `0` predicate gates);
   - `|F| = 1` (odd `r`): `α({p}) = (v_p ∧ β) ⊕ g_p`;
   - `|F| ≥ 2`: `α(F) = (π_F ∧ (β if r odd else ¬β)) ⊕ ⊕_{p ∈ F} (π_{F \ {p}} ∧ g_p)`.

Therefore `Reconstruct` outputs `Σ_1 ⊕ Σ_2 = a^c_S = x_i` on every database, index, and coin string (`ε_c = 0`). ∎

---

## 3. Privacy (Perfect, `ε_p = 0`)

Each server `j ∈ {1, 2}` holds a deterministic structure `DS_j` of `x` and uses no coins, so its view is determined by
`q_j`. `q_1 = z_tail` is uniform on `{0, 1}^{m−1}`, independent of `i`, and for every fixed `v`,
`q_2 = z_tail ⊕ v_tail` is likewise uniform on `{0, 1}^{m−1}`, independent of `i`. Privacy is perfect (`ε_p = 0`). ∎

---

## 4. Circuits and Exact Gate Counts

Every gate is a Boolean function of at most two input bits (cost 1); wires, fan-out, and constants are free (rules §3).

### 4.1 Preprocessing: `G_P,1 = G_P,2 = w · Z_even(m, D)`
Per copy, run the subset zeta transform from `F(y) = a_y` (`|y| = D`) and `F(y) = 0` (`|y| ≠ D`): for `p = 0, …, m − 1`
and every `y` with `y_p = 1`, replace `F(y)` by `F(y) ⊕ F(y ⊕ e_p)` (charged iff both inputs are non-constant:
upper weight `t ∈ [1, D]` and lower weight `a ≥ D − t + 1`). Only even-weight final outputs are stored in `DS_j`.
A gate at step `p` for `y` (`y_p = 1`) feeds no even-weight output iff `y_{p+1} = … = y_{m−1} = 1` (`p ≥ m − D`) and
`|y| = a + (m − p)` is odd. Pruning exactly these dead gates leaves `Z_even(m, D)` gates per copy (`w · Z_even(m, D)` total).

### 4.2 Answer Circuits: `G_A,1 = G_A,2 = m − 1`
Each server `j ∈ {1, 2}` computes `¬q^(j)_k` for `k = 1, …, m − 1` (`m − 1` NOT gates, feeding only read addresses,
hence non-absorbable; every coordinate `k` lies in some `F` of size `r ≥ 2`). Each of the `R = V(m − 1, r)` read
nodes addresses `DS_j` at base `0` with wires `q^(j)_k` (`k ∉ F`) or `¬q^(j)_k` (`k ∈ F`) and forwards its `w` bits
directly to `a_j`. All `R` addresses are pairwise distinct on every `q_j` (`B_j = R`, `U_j = C_a,j = w · R`).

### 4.3 Query Circuit (`G_Q = Q(m, D)`) and Self-Contained Whole-Range Unranking Proof

`build_query(m, D)` takes rank `s` (`b = ⌈log₂ C(m, D)⌉` wires, LSB first) and `m − 1` fair coins
`z_tail = (z_1, …, z_{m−1})`, runs `build_unrank(c, s, m, D)` to produce `v = 1_S`, and outputs
`q_2 = (z_1 ⊕ v_1, …, z_{m−1} ⊕ v_{m−1})` (`m − 1` XOR/XNOR gates absorbing any negated literal `v_j`; `q_1 = z_tail`
is pure wiring).

#### Uniform structural construction (`build_unrank`)

The builder maintains physical state flags `τ_1, …, τ_D` (`τ_D = 1` initially; the absorbing done state `t = 0` emits no
gate and is tracked only at compile time) and a residual bus `s` on `b` wires, representing every internal wire as a
signed literal `(wire, polarity)` so internal negations are absorbed into the 4-bit truth table of each consuming
two-input gate. At compile time, for each reachable true state `t* ∈ {0, 1, …, D}`, it maintains:
- a sorted list `I_{t*}` of disjoint closed integer intervals (`merge_iv_c` collapses to the enclosing hull
  `[(res[0][0], res[-1][1])]` whenever `len(res) > 8`; `split_blocks_c` over `width`-bit blocks collapses to the
  enclosing block hull `[(k ≪ width, ((ke + 1) ≪ width) − 1)]` whenever `ke − k > 4`),
- a set `P_{t*}` of bit indices where a Rule-4b shift `+2^j` may currently be pending, and
- an optional marker `msb_only[t*] = (j_m, th_m)` stored only when `t*` was entered exclusively from `t* + 1` via a
  Rule-4b fold at bit `j_m` with `P_{t*+1} = ∅` and threshold `th_m = s_min − C(p + 1, t* + 1)`.

At each step `p = m − 1` down to `0`, `build_unrank` executes:
1. **Bus trim.** Truncate `s` to `b_p = ⌈log₂ max_{t ∈ T} C(p + 1, t)⌉` wires (`0` if max is `1`) and reduce every
   `I_{t*}` (`t* ∈ {0} ∪ T`) modulo `2^{b_p}` via `mod_iv_c`.
2. **Comparison and Rule 3.** For each active `t ∈ T` (`t ≥ 1`): if `C(p, t) = 0`, set `ι_t = τ_t`; if
   `C(p, t) ≥ C(p + 1, t)`, skip `t`. Otherwise let `cap_t = C(p + 1, t)`, `const_t = C(p, t)`,
   `w_t = min(b_p, ⌈log₂ cap_t⌉)`, `r_t = ⌈log₂ C(p, t − 1)⌉` (`0` if `C(p, t − 1) ≤ 1`), and
   `neg = 2^{w_t + 1} − const_t` with bit `j` denoted `k_j`. Compute carries `c_0 = 0`,
   `c_{j+1} = s_j ∨ c_j` (`k_j = 1`) or `s_j ∧ c_j` (`k_j = 0`):
   - *Rule 3a (`only_msb_ge`):* If `msb_only.get(t) == (w_t − 1, const_t)` (exact tuple equality), skip carry gates
     for `j ≥ r_t` and set `c_{w_t} = s_{w_t − 1}`.
   - *Rule 3b (cap-prefix carry skip):* Otherwise, if `P_t = ∅`, `j ≥ r_t`, `k_j = 1`, bit `j` of `const_t` is `0`, and
     `(const_t & ¬(2^{j+1} − 1)) | 2^j ≥ cap_t`, omit the OR gate (`c_{j+1} = c_j`) and set bit `j` in `M_skip`.
3. **Rule 5 (sound guard omission & `r5b` stay folding).** Set `ι_t = c_{w_t}` iff for every other
   `t' ∈ dom(I) \ {t}`, either (a) `max(I_{t'} mod 2^{w_t}) < 2^{w_t − 1}` (under `only_msb_ge`) or
   `max_{x ∈ I_{t'} mod 2^{w_t}} (x & ¬M_skip) < const_t` (otherwise), or (b) `t = 1, t' ≥ 1` and either
   `C(p, t') = 0` or (`C(p, t') ≤ C(p, 1)` and `w_{t'} ≥ w_1`); else set `ι_t = τ_t ∧ c_{w_t}`. Emit
   `v_p = ∨_{t ∈ T} ι_t`. Update each reachable `t ∈ {1, …, D}` by `τ'_t = stay_t ∨ ι_{t+1}` with
   `stay_t = τ_t ∧ ¬ι_t`, except when `t = 1, 0 ∉ dom(I), p ≤ 4` (for even `D ≥ 4, m ≥ 2D`, since state `1` is first
   reachable at `p = m − D ≥ D ≥ 4`, this holds **solely** at `(m, D) = (8, 4), p = 4`, where `ι_1` is guarded): set
   `stay_1 = ¬ι_1`, mark `r5b_fired = True`, omit `∨ ι_2` at `p = 4` (since `ι_1` is guarded) and at `p = 1`.
4. **Rules 1, 2, and 4 (carry-delta residual update).** Skip `t = 1` (Rule 1). For each `t ≥ 2` with `const_t > 0`,
   Rule 4b adds `(t, j)` to `r4_fold` for `j < min(w_t, r_t)` iff:
   - every `j_1 ∈ P_t` satisfies `(j_1 ≥ r_t ∧ j < j_1)` or `(j_1 = j ∧ k_j = 1)`,
   - `c_j` is not constant `0`, `low = const_t mod 2^j > 0`, and `s_min = (const_t & ¬(2^j − 1)) + 2^j` satisfies
     `s_min + 2^j ≥ cap_t`, and
   - with `y_min = s_min − const_t` and `y_max = min(cap_t − 1, s_min + low − 1) − const_t`, we have `y_max < 2^j` and
     the forced-take loop (`_check_multistep_r4b`) holds at every `k = 1, 2, …`: as long as `t − k ≥ 1` and
     `(t − k = 1 ∨ ⌈log₂ C(p − k, t − k − 1)⌉ > j)`, we have `y_min ≥ C(p − k, t − k)` and `y_max < 2^j`, updating
     `(y_min, y_max) ← (y_min − C(p − k, t − k), y_max − C(p − k, t − k))` (terminating when `t − k = 1` after
     checking `y_min ≥ C(p − k, 1)` and `y_max < 2^j`, or when `⌈log₂ C(p − k, t − k − 1)⌉ ≤ j`).
   When `(t, j) ∈ r4_fold` and `j = r_t − 1`, record `r4b_applied[t] = (j, s_min − const_t)`.
   After trimming `s` to `b_{p−1} = ⌈log₂ max_{t ∈ T'} C(p, t)⌉`, for each `t ≥ 2` and each `j < min(b_{p−1}, w_t, r_t)`:
   if `(t, j) ∈ r4_fold`, update `s_j ← s_j ⊕ ι_t` (`k_j = 0`) or leave `s_j` unchanged (`k_j = 1`); otherwise update
   `s_j ← s_j ⊕ (ι_t ∧ (c_j ⊕ k_j))`.
5. **Compile-time metadata updates.**
   - `I'_0`: keep `I_0`, and if `1 ∈ incs` and `1 ∈ dom(I)`, add all `off + p` where `off` is a `w_1`-bit block of `I_1`
     whose local range contains `p`.
   - For `t ∈ T'`: `I'_t` merges (i) all `stay` values from `I_t` with `r mod 2^{w_t} < C(p, t)` (via `split_blocks_c`),
     and (ii) all `enter` values from `I_{t+1}` with `const_{t+1} ≤ r mod 2^{w_{t+1}} ≤ hi_cap` (where `hi_cap = cap_{t+1} − 1`
     if `P_{t+1} = ∅`, else `2^{w_{t+1}} − 1`), mapped on each `r_{t+1}`-bit block (`sr = 2^{r_{t+1}}`) by `_shift_blk`
     to `(r − const_{t+1}) mod sr` together with `+2^{sj}` (clamped at `sr − 1`) for every
     `sj ∈ shifts_in := {j < r_{t+1} : (t + 1, j) ∈ r4_fold ∨ j ∈ P_{t+1}}`.
   - `P'_t = shifts_in` if `enter` is reachable, else `∅` (`stay` contributes no shifts).
   - `msb_only'[t] = r4b_applied[t + 1]` iff `enter` is reachable, `stay` is unreachable (`not has_true_stay`),
     `(t + 1) ∈ r4b_applied`, and `P_{t+1} = ∅`.

#### Whole-range correctness theorem for `build_unrank` (all even `D`, `4 ≤ D ≤ m/2`)

For any valid rank `s_0 ∈ [0, C(m, D))` naming `S = {c_1 < … < c_D} ⊆ [m]`, let `(t*, r*)` be the exact greedy state
at the start of step `p`: `t* = |S ∩ {0, …, p}|` and `r* = Σ_{u=1..t*} C(c_u, u) ∈ [0, C(p + 1, t*))`, and let
`s_bus = int(s[:b_p])` be the integer on the trimmed bus. We first establish four structural lemmas, then prove
invariants (I1)–(I3) by downward induction on `p = m − 1, …, 0`.

- **Lemma U1 (Unique fold bit).** Whenever `(t, j) ∈ r4_fold` at step `p`, necessarily `j = r_t − 1`.
  *Proof.* By definition `rem_cap = C(p, t − 1) = cap_t − const_t` and `r_t = ⌈log₂ rem_cap⌉`, so `2^{r_t − 1} < rem_cap`.
  Since `s_min = (const_t & ¬(2^j − 1)) + 2^j ≤ const_t + 2^j`, any `j ≤ r_t − 2` satisfies
  `s_min + 2^j ≤ const_t + 2^{j+1} ≤ const_t + 2^{r_t − 1} < const_t + rem_cap = cap_t`, contradicting `s_min + 2^j ≥ cap_t`.
  As `j < r_t`, `j = r_t − 1`. ∎

- **Lemma U2 (Single-shift arithmetic preservation).** Suppose at step `p` we have `t* ≥ 2`, `const_{t*} > 0`, and
  `s_bus mod 2^{w_{t*}} = r* + δ` where either (i) `δ = 0`, or (ii) `δ = 2^{j_1}` with `j_1 ∈ P_{t*}` such that
  `(p, t*, r*, j_1)` satisfies the active forced-take chain (`const_{t*} ≤ r* < 2^{j_1}`, continuing along takes until
  reaching `t = 1` or a step with `r_t ≤ j_1`). Then:
  1. `c_{w_{t*}} = [r* ≥ const_{t*}]`, and if `r* ≥ const_{t*}`, then on the `r_{t*}`-bit window (`mod 2^{r_{t*}}`) the
     new bus `s'_bus` satisfies `s'_bus mod 2^{r_{t*}} = r*' + δ'` (where `r*' = r* − const_{t*}`), with either
     `δ' = 0` or a **single** shift `δ' = 2^{j'}` (`j' ∈ shifts_in`, `j' < r_{t*}`) whose forced-take chain holds at
     `(p − 1, t* − 1, r*', j')`.
  2. In particular, whenever `δ ≠ 0`, necessarily `r* ≥ const_{t*}` (the execution **must** take `p` and cannot stay in `t*`).
  *Proof.*
  - *Comparison bit `c_{w_{t*}}`:* If `δ = 0`, `s_bus mod 2^{w_{t*}} = r* < cap_{t*}`. Without Rule 3, ripple addition of
    `2^{w_{t*}+1} − const_{t*}` sets `c_{w_{t*}} = [r* ≥ const_{t*}]`. Under Rule 3b (`P_{t*} = ∅`), skipping bit `j`
    where `k_j = 1, (const_{t*})_j = 0` and `(const_{t*} & ¬(2^{j+1} − 1)) | 2^j ≥ cap_{t*}` is exact because `r* < cap_{t*}`
    makes it impossible to have `r* ≥ const_{t*}` on bits above `j` while `r*_j = 1` (that would imply `r* ≥ cap_{t*}`).
    Under Rule 3a (`msb_only[t*] == (w_{t*} − 1, const_{t*})`), Lemma U3 below gives `s_{w_{t*}−1} = [r* ≥ const_{t*}]`.
    If `δ = 2^{j_1}` (`P_{t*} ≠ ∅`), Rule 3a and 3b are both disabled (`M_skip = 0`); if `j_1 ≥ w_{t*}`, then
    `2^{j_1} ≡ 0 (mod 2^{w_{t*}})` so `s_bus mod 2^{w_{t*}} = r*`; if `j_1 < w_{t*}`, then `const_{t*} ≤ r* < 2^{j_1}`
    implies `const_{t*} ≤ r* + 2^{j_1} < 2^{j_1+1} ≤ 2^{w_{t*}}` (no wrap modulo `2^{w_{t*}}`), so `c_{w_{t*}} = 1 = [r* ≥ const_{t*}]`
    while bits `< j_1` of `r* + 2^{j_1}` equal those of `r*`.
  - *Residual update on a take (`r* ≥ const_{t*}`, bits `0 .. r_{t*} − 1`):* Let `j_f = r_{t*} − 1` be the unique candidate
    fold bit (Lemma U1).
    - *Case 1 (`δ = 0`, or `δ = 2^{j_1}` with `j_1 ≥ r_{t*}`):* Since `2^{j_1} ≡ 0 (mod 2^{r_{t*}})`, the low `r_{t*}` bits
      of `s_bus` equal `r* mod 2^{r_{t*}}`, so all carries `c_0, …, c_{r_{t*}−1}` equal the exact unshifted carries of `r*`.
      If `(t*, j_f) ∉ r4_fold`, every bit `j < r_{t*}` receives the exact bit of `r*' = r* − const_{t*}`, giving `δ' = 0`.
      If `(t*, j_f) ∈ r4_fold`, bits `< j_f` are exact. At bit `j_f`: because `low = const_{t*} mod 2^{j_f} > 0`,
      `k_{j_f} = 1 − (const_{t*})_{j_f}`; exact subtraction flips `s_{j_f}` by `c_{j_f} ⊕ k_{j_f}`, whereas Rule 4b fixes
      `c_{j_f}` to `1` (flipping by `1 ⊕ k_{j_f}`). When `c_{j_f} = 1`, the update is exact (`δ' = 0`). When `c_{j_f} = 0`,
      since `const_{t*} ≤ r* < cap_{t*}` and `s_min + 2^{j_f} ≥ cap_{t*}`, `r*` must lie in `[s_min, min(cap_{t*} − 1, s_min + low − 1)]`,
      hence `y_min ≤ r*' ≤ y_max < 2^{j_f}`: bit `j_f` of `r*'` is `0`, and flipping it adds exactly `δ' = +2^{j_f}`
      (`j_f ∈ shifts_in`), with the forced-take chain verified by `_check_multistep_r4b` on `[y_min, y_max]`.
    - *Case 2 (`δ = 2^{j_1}` with `j_1 < r_{t*}`, and `(t*, j_f) ∉ r4_fold`):* From `0 < const_{t*} ≤ r* < 2^{j_1}`:
      bit `l` of both `r*` and `const_{t*}` is `0` for all `l ≥ j_1`, hence `k_l = 1` for all `l ≥ j_1`; bit `j_1` of `s_bus`
      is `1` and bits `l > j_1` of `s_bus` (below `w_{t*}`) are `0`. Since `r* mod 2^{j_1} = r* ≥ const_{t*} = const_{t*} mod 2^{j_1}`,
      adding `2^{j_1} − const_{t*}` on bits `< j_1` produces no borrow (`c_{j_1} = 1`), and by induction `c_l = 1` for all
      `l ≥ j_1`. Thus bits `< j_1` receive exact `r*' = r* − const_{t*} < 2^{j_1}`, while for every `l ∈ [j_1, r_{t*} − 1]`
      the normal update has `flip_l = c_l ⊕ k_l = 1 ⊕ 1 = 0`, leaving `s'_{j_1} = 1` and `s'_l = 0` (`l > j_1`). Hence
      `s'_bus mod 2^{r_{t*}} = r*' + 2^{j_1}` (the same single shift `j_1 ∈ shifts_in`, continuing its forced-take chain).
    - *Case 3 (`δ = 2^{j_1}` with `j_1 < r_{t*}`, and `(t*, j_f) ∈ r4_fold`):* By the pending-shift guard in Rule 4,
      `j_1 < r_{t*}` forces `j_1 = j_f = r_{t*} − 1` and `k_{j_f} = 1`. Just as in Case 2, `0 < const_{t*} ≤ r* < 2^{j_f}`
      gives `s_{j_f} = 1`, exact subtraction on bits `< j_f` yielding `r*' < 2^{j_f}`, and Rule 4b with `k_{j_f} = 1` leaves
      `s_{j_f} = 1` unchanged. Thus `s'_bus mod 2^{r_{t*}} = r*' + 2^{j_f}` (still a single shift, NEVER doubled!). ∎

- **Lemma U3 (Exact stored `msb_only` invariant).** Whenever `msb_only[t] = (j_m, th_m)` is stored at the start of step
  `p`, every execution with `t* = t` satisfies `s_{j_m} = [r* ≥ th_m]` (whenever `j_m < b_p`). Consequently, whenever
  the code's tuple-equality test `msb_only.get(t) == (w_t − 1, C(p, t))` passes, `s_{w_t − 1} = [r* ≥ C(p, t)]`.
  *Proof.* `msb_only[t] = (j_m, th_m)` is stored only when step `p + 1` entered `t` exclusively from `t + 1`
  (`not has_true_stay`) with `P_{t+1} = ∅` (so `δ = 0` on entry to step `p + 1`), `(t + 1, j_m) ∈ r4_fold`,
  `j_m = r_{t+1} − 1`, and `th_m = s_min − const` (where `const = C(p + 1, t + 1)`, `low = const mod 2^{j_m} > 0`, and
  `s_min = const − low + 2^{j_m}`). Let `r_{prev}* ∈ [const, C(p + 2, t + 1))` be the residual at step `p + 1` that
  took `p + 1`, so `r* = r_{prev}* − const ∈ [0, C(p + 1, t))` and `C(p + 1, t) ≤ 2^{j_m + 1}`. Notice that
  `s_min + low − const = 2^{j_m}` identically. Partition `[0, C(p + 1, t))` into three ranges:
  1. `0 ≤ r* < th_m` (`const ≤ r_{prev}* < s_min`): `r_{prev}* mod 2^{j_m} ≥ low`, so `c_{j_m} = 1`, exact subtraction
     applies at bit `j_m`, and as `r* < th_m = 2^{j_m} − low < 2^{j_m}`, bit `j_m` of `s_bus` is `0`.
  2. `th_m ≤ r* < 2^{j_m}` (`s_min ≤ r_{prev}* < s_min + low`): `r_{prev}* mod 2^{j_m} < low`, so `c_{j_m} = 0`; Rule 4b
     flips bit `j_m` from `0` to `1`, so bit `j_m` of `s_bus` is `1`.
  3. `2^{j_m} ≤ r* < C(p + 1, t) ≤ 2^{j_m + 1}` (`r_{prev}* ≥ s_min + low`): since `r_{prev}* < cap ≤ s_min + 2^{j_m}`,
     `r_{prev}* mod 2^{j_m} ≥ low`, so `c_{j_m} = 1`, exact subtraction applies, and bit `j_m` of `r*` (hence of `s_bus`) is `1`.
  In all three ranges, `s_{j_m} = [r* ≥ th_m]`. ∎

- **Lemma U4 (Interval containment under folds, truncations, and state updates).** If `s_bus ∈ I_{t*}` at the start of
  step `p` and Lemma U2 holds, then after step `p`'s update and `b_{p−1}`-bit trim, `s'_bus ∈ I'_{t*'}`.
  *Proof.*
  - *Step `p` trim:* `mod_iv_c` computes `{x mod 2^{b_p} : x ∈ I_{t*}}` and merges via `merge_iv_c` (whose hull collapse
    for `len > 8` is a superset).
  - *`stay` (`t*' = t* ≥ 1`):* By Lemma U2(2), staying requires `δ = 0`, so `s_bus mod 2^{w_{t*}} = r* < C(p, t*)` and
    `s_bus` is unchanged on all bits. `split_blocks_c` intersects each `w_{t*}`-bit block with `[0, C(p, t*) − 1]` (or
    collapses to the full enclosing block hull when `ke − k > 4`, a superset), so `s_bus` lies in the `stay` list.
  - *`enter` (`t*' = t* − 1 ≥ 1`):* Write `s_bus = off + r_mod` (`r_mod = s_bus mod 2^{w_{t*}}`). By Lemma U2,
    `const_{t*} ≤ r_mod ≤ hi_cap` (`cap_{t*} − 1` if `P_{t*} = ∅`, else `2^{w_{t*}} − 1`). Only bits `< r_{t*}` of `s_bus`
    change, preserving the `r_{t*}`-bit block offset `off_r`. Within `off_r` (size `sr = 2^{r_{t*}}`), let
    `r_rem = s_bus mod sr`. In every case of Lemma U2, `s'_bus mod sr` equals either `(r_rem − const_{t*}) mod sr`
    (exact subtraction, dropped shift `j_1 ≥ r_{t*}`, or preserved shift `j_1 < r_{t*}`, since
    `((r* + 2^{j_1}) − const_{t*}) mod sr = r*' + 2^{j_1}`), or `((r_rem − const_{t*}) mod sr) + 2^{j_f} < sr` (new
    Rule-4b fold with `j_f ∈ shifts_in`). `_shift_blk` emits both intervals (or `[off_r, off_r + sr − 1]` on wrap), so
    `s'_bus` before trimming lies in the `enter` list.
  - *`t* = 1 → t*' = 0`:* Here `r* = C(p, 1) = p`, `s_bus` is unchanged (Rule 1). If `δ = 0`, `s_bus mod 2^{w_1} = p`.
    If `δ = 2^{j_1}` is active, the forced-take chain at `t = 1` guarantees `p = r* < 2^{j_1}`, hence `p + 1 ≤ 2^{j_1}`,
    so `w_1 = ⌈log₂(p + 1)⌉ ≤ j_1`, whence `2^{j_1} ≡ 0 (mod 2^{w_1})` and **still** `s_bus mod 2^{w_1} = p`! Thus
    `s_bus = off + p` lies in `I'_0`.
  - *`t* = 0 → t*' = 0`:* `s_bus` is unchanged and `I_0 ⊆ I'_0`.
  Finally, `merge_iv_c` and the next step's `mod_iv_c(·, 2^{b_{p−1}})` preserve membership. ∎

**Induction invariants at the start of step `p` (`p = m − 1, …, 0`):**
- **(I1)** For all `t ≥ 2` in `T`, `τ_t = [t* = t]`. For `t = 1 ∈ T`: if `r5b_fired = False`, `τ_1 = [t* = 1]`; if
  `r5b_fired = True` (which occurs solely at `(m, D) = (8, 4)` for `p ≤ 3`), `τ_1 = 1` on `t* = 1`, `τ_1 = 0` on
  `t* = 0`, and `τ_1 = 1` whenever `t* ≥ 2` and `r* < p`.
- **(I2)** If `t* ≥ 1`, `s_bus mod 2^{w_{t*}} = r* + δ` where either `δ = 0`, or `δ = 2^{j_1}` (`j_1 ∈ P_{t*}`) with
  the forced-take chain active at `(p, t*, r*, j_1)`. Whenever `msb_only[t*] = (j_m, th_m)` is stored and `j_m < b_p`,
  `s_{j_m} = [r* ≥ th_m]`.
- **(I3)** `t* ∈ dom(I)` and `s_bus ∈ I_{t*}`.

*Proof of induction.*
- *Base (`p = m − 1`):* `t* = D`, `r* = s_0 ∈ [0, C(m, D))`, `τ_D = 1`, `s_bus = s_0 ∈ I_D`, `δ = 0`, `P_D = ∅`,
  `msb_only = ∅`, `r5b_fired = False`. Thus (I1)–(I3) hold.
- *Step `p` outputs:* By (I2) and Lemmas U2–U3, when `t* ≥ 2`, `c_{w_{t*}} = [r* ≥ C(p, t*)]`. When `t* = 1`, if
  `δ = 0` then `s_bus mod 2^{w_1} = r*` gives `c_{w_1} = [r* ≥ p]` (with Rule 3 exact as above), and if `δ = 2^{j_1}`
  is active then the forced-take chain gives `p = C(p, 1) ≤ r* < 2^{j_1}`, whence `w_1 = ⌈log₂(p + 1)⌉ ≤ j_1` and
  `s_bus mod 2^{w_1} = r* = p`, again giving `c_{w_1} = 1 = [r* ≥ p]`. For any active
  `t ≠ t*`, (I3) gives `s_bus ∈ I_{t*}`: under Rule 5 clause (a), `c_{w_t} = 0` (so `ι_t = 0` even unguarded); under
  clause (b) (`t = 1, t* ≥ 1`), `c_{w_1} = 1 ⇒ s_bus mod 2^{w_{t*}} ≥ s_bus mod 2^{w_1} ≥ C(p, 1) ≥ C(p, t*) ⇒ ι_{t*} = 1`
  (so `v_p = 1` already, and Rule 1 ensures `ι_1` never modifies `s`); and when `r5b_fired` (`(8, 4), p ≤ 3`),
  `C(p, t') ≤ C(p, 1)` for all `t' ≥ 2`, so `ι_1 = 1` on `t* ≥ 2` again implies `ι_{t*} = 1`. Therefore
  `v_p = [t* ≥ 1 ∧ r* ≥ C(p, t*)] = [p ∈ S]`, and `ι_t = [t* = t ∧ r* ≥ C(p, t)]` is exact for every `t ≥ 2`.
- *Preservation to `p − 1`:*
  - *(I1):* Exact `ι_t` (`t ≥ 2`) preserves `τ'_t = [t*' = t]` for all `t ≥ 2`. For `t = 1`: when `r5b_fired = False`
    and `r5b` does not fire, `τ'_1 = [t*' = 1]` directly. When `r5b` fires (`(8, 4)` at `p = 4`), `ι_1` is guarded, so
    `t* = 1 ⇒ τ'_1 = ¬ι_1 = [t*' = 1]`, while `t* ≥ 2 ⇒ τ_1 = 0 ⇒ ι_1 = 0 ⇒ stay_1 = 1` (making `∨ ι_2` redundant and
    giving `τ'_1 = 1` on both `t*' = 1` and `t*' ≥ 2`). At subsequent `p ∈ {3, 2, 1}` with `r5b_fired = True`, any
    `t*' ≥ 2` with `r*' < p − 1` came from `t* ≥ 2` with `r* < p`, hence by (I1) `τ_1 = 1` and `s_bus mod 2^{w_1} = r* < p`
    gives `ι_1 = 0`, so `stay_1 = 1` and `τ'_1 = 1`; at `p = 1`, `t* = 2 ⇒ r* = 0 < 1 ⇒ τ_1 = 1, ι_1 = 0 ⇒ stay_1 = 1`,
    making `∨ ι_2` redundant.
  - *(I2):* By Lemma U2, exact `ι_{t*}` (`t* ≥ 2`) preserves the single-shift residual contract on `s'_bus mod 2^{w'_{t*'}}`
    (since `w'_{t*'} ≤ r_{t*}` on takes, and `s` is untouched on stays and `t* ≤ 1`); Lemma U3 establishes the stored
    `msb_only` invariant whenever `msb_only'[t*']` is set.
  - *(I3):* Immediate by Lemma U4. ∎

`Q(m, D)` is the exact number of gates of `build_query(m, D)` reachable from `(v, q_2)` (deterministic procedure-defined
count, rules §3, §8). `small_case_test()` exhaustively verifies (I1)–(I3) — including the unconditional stored
`msb_only` invariant `s_{j_m} = [r* ≥ th_m]` and the single-shift contract — at every step `p` and every rank
`s_0 ∈ [0, C(m, D))` across all 10 `SMALL_CASES` (`(8, 4)` through `(14, 6)`).

**Exact `Q(m, D)` for all 25 listed points:**

| `(m, D)` | `Q(m, D)` | `(m, D)` | `Q(m, D)` | `(m, D)` | `Q(m, D)` | `(m, D)` | `Q(m, D)` | `(m, D)` | `Q(m, D)` |
|---|---:|---|---:|---|---:|---|---:|---|---:|
| (16, 6) | 875 | (18, 8) | 1,347 | (20, 8) | 1,769 | (22, 10) | 2,463 | (24, 10) | 3,143 |
| (26, 12) | 4,072 | (28, 12) | 4,993 | (30, 14) | 6,192 | (32, 14) | 7,667 | (34, 16) | 9,252 |
| (37, 18) | 11,978 | (40, 16) | 14,783 | (42, 16) | 16,803 | (44, 18) | 20,083 | (45, 18) | 21,317 |
| (45, 20) | 21,931 | (46, 16) | 20,842 | (49, 16) | 24,065 | (50, 18) | 27,545 | (52, 20) | 32,342 |
| (56, 22) | 41,276 | (60, 24) | 51,515 | (64, 24) | 61,063 | (68, 26) | 74,447 | (72, 28) | 89,240 |

### 4.4 Reconstruction Circuit: `G_R = G_pred(m, D) + w · (3R + 1[r odd] · C(m, r) − 1) + 3 · (w − 1)`

**Part I — Predicate subcircuit (`G_pred(m, D)` gates).** From client state `(v, z_tail)`:
1. `q^(1)_0 = (r mod 2) ⊕ z_1 ⊕ … ⊕ z_{m−1}`: `m − 2` gates.
2. Prefix ORs `u_1 = v_0`, `u_k = u_{k−1} ∨ v_{k−1}` for `2 ≤ k ≤ m − D`: `m − D − 1` gates.
3. Minimum-element shifted masks `h_a`: `h_0 = v_0 ⊕ q^(1)_0` (`1` gate), `h_a = (v_a ∧ ¬u_a) ⊕ q^(1)_a` for
   `1 ≤ a ≤ m − D − 1` (`2(m − D − 1)` gates), `h_{m−D} = XNOR(u_{m−D}, q^(1)_{m−D})` (`1` gate), and `h_a = q^(1)_a`
   for `a > m − D` (`0` gates). Subtotal: `2(m − D)` gates.
4. `β = ⊕_{p=0..m−1} (v_p ∧ q^(1)_p)`: `2m − 1` gates. (Subtotal 1–4: `6m − 3D − 4`.)
5. Products `π_E = π_{E \ {max E}} ∧ v_{max E}` for `2 ≤ |E| ≤ r − 1` (if `r` even) or `2 ≤ |E| ≤ r` (if `r` odd):
   `Σ_{s=2..r−1+1[r odd]} C(m, s)` gates; and `g_p = (¬v_p) ∧ q^(1)_p` for `r ≥ 3` (`m` gates).
6. Masks `α_1(F)` for `|F| = r`: `(2r − 1) · C(m, r)` gates, plus `C(m, r)` XOR gates `α_2(F) = α_1(F) ⊕ π_F` when
   `r` is odd (`0` when `r` is even).
7. Shared masks `α(F)` for `|F| ∈ {r − 2, r − 4, …}`: `0` gates for `F = ∅` (`¬β` absorbed into block masking),
   `2m` gates for `|F| = 1`, and `(2s + 1) · C(m, s)` gates for each `s ≥ 2`.

All gate pairs are distinct and every gate feeds an output (`created == reachable == G_pred(m, D)` verified for
`r = 2, 3, 4, 5`).

**Part II — Factored block masking, accumulation, and selection:**
- If `r` is even: all `R` blocks share `α_1(F) = α_2(F)`, so for each `F` compute `d(F) = b_1(F) ⊕ b_2(F)` (`w` XORs)
  and `α(F) ∧ d(F)` (`w` gates, absorbing `¬β` for `F = ∅` into `(¬β) ∧ d(∅)`), then XOR the `R` masked blocks
  bitwise (`w(R − 1)` XORs): `w(3R − 1)` gates.
- If `r` is odd: the `R_lo = R − C(m, r)` blocks with `|F| ≤ r − 2` share `α(F)` (`2w R_lo` gates producing `R_lo`
  masked blocks); the `C(m, r)` blocks with `|F| = r` mask `α_1(F) ∧ b_1(F)` and `α_2(F) ∧ b_2(F)` (`2w C(m, r)`
  gates producing `2 C(m, r)` masked blocks); XORing all `R + C(m, r)` masked blocks takes `w(R + C(m, r) − 1)` XORs.
  Total: `w(3R + C(m, r) − 1)` gates.
- Selecting bit `c ∈ [w]` via a `w`-to-1 multiplexer tree costs `3(w − 1)` gates.

---

## 5. No-Padding Verification (Rules §5, Kinds 1–5)

1. **Kind 1 (unused stored bits):** Every even-weight `y ∈ {0, 1}^m` is read by `Answer_j` on `q^(j) = y ⊕ 1_{F_0}`
   (for any fixed `F_0` of size `r`, since `|q^(j)| ≡ r (mod 2)`), and every bit of every read block is sent in `a_j`.
2. **Kind 2 (ignored/duplicate message bits):** `q_1` and `q_2` are `m − 1` independent uniform bits, all used; all
   `R` answer blocks are pairwise distinct on every query and every block feeds `Reconstruct`.
3. **Kind 3 (removable gates/reads):** `Preprocess_j` has zero dead gates (`Z_even`); `Answer_j` has only `m − 1`
   read-address NOT gates (all needed on high-weight `q^(j)`); `Query` has `0` single-gate ODCs across all 10
   exhaustive small even cases (`checkers/odc_scan.py`); `Reconstruct` has zero dead gates, zero absorbable NOTs,
   and `0` true-protocol-output single-gate ODCs (verified exhaustively on `(8, 4)` over all 8,960 `(S, z)` vectors
   and across targeted + random sweeps on `(10, 4)` and `(12, 6)`).
4. **Kind 4 (static duplicate reads):** All `R` block addresses read by each server are pairwise distinct on every query.
5. **Kind 5 (error-only subcircuits):** `ε_c = ε_p = 0`.

---

## 6. Native Points and Verification Script (`costs.py`)

`costs.py` emits 26 exact even-degree native points (the 25 of `10e5ecf5` plus `m41D20`). At `n = 10^21` it
nominates the direct sum `(m41D20, 64,204, m37D18, 749,092)` (`NOMINATED_DIRECT_SUMS[21]`, printed in the
`direct_sums` field of mode `size`), which is the headline of §0.
`costs.small_case_test()` exhaustively verifies `build_query` across all 9 `SMALL_CASES` (`2.76B+` wire checks),
mechanically checks `(I1)–(I3)` and 100% branch coverage over all 26 `PARAMS`, verifies `Z_even`, full even-weight
block coverage, `G_pred` across `r = 2, 3, 4, 5` (`(8, 4)..(20, 10)`), and exact end-to-end recovery across all
`2^{C(m, D)}` databases via linearity.

---

## 7. Relation to Published Work

- **Prior work.** Builds on Henzinger and Ragavan, *Two-Server Private Information Retrieval in Sublinear Time and
  Quasilinear Space* (EUROCRYPT 2026; ePrint 2025/2008) for binary finite-difference PIR.
- **What is new here.** Extending Euler's homogeneous identity over `F_2` to **even degrees `D = 2r`** with
  `min(S)`-symmetry breaking on the middle layer `|U| = r`, yielding a **completely symmetric half-storage**
  protocol (`S_1 = S_2 = w · 2^(m−1)`, `G_A,1 = G_A,2 = m − 1`, `R_1 = R_2 = V(m − 1, r)`, dead-gate-pruned
  `Z_even(m, D)`, and factored `3w`-per-block client reconstruction for shared masks). In the source submission (`n = 10^17`), 2 copies of
  `m45D18` establish `W = 61,130,588,094,552` inside `S ≤ 16n` (`S = 11.53 n`, `28%` faster than starter's `S ≤ 16n`
  and `818×` faster than full download) with `W · P = 2.245 × 10^{33}`.
- **This port (`n = 10^21`).** The nominated direct sum `(m41D20, 64,204, m37D18, 749,092)` gives
  `W = 5,886,550,802,466,778,352` (`0.0059 n`) within `S ≤ 4n` (§0).
