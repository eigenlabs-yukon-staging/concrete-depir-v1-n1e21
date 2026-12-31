# Half-Parity Euler Finite-Difference Two-Server PIR (4 KiB Records) at `n = 10^{21}`: W records unconstrained, within `S ≤ 64n` and within `S ≤ 16n`

> This is a port to the `10^{21}` board of submission `b526bf6e`, made on the `n = 10^{17}` board by the same account
> and AI-judged valid. The scheme, circuits, proofs and tests are unchanged. New in this port:
> - six listed points: `m55D21`, `m57D21`, `m57D25`, `m60D23`, `m62D17` and `m63D21`, all in the declared range;
> - three nominated direct sums at `n = 10^{21}` (Part C);
> - this header and the §0 headline.

> Written against `rules.md` revision 6.4. Every circuit, correctness proof, privacy proof, no-padding proof, and
> exact integer cost below is completely self-contained over the entire declared parameter range.

Notation. `w = 32768 = 2^15` (one 4 KiB block). `C(a, b)` is a binomial coefficient (`0` if `b < 0` or `b > a`).
`V(m, r) = Σ_{s=0..r} C(m, s)` (`0` if `r < 0`). `[m] = {0, …, m − 1}`. For `U ⊆ [m]`, `1_U ∈ {0, 1}^m` is its
indicator vector, `e_p = 1_{p}`, and `|y| = Σ_{p=0..m−1} y_p` is Hamming weight. All bit arithmetic is over `F_2`
(`⊕` is XOR).

---

## 0. Theorem Statement

**Theorem (Half-parity Euler finite-difference two-server PIR, 4 KiB records).**
Let `m` and `D` be integers with `D` odd, `3 ≤ D ≤ m/2`, and put `r = (D − 1)/2 ≥ 1`, `w = 32768`,
`n_0 = w · C(m, D)`, and `R = V(m − 1, r)`. The two-server PIR protocol of Sections 1–4 below has **perfect
correctness** (`ε_c = 0`, declared `"p"`) and **perfect privacy** (`ε_p = 0`, declared `"p"`) for database size
`n_0`, with exact per-server quantities:

| Quantity | Server 1 (`j = 1`, odd-weight half-table) | Server 2 (`j = 2`, odd + trimmed even tables) |
|---|---|---|
| `S_j` (bits stored) | `w · 2^(m−1)` | `w · (2^m − 2^(r−1))` |
| `R_j` (read nodes) | `R = V(m − 1, r)` | `R = V(m − 1, r)` |
| `B_j` (worst-case distinct blocks) | `R` | `R` |
| `U_j` (worst-case stored bits used) | `w · R` | `w · R` |
| `G_A,j` (answer gates) | `m − 1` | `4m − 10` (`r = 1`); `6m − 4r − 12` (`r ≥ 2`) |
| `G_P,j` (preprocessing gates) | `w · Z_1(m, D)` | `w · Z(m, D)` |
| `C_q,j`, `C_a,j` (message bits) | `m − 1`, `w · R` | `m − 1`, `w · R` |

and exact client gate counts:
- `G_Q = Q(m, D)` (procedure-defined exact size of `build_query(m, D)`, §4.3),
- `G_R = G_pred(m, D) + w · (4R − 1 − 1[r = 1]) + 3 · (w − 1)` (exact closed form, §4.4),

where:
- `Z(m, D) = Σ_{p=0..m−1} Σ_{t=1..min(D, m−p)} C(m − p − 1, t − 1) · (2^p − V(p, D − t))`,
- `Z_1(m, D) = Z(m, D) − Σ_{p=m−D..m−1} Σ_{a=D−(m−p)+1..p, a≡m−p (mod 2)} C(p, a)`,
- `G_pred(m, D)` is the exact closed-form sum of §4.4 (`k_P = m − r − 4`, `k_D = m − r − 6`):
  - Base (`q^(1)_0, q^(2)_0, s[2..m−r−2], e[1..k_P−1], P_in`): `(2m − r − 4) + (3 k_P) = 5m − 4r − 16`.
  - Shared `β_1, π, g`: `1[r ≥ 2] · ((2m − 1) + Σ_{s=2..r−1} C(m, s)) + 1[r ≥ 3] · m`.
  - Server 1 masks `α_1`: `1[r ≥ 2] · ((2r − 1) C(m, r) + Σ_{s ∈ {r−2, r−4, …}, s ≥ 1} (2 if s = 1 else 2s + 1) C(m, s))`.
  - Server 2 Part A masks `α_{2,ev}`: `4(m − r − 2) + (m − 1) + (m − r) + 1[r ≥ 2] · (Σ_{s=2..r−1} (C(m − 1 − (r − 1 − s), s) − C(s + 2, s)) + (2r − 1) C(m − 1, r))`.
  - Server 2 Part B masks `α_{2,od}`: `0` (`r = 1`); `1 + 2m` (`r = 2`); and for `r ≥ 3`:
    `Σ_{s=1..r−2} C((m − 1) − max(0, r − 3 − s), s) + Σ_{s=1..r−2} C(m − r − 5, s) + 2 C(m, r − 2) + (2r − 2) C(m, r − 1)`
    plus `(2m − 1)` (`r = 3`), `2(m − 1)m` (`r = 4`), or `(2m − 1) C(m, r − 3) + Σ_{s ∈ {r−5, r−7, …}, s ≥ 1} (2 if s = 1 else 2s + 1) C(m, s)` (`r ≥ 5`).

**Headline at `n = 10^{21}`:** the nominated direct sum `(m62D17, 4, m63D21, 1)` (Part C, row 1), with exact
scores `W = 4,768,382,780,769,894`, `S = 906,694,364,710,971,847,475,200`, `C = 4,768,382,780,768,379`, `L = 19,079,046,763,988,682` and `P = 17,491,513,880,670,372,275,814,400`. Part C also
nominates `(m57D21, 4, m60D23, 1)` within `S ≤ 64n` and `(m55D21, 1, m57D25, 3)` within `S ≤ 16n`.

*(Context: at `n = 10^17` the source submission `b526bf6e` padded `m51D15`, giving `W = 3,871,376,539,914`, 13.39%
below the starter's `V(51, 7)`-read point, because `R = V(50, 7)`. It is not nominated here.)*

---

## 1. Storage Layout and Protocol Overview

### 1.1 Index and Polynomials
The index `i ∈ [n_0]` arrives as `⌈log₂ n_0⌉` unsigned binary wires (LSB first): its low 15 wires are the copy index
`c = i mod w ∈ [w]`, and its remaining wires are the colex rank `s = ⌊i / w⌋ ∈ [C(m, D)]` (pure wiring since
`w = 2^15`), naming the unique `D`-subset `S = {c_1 < … < c_D} ⊆ [m]` with `s = Σ_{t=1..D} C(c_t, t)`.
For each copy `c ∈ [w]`, define the homogeneous degree-`D` multilinear polynomial over `F_2`:

    f_c(y) = ⊕_{|T| = D} a^c_T · Π_{p ∈ T} y_p,     a^c_T = x_{w · rank(T) + c},     y ∈ {0, 1}^m.

Denote by `f(y) = (f_0(y), …, f_{w−1}(y)) ∈ {0, 1}^w` the 4 KiB block at evaluation point `y ∈ {0, 1}^m`. Note that
`f(y) = 0^w` identically for every `y` with `|y| < D`.

### 1.2 Storage Layout (`DS_1`, `DS_2`)
- **Server 1 (`DS_1`, `S_1 = w · 2^(m−1)` bits, `2^(m−1)` blocks):** stores `f(y)` for every **odd-weight**
  `y ∈ {0, 1}^m` at block index `addr_odd(y) = Σ_{j=1..m−1} y_j · 2^(j−1) ∈ [0, 2^(m−1))` (bit `y_0 = 1 ⊕ y_1 ⊕ … ⊕ y_{m−1}`
  is uniquely determined by odd parity).
- **Server 2 (`DS_2`, `S_2 = w · (2^m − 2^(r−1))` bits, `2^m − 2^(r−1)` blocks):** two contiguous sub-tables:
  1. **Table 2-ODD** (blocks `0, …, 2^(m−1) − 1`): identical to `DS_1`, storing `f(y)` for every odd-weight `y` at
     block index `addr_odd(y) = Σ_{j=1..m−1} y_j · 2^(j−1)`.
  2. **Table 2-EVEN** (blocks `2^(m−1), …, 2^m − 2^(r−1) − 1`): for every **even-weight** `y ∈ {0, 1}^m`, define its
     MSB-first `(m − 1)`-bit offset `off_even(y) = Σ_{j=0..m−2} y_j · 2^(m−2−j) ∈ [0, 2^(m−1))` (`y_{m−1} = y_0 ⊕ … ⊕ y_{m−2}`).
     Store `f(y)` iff `off_even(y) ≥ 2^(r−1)` (i.e., `y_j = 1` for at least one `j ∈ {0, …, m − 1 − r}`), placed at
     block index `2^(m−1) + (off_even(y) − 2^(r−1)) = (2^(m−1) − 2^(r−1)) + off_even(y)`. The `2^(r−1)` omitted
     even-weight vectors have `y_0 = … = y_{m−1−r} = 0` (so `|y| ≤ r < D`, `f(y) = 0^w`) and are never addressed by
     `Answer_2` (Lemma 3).

### 1.3 Protocol
1. **`Query(s; z_tail)`:** Draw `m − 1` fair coins `z_tail = (z_1, …, z_{m−1})`. Unrank `v = 1_S ∈ {0, 1}^m` from `s`
   (§4.3). Send `q_1 = z_tail` to Server 1 (wiring) and `q_2 = z_tail ⊕ v_tail` to Server 2 (`m − 1` XOR/XNOR gates).
   Keep `(v, z_tail, q_2, c)` in client state. Implicitly define the full `m`-bit masked vectors:
   `q^(1) = (z_0, z_1, …, z_{m−1})` where `z_0 = ((r + 1) mod 2) ⊕ z_1 ⊕ … ⊕ z_{m−1}`, so `|q^(1)| ≡ r + 1 (mod 2)`,
   and `q^(2) = q^(1) ⊕ v`, so `|q^(2)| ≡ (r + 1) + (2r + 1) ≡ r (mod 2)`.
2. **`Answer_1(DS_1, q_1)`:** For every `F ⊆ [m]` with `|F| ∈ {r, r − 2, …}` (count: `Σ_{s≡r (2), s≤r} C(m, s) = V(m − 1, r) = R`),
   `y = q^(1) ⊕ 1_F` has odd weight (`|y| ≡ (r + 1) + r ≡ 1 (mod 2)`). Read block `addr_odd(y)` from `DS_1` (base `0`,
   wires `q^(1)_j` for `j ∉ F` and `¬q^(1)_j` for `j ∈ F`, `1 ≤ j ≤ m − 1`) and send the `R` blocks in public order.
3. **`Answer_2(DS_2, q_2)`:** Recover `q^(2)_0 = (r mod 2) ⊕ q^(2)_1 ⊕ … ⊕ q^(2)_{m−1}` and define the pivot
   `p* = min(supp(q^(2)) ∪ {m − 1}) ∈ [m]` and order-preserving bijection `φ : [m − 1] → [m] \ {p*}` by
   `φ(i) = i` if `i < p*` and `φ(i) = i + 1` if `i ≥ p*`. Perform `R = C(m − 1, r) + V(m − 1, r − 1)` reads:
   - **Part A (`C(m − 1, r)` Table 2-EVEN reads):** For each `E_raw ∈ C([m − 1], r)`, read Table 2-EVEN at base
     `2^(m−1) − 2^(r−1)` using the weight-trimmed global address wires `(q_k, a_k, b_k, c_k)` of §4.2 (which equal
     `off_even(q^(2) ⊕ 1_{φ(E_raw)})` on every execution where `f(y)` can be nonzero, Lemma 3).
   - **Part B (`V(m − 1, r − 1)` Table 2-ODD reads):** For each `F ⊆ [m]` with `|F| ∈ {r − 1, r − 3, …}`,
     `y = q^(2) ⊕ 1_F` has odd weight; read Table 2-ODD at base `0`, offset `addr_odd(y)`.
   Send all `R` blocks in public order (`C_a,2 = w · R`).
4. **`Reconstruct(state, a_1, a_2)`:** Compute the `2R` 1-bit masks `α_1(F)`, `α_{2,ev}(E_raw)`, `α_{2,od}(F)` via
   the weight-trimmed predicate circuit (§4.4), mask and bitwise-XOR all `2R` blocks, and select bit `c` via a
   `w`-to-1 multiplexer tree.

---

## 2. Correctness (Perfect, `ε_c = 0`)

**Lemma 1 (Finite-difference identity).** For any `S ⊆ [m]` with `|S| = D = 2r + 1` and `q^(2) = q^(1) ⊕ 1_S`:
`a^c_S = Σ_1 ⊕ Σ_2`, where `Σ_j = ⊕_{E ⊆ S, |E| ≤ r} f_c(q^(j) ⊕ 1_E)`.

*Proof.* By linearity it suffices to test one monomial `g(y) = Π_{p ∈ T} y_p` (`|T| = D`): if `T ≠ S`, pairing
`U ⊆ S` with `U △ {p}` for any `p ∈ S \ T` cancels; if `T = S`, `⊕_{U ⊆ S} g(q^(1) ⊕ 1_U) = Π_{p ∈ S} ((q^(1)_p ⊕ 0) ⊕ (q^(1)_p ⊕ 1)) = 1`.
Splitting `2^S` into `|U| ≤ r` (`E = U`, giving `Σ_1`) and `|U| ≥ r + 1` (`E = S \ U`, `|E| ≤ r`, giving
`q^(1) ⊕ 1_U = q^(2) ⊕ 1_E`, i.e., `Σ_2`) partitions `2^S` because `D = 2r + 1`. ∎

**Lemma 2 (Euler's homogeneous identity over `F_2`).** For every `y ∈ {0, 1}^m` and homogeneous odd-degree-`D` `f_c`:

    ⊕_{p ∈ supp(y)} f_c(y ⊕ e_p) = (|y| − D mod 2) · f_c(y) = { f_c(y) if |y| is even; 0 if |y| is odd.

*Proof.* Fix a monomial `T` (`|T| = D`). If `T ⊈ supp(y)`, `a^c_T` appears `0` times on both sides. If `T ⊆ supp(y)`,
`T ⊆ supp(y ⊕ e_p)` iff `p ∈ supp(y) \ T`, which occurs `|y| − D` times. Since `D` is odd, `(|y| − D) mod 2 = 1`
iff `|y|` is even. ∎

**Lemma 3 (Weight-trimmed `Answer_2`: exact answer equivalence, in-bounds addressing, and full block coverage).**
In `Answer_2` (§4.2), define prefix ORs `s_1 = q^(2)_0`, `s_k = s_{k−1} ∨ q^(2)_{k−1}` up to `k = m − 3` (`r = 1`)
or `k = m − r − 2` (`r ≥ 2`), and for `k ∈ {1, …, m − 2}` define the Part-A wires `(a_k, b_k, c_k)` by:
- for `r = 1`: `a_k = q^(2)_k ∨ ¬s_{min(k, m−3)}`, `b_k = q^(2)_k ⊕ s_{min(k, m−3)}` (`c_k` unused);
- for `r ≥ 2`: `a_k = q^(2)_k ∨ ¬s_{min(k, m−r−2)}` for `k ≤ m − r − 1` and `a_k = q^(2)_k` for `k ≥ m − r`;
  `b_k = q^(2)_k ⊕ s_k` for `k ≤ m − r − 2` and `b_k = ¬q^(2)_k` for `k ≥ m − r − 1`;
  `c_k = ¬(q^(2)_k ∧ s_k)` for `k ≤ m − r − 3` and `c_k = ¬q^(2)_k` for `k ≥ m − r − 2`.
Let `y_orig = q^(2) ⊕ 1_{φ(E_raw)}` and let `y_trim` be the even-weight vector read by `Answer_2` for `E_raw ∈ C([m − 1], r)`.
Then for every `q^(2)` (`|q^(2)| ≡ r (mod 2)`) and every `E_raw ∈ C([m − 1], r)`:
1. `off_even(y_trim) ≥ 2^(r−1)` (every Part-A read is strictly in bounds of Table 2-EVEN).
2. Either `y_trim = y_orig`, or both `|y_orig| ≤ 2r < D` and `|y_trim| ≤ 2r < D`, so **`f(y_trim) = f(y_orig)` identically for every database `x`**.
3. Every stored block of `DS_1` and `DS_2` is read on at least one valid execution, no two read nodes coincide
   statically, and the worst-case distinct block count is `B_1 = B_2 = R`.

*Proof.* First check untrimmed `y_orig`: for any `k ∈ {0, …, m − 2}`, bit `k` of `y_orig` is `q^(2)_k` if
`k, k − 1 ∉ E_raw`; `q^(2)_k ∨ ¬[k > p*]` if `k ∈ E_raw, k − 1 ∉ E_raw`; `q^(2)_k ⊕ [k > p*]` if
`k ∉ E_raw, k − 1 ∈ E_raw`; and `¬(q^(2)_k ∧ [k > p*])` if `k, k − 1 ∈ E_raw` (check directly for `k < p*`,
`k = p*`, and `k > p*`). Also `off_even(y_orig) ≥ 2^(r−1)` always: if `q^(2) ≠ 0^m` and `p* ≤ m − 1 − r`,
`y_{orig, p*} = 1`; otherwise `p* > m − 1 − r` excludes `p*` from `E = φ(E_raw)` (`|E| = r`), forcing
`min(E) ≤ m − 1 − r < p*`, where `q^(2)_{min(E)} = 0` gives `y_{orig, min(E)} = 1`.
Now verify (1)–(2) for `y_trim` vs `y_orig`:
- **Case `r = 1`:** Only `k = m − 2` uses `s_{m−3}` instead of `s_{m−2}`, so `y_trim` differs from `y_orig` only when
  `s_{m−3} = 0` and `q^(2)_{m−3} = 1` (`p* = m − 3`, `|q^(2)| ∈ {1, 3}`). Since `y_{orig, m−3} = 1` is unchanged,
  `off_even(y_trim) ≥ 2 ≥ 1`. If `|q^(2)| = 1` (`q^(2) = e_{m−3}`), both `y_orig` and `y_trim` have weight `2 < 3 = D`.
  If `|q^(2)| = 3` (`q^(2) = e_{m−3} ⊕ e_{m−2} ⊕ e_{m−1}`), `q^(2)_{m−2} = 1` leaves `a_{m−2} = 1` unchanged, and
  `b_{m−2}` is used only at `E_raw = {m − 3}`, where `y_orig = e_{m−3} ⊕ e_{m−1}` (weight 2) and
  `y_trim = e_{m−3} ⊕ e_{m−2}` (weight `2 < 3 = D`).
- **Case `r ≥ 2`:**
  - *Subcase `p* ≤ m − r − 3`:* `s_k = 1` for all `k ≥ m − r − 2`, so every trimmed wire equals its untrimmed
    counterpart identically (`y_trim = y_orig`).
  - *Subcase `p* = m − r − 2`:* `s_{m−r−2} = 0, q^(2)_{m−r−2} = 1`, and `s_k = 1` for all `k ≥ m − r − 1`, so only
    `a_{m−r−1}` (using `s_{m−r−2} = 0`) and `c_{m−r−2}` (using `¬q^(2)_{m−r−2} = 0` instead of `1`) can differ.
    - If `a_{m−r−1}` differs: `m − r − 1 ∈ E_raw, m − r − 2 ∉ E_raw`, and `q^(2)_{m−r−1} = 0`. Since
      `y_{trim, m−r−2} = y_{orig, m−r−2} = 1`, `off_even(y_trim) ≥ 2^r ≥ 2^(r−1)`. Because `q^(2)` has `q^(2)_{m−r−2} = 1`,
      `q^(2)_{m−r−1} = 0`, and at most `r` ones in `{m − r, …, m − 1}`, parity `|q^(2)| ≡ r (mod 2)` forces `|q^(2)| ≤ r`,
      so `|y_orig| ≤ 2r < D`. Flipping bit `m − r − 1` from `0` to `1` (and `y_{m−1}` to preserve even parity) can
      reach `|y_trim| = 2r + 2` only if `|q^(2)| = r`, `|y_orig| = 2r` (meaning `E = φ(E_raw)` is disjoint from
      `supp(q^(2))`), AND `y_{orig, m−1} = 0`. With `r − 1` ones in `{m − r, …, m − 1}`, `y_{orig, m−1} = 0` requires
      either `q^(2)_{m−1} = 1` and `m − 1 ∈ E` (contradicting disjointness) or `q^(2)_{m−1} = 0` and `m − 1 ∉ E` (which
      forces `q^(2)_{m−r} = 1`, contradicting disjointness since `φ(m − r − 1) = m − r ∈ E`!). Hence `|y_trim| ≤ 2r < D`.
    - If `c_{m−r−2}` differs: `m − r − 3, m − r − 2 ∈ E_raw`. Here `y_{trim, m−r−3} = a_{m−r−3} = 1`, so
      `off_even(y_trim) ≥ 2^(r+1) ≥ 2^(r−1)`. Since `p* = m − r − 2`, `|q^(2)| ≤ r + 2`; if `|q^(2)| ≤ r`, then
      `|y_orig| ≤ 2r`; if `|q^(2)| = r + 2`, then `q^(2)_{m−r−1} = 1` is hit by `φ(m − r − 2) = m − r − 1 ∈ E`, again
      giving `|y_orig| ≤ (r + 2) + r − 2 = 2r`. Changing bit `m − r − 2` from `1` to `0` cannot increase even weight
      (`|y_trim| ≤ |y_orig| ≤ 2r < D`).
  - *Subcase `p* ≥ m − r − 1`:* `q^(2)` is supported on `{m − r − 1, …, m − 1}` (size `r + 1`), so parity forces
    `|q^(2)| ≤ r` and `|y_orig| ≤ 2r < D`. In `y_trim`, coordinates `{0, …, m − r − 2}` equal `1_{E_lo}` where
    `E_lo = E_raw ∩ {0, …, m − r − 2}`, while `{m − r − 1, …, m − 1}` has only `r + 1` coordinates total, so
    `|y_trim| ≤ |E_lo| + (r + 1) ≤ 2r + 1`; by even parity, `|y_trim| ≤ 2r < D`. For in-bounds: if `E_lo ≠ ∅`,
    `y_trim` has a `1` in `{0, …, m − r − 2}`; if `E_lo = ∅`, then `E_raw = {m − r − 1, …, m − 2}`, so
    `y_{trim, m−r−1} = a_{m−r−1} = 1`. Either way `off_even(y_trim) ≥ 2^(r−1)`.
- **Proof of (3) (block coverage, no static duplicates, `B_j = R`):** On any `q^(2)` with `p* ≤ m − r − 3` (which
  holds on more than half of all queries), `y_trim = y_orig`, so all `R` reads on Server 2 are pairwise distinct
  (establishing no static duplicate reads and `B_2 = R`; on Server 1 all `R` reads are distinct on every `q^(1)`).
  For full block coverage: any odd-weight `y` is reached on Server 1 via `q^(1) = y ⊕ 1_{F_0}` (`|F_0| = r`) and on
  Server 2 Table 2-ODD via `q^(2) = y ⊕ 1_{F_1}` (`|F_1| = r − 1`). For any even-weight `y` with
  `p_0 = min(supp(y)) ≤ m − 1 − r`:
  - if `p_0 ≤ m − r − 3`, pick any `E ⊆ {p_0 + 1, …, m − 1}` (`|E| = r`) and set `q^(2) = y ⊕ 1_E`: then
    `p*(q^(2)) = p_0 ≤ m − r − 3`, so `y_trim = y_orig = y`;
  - if `p_0 = m − r − 2` (and `r ≥ 2`; for `r = 1`, `m − r − 2 = m − 3` is reached via `E_raw = {m − 2}`,
    `q^(2) = y ⊕ e_{m−1}` when `y_{m−2} = 0` or `q^(2) = e_{m−3} ⊕ e_{m−2} ⊕ e_{m−1}` when `y_{m−2} = 1` with `E_raw = {m − 3}`):
    take `E_raw = {m − r − 2, m − r, …, m − 2}` (`|E_raw| = r`), set `q^(2)_0 = … = q^(2)_{m−r−2} = 0`,
    `q^(2)_{m−r−1} = 1 ⊕ y_{m−r−1}`, `q^(2)_k = y_k ⊕ [k − 1 ∈ E_raw]` for `m − r ≤ k ≤ m − 2`, and `q^(2)_{m−1}`
    to match parity `|q^(2)| ≡ r (mod 2)`; then `y_trim = y` directly;
  - if `p_0 = m − r − 1`: take `E_raw = {m − r − 1, …, m − 2}` (`|E_raw| = r`), set `q^(2)_0 = … = q^(2)_{m−r−1} = 0`,
    `q^(2)_k = 1 ⊕ y_k` for `m − r ≤ k ≤ m − 2`, and `q^(2)_{m−1}` to match parity; then `y_trim = y` directly. ∎

**Lemma 4 (Exact recovery of `Σ_1` from Server 1's `R` blocks).** In `Σ_1 = ⊕_{E ⊆ S, |E| ≤ r} f(q^(1) ⊕ 1_E)`, every
`E` with `|E| ≡ r − 1 (mod 2)` has even `|q^(1) ⊕ 1_E|`. Applying Lemma 2 replaces `f(y)` by
`⊕_{p ∈ [m]} (q^(1)_p ⊕ [p ∈ E]) · f(q^(1) ⊕ 1_{E △ {p}})`, where every neighbor `F = E △ {p}` has `|F| ∈ {r, r − 2, …}`.
Collecting the coefficient `α_1(F)` of each Server 1 read `F`, with `π_E = [E ⊆ S]`, `β_1 = ⊕_{p ∈ S} q^(1)_p`, and
`g_p = (¬v_p) ∧ q^(1)_p`:
- `|F| = r`: `α_1(F) = (π_{F \ {a}} ∧ q^(2)_a) ⊕ ⊕_{p ∈ F \ {a}} (π_{F \ {p}} ∧ q^(1)_p)` (`a = max F`; `q^(2)_p` for `r = 1`),
- `|F| ≤ r − 2`: `α_1(F) = (π_F ∧ ((r mod 2) ⊕ β_1)) ⊕ ⊕_{p ∈ F} (π_{F \ {p}} ∧ g_p)` (`β_1` for `F = ∅`).
Hence `⊕_F α_1(F) · f(q^(1) ⊕ 1_F) = Σ_1`. ∎

**Lemma 5 (Exact recovery of `Σ_2` from Server 2's `R` blocks and weight-trimmed predicate soundness).**
For `q^(2) ≠ 0^m`, performing two Lemma-2 eliminations on `Σ_2 = ⊕_{E ⊆ S, |E| ≤ r} f(q^(2) ⊕ 1_E)`:
- **Step A (eliminate `|E| = r` with `p* ∈ E`):** For each `E' ⊆ S \ {p*}` of size `r − 1`, `y' = q^(2) ⊕ 1_{E'}` has
  odd weight and `y'_{p*} = q^(2)_{p*} = 1`. Solving `⊕_{p ∈ supp(y')} f(y' ⊕ e_p) = 0` for `p = p*` expresses
  `f(q^(2) ⊕ 1_{E' ∪ {p*}})` in terms of Part-A neighbors `E' ∪ {p}` (`p ∉ E'`, weight `q^(2)_p`) and even-weight
  neighbors `E' \ {p}` (`|E' \ {p}| = r − 2`, weight `¬q^(2)_p`). Collecting Part-A coefficients with `P_in = [p* ∈ S]`,
  `ṽ_i = v_{φ(i)}`, `q̃_{2, i} = [i ≥ p*] ∧ q^(2)_{i+1}`, `h̃_i = P_in ∧ q̃_{2, i}`, `ũ_i = ṽ_i ⊕ h̃_i`:
  `α_{2,ev}(E_raw) = (π̃_{E_raw \ {a}} ∧ ũ_a) ⊕ ⊕_{i ∈ E_raw \ {a}} (π̃_{E_raw \ {i}} ∧ h̃_i)` (`a = max E_raw`).
- **Step B (eliminate even-weight `|E| ∈ {r − 2, r − 4, …}`):** After Step A, `w_ev(E) = π_E` for `|E| ≤ r − 4`, and
  for `|E| = r − 2` (`r ≥ 2`), `w_ev(E) = π_E ∧ ¬(P_in ∧ [p* ∉ E] ∧ t_E)` where `t_E = β_1 ⊕ ⊕_{p ∈ E} q^(1)_p`
  (since `p ∈ S ⇒ ¬q^(2)_p = q^(1)_p` and `q^(2)_{p*} = 1 ⇒ ¬q^(2)_{p*} = 0`; moreover when `0 ∈ E`, observing
  `w_ev(E)` requires `v_0 = 1` and `p* ≠ 0 ⇒ q^(2)_0 = 0`, forcing `q^(1)_0 = 1`, so `t_E = ¬t_{E \ {0}}`). Pushing
  each even-weight `E` by Lemma 2 onto its odd-weight Part-B neighbors `F = E △ {p}` (`|F| ∈ {r − 1, r − 3, …}`) gives:
  - `|F| = r − 1` (`r ≥ 2`): `α_{2,od}(F) = π_F ⊕ ⊕_{p ∈ F} (w_ev(F \ {p}) ∧ q^(2)_p)` (`α_{2,od}(∅) = 1` for `r = 1`).
  - `|F| = r − 3` (`r ≥ 3`): `α_{2,od}(F) = (π_{F \ {a}} ∧ q^(1)_a) ⊕ ⊕_{p ∈ F \ {a}} (π_{F \ {p}} ∧ q^(2)_p) ⊕ ⊕_{p ∉ F} (w_ev(F ∪ {p}) ∧ ¬q^(2)_p)`
    (with `1 ⊕` for `r = 3, F = ∅`, and `q^(1)_{p_0} ⊕` for `r = 4, F = {p_0}`).
  - `|F| ≤ r − 5` (`r ≥ 5`): `α_{2,od}(F) = (π_F ∧ ((r mod 2) ⊕ β_1)) ⊕ ⊕_{p ∈ F} (π_{F \ {p}} ∧ g_p)` (`¬β_1` for `F = ∅`).

**Exact soundness of the three weight-threshold cutoffs in §4.4 (eliminating all protocol-level ODCs):**
Every Server 2 read `y` has `f(y) = 0^w` whenever `|y| < D = 2r + 1` (and for Part A even-weight reads, whenever
`|y| ≤ 2r`). Using `|q^(2)| ≡ r (mod 2)` and `|q^(2)| ≤ m − p*`:
1. *Server 2 nonzero-block threshold (`|q^(2)| ≥ r + 2 ⇒ p* ≤ m − r − 2`):* Every Part-A read satisfies
   `|y| ≤ |q^(2)| + r` (even) and every Part-B read satisfies `|y| ≤ |q^(2)| + (r − 1)` (odd). Thus `|q^(2)| ≤ r`
   forces `f(y) = 0^w` on **every** Server 2 block, so `Σ_2 = 0^w` and all Server 2 masks are multiplied by `0^w`.
   Whenever any Server 2 block is nonzero, `|q^(2)| ≥ r + 2`, forcing `p* ≤ m − r − 2`, hence `s_k = [k > p*] = 1`
   for all `k ≥ m − r − 1`. Therefore `s_k` is computed only up to `k = m − r − 2`, and for every `i ≥ m − r − 2`,
   `ṽ_i = v_{i+1}` (enabling exact reuse `π̃_A = π_{A+1}` whenever `min(A) ≥ m − r − 2`) and `q̃_{2, i} = q^(2)_{i+1}`.
2. *`P_in` threshold (`|q^(2)| ≥ r + 4 ⇒ p* ≤ k_P := m − r − 4`):* `P_in` enters Part A only through
   `h̃_i = P_in ∧ q̃_{2, i}` (requiring `q^(2)_{φ(i)} = 1`, which flips a `1`-bit of `q^(2)` to `0`, so
   `|y| ≤ |q^(2)| − 1 + (r − 1) = |q^(2)| + r − 2`, needing `|q^(2)| ≥ r + 4` for `|y| ≥ 2r + 2`), and enters Part B
   only through `w_ev(E)` (in `|F| = r − 1` multiplied by `q^(2)_p`, giving `|y| ≤ |q^(2)| − 1 + (r − 2) = |q^(2)| + r − 3`;
   in `|F| = r − 3`, giving `|y| ≤ |q^(2)| + (r − 3)`, both needing `|q^(2)| ≥ r + 4` for `|y| ≥ 2r + 1`). Note that
   for `p* ∈ {k_P + 1, k_P + 2}`, `|q^(2)| ≤ r + 2`, and keeping `q̃_{2, i} = s_{i+1} ∧ q^(2)_{i+1}` up to `i = m − r − 3`
   ensures `q̃_{2, i} = 0` for all `i < p*`, while for `i ≥ p*` with `q^(2)_{i+1} = 1`, `φ(i) = i + 1` flips a `1`-bit
   to `0`, giving `|y| ≤ 2r < D`. Hence `P_in` is never observed on any nonzero block when `p* > k_P`, so computing
   `e_k = q^(2)_k ∧ ¬s_k` only for `1 ≤ k ≤ k_P − 1` and terminating `P_in` with `¬s_{k_P} ∧ v_{k_P}` (note
   `m ≥ 4r + 2 ⇒ k_P ≥ 3r − 2 ≥ 1`) preserves exact protocol output on every execution.
3. *`d_E` (`[p* ∉ E]`) threshold for `r ≥ 3` (`|q^(2)| ≥ r + 6 ⇒ p* ≤ k_D := m − r − 6`):* For `k ∈ E` (`|E| = r − 2`),
   `e_k = 1` forces `p* = k` and `q^(2)_k = 1`. In `|F| = r − 3`, `w_ev(F ∪ {p}) ∧ ¬q^(2)_p` vanishes if `p = k` (as
   `¬q^(2)_k = 0`) and has `k ∈ F` if `p ≠ k`, flipping `q^(2)_k = 1` to `0`, so `|y| ≤ |q^(2)| − 1 + (r − 4) = |q^(2)| + r − 5`.
   In `|F| = r − 1`, `w_ev(F \ {p}) ∧ q^(2)_p` has BOTH `k ∈ F` and `p ∈ F` (`p ≠ k`) with `q^(2)_k = q^(2)_p = 1`,
   again giving `|y| ≤ |q^(2)| − 2 + (r − 3) = |q^(2)| + r − 5`. Both require `|q^(2)| ≥ r + 6` for `|y| ≥ 2r + 1`,
   forcing `p* ≤ k_D = m − r − 6` (`k_D ≥ 3r − 4 ≥ 5` for `r ≥ 3`). Hence `[p* ∉ E]` only tests `p ∈ E` with `p ≤ k_D`
   (using already-built `e_0, …, e_{k_D}`, since `k_D = k_P − 2 < k_P`).

Therefore `Reconstruct` outputs `Σ_1 ⊕ Σ_2 = a^c_S = x_i` on every database, index, and coin string (`ε_c = 0`). ∎

---

## 3. Privacy (Perfect, `ε_p = 0`)

Each server `j` holds a deterministic function `DS_j` of `x` and uses no coins, so its view is determined by `q_j`.
`q_1 = z_tail` is uniform on `{0, 1}^{m−1}`, independent of `i`, and for every fixed `v`, `q_2 = z_tail ⊕ v_tail` is
likewise uniform on `{0, 1}^{m−1}`, independent of `i`. Privacy is perfect (`ε_p = 0`). ∎

---

## 4. Circuits and Exact Gate Counts

Every gate is a Boolean function of at most two input bits (cost 1); wires, fan-out, and constants are free (rules §3).

### 4.1 Preprocessing: `G_P,1 = w · Z_1(m, D)` and `G_P,2 = w · Z(m, D)`

Per copy, run the subset zeta transform from `F(y) = a_y` (`|y| = D`) and `F(y) = 0` (`|y| ≠ D`): for `p = 0, …, m − 1`
and every `y` with `y_p = 1`, replace `F(y)` by `F(y) ⊕ F(y ⊕ e_p)` (charged iff both inputs are non-constant:
upper weight `t = |y ∩ {p, …, m − 1}| ∈ [1, D]` and lower weight `a = |y ∩ [p]| ≥ D − t + 1`). All `Z(m, D)` gates
have distinct input pairs.
- **Server 2 (`G_P,2 = w · Z(m, D)`):** every omitted Table 2-EVEN block has `|y| ≤ r < D` (constant `0`, `0` gates),
  so all `Z(m, D)` gates feed stored bits of `DS_2`.
- **Server 1 (`G_P,1 = w · Z_1(m, D)`):** only odd-weight outputs are stored. A gate at step `p` for `y` (`y_p = 1`)
  feeds some odd-weight output iff `|y|` is odd or some `q > p` has `y_q = 0`. Pruning the dead gates
  (`y_{p+1} = … = y_{m−1} = 1`, `p ≥ m − D`, `a ≥ D − (m − p) + 1`, `a + (m − p)` even) leaves `Z_1(m, D)` gates
  per copy (`w · Z_1(m, D)` total).

### 4.2 Answer Circuits: `G_A,1 = m − 1` and `G_A,2 = 4m − 10` (`r = 1`) or `6m − 4r − 12` (`r ≥ 2`)

- **Server 1 (`Answer_1`):** Compute `¬q^(1)_j` for `j = 1, …, m − 1` (`m − 1` NOT gates, feeding only read addresses).
  Each of the `R` read nodes addresses `DS_1` at base `0`. Total: `G_A,1 = m − 1`.
- **Server 2 (`Answer_2`):** From `q_2 = (q^(2)_1, …, q^(2)_{m−1})`:
  1. `q^(2)_0 = (r mod 2) ⊕ q^(2)_1 ⊕ … ⊕ q^(2)_{m−1}`: `m − 2` gates (1 XNOR/XOR + `m − 3` XORs).
  2. `nq_j = ¬q^(2)_j` for `j = 1, …, m − 1` (needed iff `r ≥ 2`): `m − 1` NOT gates (`0` if `r = 1`).
  3. Prefix ORs `s_1 = q^(2)_0`, `s_k = s_{k−1} ∨ q^(2)_{k−1}` for `k = 2, …, s_top` where `s_top = m − 3` (`r = 1`)
     or `s_top = m − r − 2` (`r ≥ 2`): `m − 4` gates (`r = 1`) or `m − r − 3` gates (`r ≥ 2`).
  4. Weight-trimmed Part-A wires (Lemma 3):
     - `r = 1`: `a_k` (`1 ≤ k ≤ m − 2`, `m − 2` gates) and `b_k` (`1 ≤ k ≤ m − 2`, `m − 2` gates), using `s_{m−3}` at
       `k = m − 2`. Total: `(m − 2) + (m − 4) + (m − 2) + (m − 2) = 4m − 10`.
     - `r ≥ 2`: `a_k` for `1 ≤ k ≤ m − r − 1` (`m − r − 1` gates, using `s_{m−r−2}` at `k = m − r − 1`; `q^(2)_k` for
       `k ≥ m − r`); `b_k` for `1 ≤ k ≤ m − r − 2` (`m − r − 2` gates; `nq_k` for `k ≥ m − r − 1`); `c_k` for
       `1 ≤ k ≤ m − r − 3` (`m − r − 3` gates; `nq_k` for `k ≥ m − r − 2`).
       Total: `(m − 2) + (m − 1) + (m − r − 3) + (m − r − 1) + (m − r − 2) + (m − r − 3) = 6m − 4r − 12`.
  Every Part-A read node uses base `2^(m−1) − 2^(r−1)` and every Part-B read node uses base `0` (zero gates per read node).

### 4.3 Query Circuit (`G_Q = Q(m, D)`) and Self-Contained Whole-Range Unranking Proof

`build_query(m, D)` takes the rank `s` (`b = ⌈log₂ C(m, D)⌉` wires) and the `m − 1` fair coins `z_tail = (z_1, …, z_{m−1})`,
computes `v = 1_S` via `build_unrank(c, s, m, D)`, and outputs `q_2 = (z_1 ⊕ v_1, …, z_{m−1} ⊕ v_{m−1})` (`m − 1`
XOR/XNOR gates, absorbing any negated literal `v_j` into XNOR; `q_1 = z_tail` is pure wiring).

**Uniform structural unranking construction (`build_unrank`):** Maintain physical state flags `τ_1, …, τ_D` for the
non-zero remaining counts `t ∈ {1, …, D}` (initially `τ_D = 1`; the absorbing state `t = 0` emits no gate and is tracked
only at compile time) and a residual bus `s` on `b` wires, keeping all internal wires as signed literals `(wire, polarity)`
so every internal negation is absorbed into its consuming two-input gate. At compile time, maintain for each reachable
true remaining count `t* ∈ {0, 1, …, D}`:
- a union `I_{t*}` of closed integer intervals (merged by `merge_iv_c`, collapsing to the enclosing hull
  `[(res[0][0], res[-1][1])]` whenever `len(res) > IV_CAP = 8`; block splits by `split_blocks_c` over `width`-bit
  blocks collapse soundly to `[(k ≪ width, ((ke + 1) ≪ width) − 1)]` whenever `ke − k > BLOCK_CAP = 4`),
- a set `P_{t*}` of bit indices `j` where a Rule-4b shift `+2^j` may currently be pending, and
- an optional flag `msb_only[t*] = (w_{t*} − 1, C(p, t*))` when `t*` was entered solely via a 1-step Rule-4b shift
  placing `[r* ≥ C(p, t*)]` directly on `s_{w_{t*} − 1}`.

At each step `p = m − 1` down to `0`, execute the five uniform rules:
1. **Bus trim:** Truncate `s` to `b_p = ⌈log₂ max_{t ∈ T} C(p + 1, t)⌉` wires (`0` if max is `1`) and reduce each
   `I_{t*}` (`t* ∈ {0} ∪ T`) modulo `2^{b_p}`.
2. **Comparison & Rule 3 (cap-prefix carry folding):** For each active `t ∈ T` (`t ≥ 1`): if `C(p, t) = 0`, set
   `ι_t = τ_t`; if `C(p, t) ≥ C(p + 1, t)`, skip `t`. Otherwise let `w_t = min(b_p, ⌈log₂ C(p + 1, t)⌉)`,
   `r_t = ⌈log₂ C(p, t − 1)⌉` (`0` if `C(p, t − 1) ≤ 1`), and `neg = 2^{w_t + 1} − C(p, t)` with bits `k_j`. Form the
   carry chain `c_0 = 0`, `c_{j+1} = s_j ∨ c_j` (`k_j = 1`) or `s_j ∧ c_j` (`k_j = 0`): for `j ≥ r_t`, if
   `msb_only[t] = (w_t − 1, C(p, t))`, skip all carry gates for `j ≥ r_t` and set `c_{w_t} = s_{w_t − 1}`; otherwise
   if `P_t = ∅`, `k_j = 1`, bit `j` of `C(p, t)` is `0`, and `(C(p, t) & ¬(2^{j+1} − 1)) | 2^j ≥ C(p + 1, t)`, omit
   the OR gate (`c_{j+1} = c_j`) and record bit `j` in `M_skip`.
3. **Rule 5 (sound guard omission & `p ≤ 4` stay folding):** Set `ι_t = c_{w_t}` iff for every other `t' ∈ dom(I) \ {t}`
   either (a) `max_{x ∈ I_{t'} mod 2^{w_t}} (x & ¬M_skip) < C(p, t)` (or `max(I_{t'} mod 2^{w_t}) < 2^{w_t − 1}` under
   `msb_only[t]`), or (b) `t = 1, t' ≥ 1` and either `C(p, t') = 0` or (`C(p, t') ≤ C(p, 1)` and `w_{t'} ≥ w_1`);
   otherwise `ι_t = τ_t ∧ c_{w_t}`. Emit `v_p = ∨_{t ∈ T} ι_t`. Update each reachable `t ∈ {1, …, D}` by
   `τ'_t = stay_t ∨ ι_{t+1}` with `stay_t = τ_t ∧ ¬ι_t`, except when `t = 1, 0 ∉ dom(I), p ≤ 4` (which, as `D ≥ 3`
   is odd and `m ≥ 2D`, holds iff `(m, D) ∈ {(6, 3), (7, 3)}` at `p = m − D`): set `stay_1 = ¬ι_1`, mark
   `r5b_fired = True`, omit `∨ ι_2` if `ι_1` was guarded, and omit `∨ ι_2` at `p = 1` when `r5b_fired`.
4. **Rules 1, 2, and 4 (carry-delta residual update):** Truncate `s` to `b_{p−1} = ⌈log₂ max_{t ∈ T'} C(p, t)⌉`.
   Skip `t = 1` (Rule 1), and for each `t ≥ 2` update only bits `j < min(b_{p−1}, w_t, r_t)` (Rule 2): normally
   `s_j ← s_j ⊕ (ι_t ∧ (c_j ⊕ k_j))`. Rule 4b is eligible at `(p, t, j)` iff every `j_1 ∈ P_t` satisfies
   `(j_1 ≥ r_t ∧ j < j_1)` or `(j_1 = j ∧ k_j = 1)`, `c_j ≠ 0`, `low = C(p, t) mod 2^j > 0`, and
   `s_min = (C(p, t) & ¬(2^j − 1)) + 2^j` satisfies `s_min + 2^j ≥ C(p + 1, t)` (forcing `j = r_t − 1`, hence
   `|P_t| ≤ 1` structurally). Setting `y_min = s_min − C(p, t)` and `y_max = min(C(p + 1, t) − 1, s_min + low − 1) − C(p, t)`,
   if `y_max < 2^j` and at every step `k = 1, 2, …` along `(p − k, t − k)` (updating `y_min, y_max` by `−C(p − k, t − k)`)
   we have `y_min ≥ C(p − k, t − k)` and `y_max < 2^j` until `t − k = 1` or `⌈log₂ C(p − k, t − k − 1)⌉ ≤ j`, fold
   `ι_t ∧ (c_j ⊕ k_j)` to `ι_t` (`k_j = 0`, 1 gate) or `0` (`k_j = 1`, 0 gates).

**Whole-range correctness theorem for `build_unrank` (all odd `D`, `3 ≤ D ≤ m/2`).**
For any valid rank `s_0 ∈ [0, C(m, D))` naming `S ⊆ [m]`, let `(t*, r*)` be the exact greedy state at the start of
step `p`: `t* = |S ∩ {0, …, p}|` and `r* = Σ_{u=1..t*} C(c_u, u) ∈ [0, C(p + 1, t*))`, and `s_bus = int(s[:b_p])`.
By downward induction on `p = m − 1, …, 0`, every valid input satisfies:
- **(I1)** For all `t ≥ 2` in `T`, `τ_t = [t* = t]`. For `1 ∈ T`: if `r5b_fired = False`, `τ_1 = [t* = 1]`; if
  `r5b_fired = True` (only `(m, D) ∈ {(6, 3), (7, 3)}` at `p ≤ 3`), `τ_1 = 1` on `t* = 1`, `τ_1 = 0` on `t* = 0`, and
  `τ_1 = 1` whenever `t* ≥ 2` and `r* < p`.
- **(I2)** If `t* ≥ 1`, `s_bus mod 2^{w_{t*}} = r* + δ` where either `δ = 0`, or `δ = 2^j` with `j ∈ P_{t*}`,
  `j < w_{t*}`, and `(p, t*, r*, j)` satisfies the forced-take chain (`C(p − k, t* − k) ≤ r*_k < 2^j` until `t* − k = 1`
  or `r_{t*−k} ≤ j`). If `msb_only[t*] = (w_{t*} − 1, C(p, t*))`, then `s_{w_{t*}−1} = [r* ≥ C(p, t*)]`.
- **(I3)** `t* ∈ dom(I)` and `s_bus ∈ I_{t*}`.

*Proof of induction.*
- *Base (`p = m − 1`):* `t* = D`, `r* = s_0 ∈ [0, C(m, D))`, `τ_D = 1`, `s_bus = s_0 ∈ I_D`, `δ = 0`, `P_D = ∅`,
  `r5b_fired = False`. Thus (I1)–(I3) hold.
- *Step `p` comparisons & guard omission:* When `t* ≥ 1`, `c_{w_{t*}} = [r* ≥ C(p, t*)]`: immediate under `msb_only[t*]`;
  if `δ = 0`, `r* < C(p + 1, t*)` forces every Rule-3 skipped bit `j ≥ r_{t*}` to be `0` on the boundary prefix above
  `j`; if `δ = 2^j` (`P_{t*} ≠ ∅`), Rule 3 is disabled (`M_skip = 0`) and (I2) gives `C(p, t*) ≤ r* < 2^j`, so
  `r* + 2^j ≥ C(p, t*)` (`c_{w_{t*}} = 1`) and bits `< j` (and hence carries `c_0, …, c_{j−1}`) are identical to `r*`.
  For any active `t ≠ t*`, (I3) gives `s_bus ∈ I_{t*}`: clause (a) forces `c_{w_t} = 0`, hence `ι_t = 0`; clause (b)
  (`t = 1, t* ≥ 1`) ensures `c_{w_1} = 1 ⇒ s_bus mod 2^{w_{t*}} ≥ s_bus mod 2^{w_1} ≥ C(p, 1) ≥ C(p, t*) ⇒ ι_{t*} = 1`
  (so `v_p = 1` already, Rule 1 prevents `t = 1` from altering `s`, and `stay_1 = 0` when `τ_1 = 0`; when `r5b_fired`,
  `p ≤ 3` has `C(p, t') ≤ C(p, 1)` for all `t' ≥ 2`, so `ι_1 = 1` on `t* ≥ 2` implies `ι_{t*} = 1`). Thus
  `v_p = [t* ≥ 1 ∧ r* ≥ C(p, t*)] = [p ∈ S]`, and `ι_t = [t* = t ∧ r* ≥ C(p, t)]` is exact for all `t ≥ 2`.
- *Preservation to `p − 1`:*
  - *(I1):* Exact `ι_t` (`t ≥ 2`) preserves `τ'_t = [t*' = t]` for all `t ≥ 2`. For `t = 1`: outside `r5b_fired`,
    `τ'_1 = [t*' = 1]` directly. When Rule 5b fires (`(m, D) ∈ {(6, 3), (7, 3)}` at `p = m − D`), `stay_1 = ¬ι_1` gives
    `τ'_1 = 1` on `t*' = 1` and `0` on `t*' = 0`; on `t*' ≥ 2`, if `ι_1` is guarded (`(7, 3)` at `p = 4`), `t* ≥ 2 ⇒ ι_1 = 0 ⇒ stay_1 = 1`
    (making `∨ ι_2` redundant); if `ι_1` is unguarded (`(6, 3)` at `p = 3`), `r*' < 2` implies `r* < 3 = C(3, 1)` (`δ = 0`),
    giving `ι_1 = 0` and `τ'_1 = 1`. At subsequent `p ≤ 3` with `r5b_fired`, any `t*' ≥ 2` with `r*' < p − 1` came from
    `t* ≥ 2` with `r* < p`, so by (I1) `τ_1 = 1` and `s_bus mod 2^{w_1} = r* < p` gives `ι_1 = 0`, hence `τ'_1 = 1`;
    at `p = 1`, `t* = 2 ⇒ r* = 0 < 1 = p ⇒ τ_1 = 1` and `s_bus[0] = 0 ⇒ ι_1 = 0 ⇒ stay_1 = 1`, making `∨ ι_2` redundant.
  - *(I2):* Only `ι_{t*}` (`t* ≥ 2`) can fire among `t ≥ 2`, leaving `s` unchanged on `t* ≤ 1` or non-takes (`δ = 0`).
    On a take (`t* ≥ 2`), bits `j < r_{t*}` receive `((r* + δ) − C(p, t*)) mod 2^{r_{t*}}` plus `+2^j` if Rule 4b folds
    bit `j` on `c_j = 0`; any shift bit `≥ r_{t*}` is dropped by the `r_{t*}`-bit window, any shift `< r_{t*}` enters
    `P'_{t*−1}` and continues its verified forced-take chain, and if `t*' = t* − 1` is entered exclusively via
    `j = r_{t*} − 1` with `P_{t*} = ∅` and `s_min − C(p, t*) = C(p − 1, t*')`, `s'_{r_{t*}−1} = [r*' ≥ C(p − 1, t*')]`
    establishes `msb_only[t*']`.
  - *(I3):* Every true transition into `t*'` is soundly mapped into `I'_{t*'}` (including `+2^{sj}` for `sj ∈ P'_{t*'}`),
    and the hull collapses in `split_blocks_c` (`ke − k > 4`) and `merge_iv_c` (`len(res) > 8`) are monotone
    over-approximations, preserving `s'_bus ∈ I'_{t*'}` after reducing mod `2^{b_{p−1}}`. ∎

`Q(m, D)` is the exact number of gates of `build_query(m, D)` reachable from `(v, q_2)` (deterministic procedure-defined
count, rules §3, §8). Exact `Q(m, D)` for all 31 listed points:

| `(m, D)` | `Q(m, D)` | `(m, D)` | `Q(m, D)` | `(m, D)` | `Q(m, D)` | `(m, D)` | `Q(m, D)` |
|---|---:|---|---:|---|---:|---|---:|
| (16, 5) | 765 | (20, 7) | 1,596 | (23, 5) | 1,485 | (23, 9) | 2,669 |
| (27, 11) | 4,379 | (29, 5) | 2,219 | (29, 7) | 3,448 | (32, 13) | 7,560 |
| (33, 9) | 6,050 | (35, 15) | 10,003 | (36, 9) | 7,199 | (36, 15) | 10,864 |
| (40, 17) | 15,183 | (41, 11) | 11,519 | (41, 17) | 16,196 | (43, 13) | 15,056 |
| (45, 19) | 21,702 | (46, 13) | 17,294 | (51, 15) | 24,724 | (52, 23) | 33,921 |
| (53, 17) | 30,429 | (53, 23) | 35,805 | (56, 17) | 34,444 | (56, 25) | 42,491 |
| (60, 19) | 44,372 | (61, 27) | 55,310 | (64, 21) | 55,916 | (65, 29) | 67,347 |
| (66, 21) | 59,930 | (70, 23) | 73,454 | (74, 25) | 89,084 |  |  |

### 4.4 Reconstruction Circuit: `G_R = G_pred(m, D) + w · (4R − 1 − 1[r = 1]) + 3 · (w − 1)`

**Part I — Weight-trimmed predicate subcircuit (`G_pred(m, D)` gates).** From client state `(v, z_tail, q_2)`, with
`k_P = m − r − 4 ≥ 1` and (for `r ≥ 3`) `k_D = m − r − 6 ≥ 5`:
1. `q^(1)_0 = ((r + 1) mod 2) ⊕ z_1 ⊕ … ⊕ z_{m−1}` (`m − 2` gates); `q^(2)_0 = q^(1)_0 ⊕ v_0` (`1` gate).
2. Prefix ORs `s_1 = q^(2)_0`, `s_k = s_{k−1} ∨ q^(2)_{k−1}` for `k = 2, …, m − r − 2` (`m − r − 3` gates).
3. Pivot indicators `e_0 = q^(2)_0`, `e_k = q^(2)_k ∧ ¬s_k` (`table 0b0100`) for `1 ≤ k ≤ k_P − 1` (`k_P − 1` gates),
   and `P_in = (q^(2)_0 ∧ v_0) ∨ ∨_{k=1..k_P−1} (e_k ∧ v_k) ∨ (¬s_{k_P} ∧ v_{k_P})` (`2 k_P + 1` gates).
4. Shared `β_1, π_E, g_p`: for `r ≥ 2`, `β_1 = ⊕_{p=0..m−1} (v_p ∧ q^(1)_p)` (`2m − 1` gates) and
   `π_E = π_{E \ {max E}} ∧ v_{max E}` for `2 ≤ |E| ≤ r − 1` (`Σ_{s=2..r−1} C(m, s)` gates); for `r ≥ 3`,
   `g_p = (¬v_p) ∧ q^(1)_p` (`m` gates).
5. Server 1 masks `α_1(F)` (`|F| ∈ {r, r − 2, …}`): `0` gates for `r = 1` (`α_1({p}) = q^(2)_p`); for `r ≥ 2`,
   `(2r − 1) C(m, r)` gates for `|F| = r`, `0` for `F = ∅` (`β_1`), `2m` for `|F| = 1`, and `(2s + 1) C(m, s)` for
   each `s ∈ {r − 2, r − 4, …}` with `s ≥ 2`.
6. Server 2 Part A masks `α_{2,ev}(E_raw)`:
   - `ṽ_i = MUX(s_{i+1}, v_i, v_{i+1})` for `0 ≤ i ≤ m − r − 3` (`3(m − r − 2)` gates), and `ṽ_i = v_{i+1}` (`0` gates)
     for `i ≥ m − r − 2`.
   - `q̃_{2, i} = s_{i+1} ∧ q^(2)_{i+1}` for `0 ≤ i ≤ m − r − 3` (`m − r − 2` gates), and `q̃_{2, i} = q^(2)_{i+1}`
     (`0` gates) for `i ≥ m − r − 2`.
   - `h̃_i = P_in ∧ q̃_{2, i}` (`m − 1` gates); `ũ_i = ṽ_i ⊕ h̃_i` only for `r − 1 ≤ i ≤ m − 2` (`m − r` gates).
   - For `r ≥ 2`, extendable `π̃_A` (`2 ≤ s ≤ r − 1`, `A ⊆ {0, …, (m − 2) − (r − 1 − s)}`): whenever `min(A) ≥ m − r − 2`,
     every `i ∈ A` has `ṽ_i = v_{i+1}`, so `π̃_A = π_{A+1}` is reused directly from Step 4 (`0` gates; there are
     `C(s + 2, s)` such subsets for each `s`), costing `Σ_{s=2..r−1} (C(m − 1 − (r − 1 − s), s) − C(s + 2, s))` gates;
     plus `(2r − 1) C(m − 1, r)` gates for `α_{2,ev}(E_raw)` (`0` for `r = 1`).
7. Server 2 Part B masks `α_{2,od}(F)`:
   - `r = 1`: `α_{2,od}(∅) = 1` (`0` gates).
   - `r = 2`: `w_ev(∅) = ¬(P_in ∧ β_1)` (`1` gate); `α_{2,od}({p}) = v_p ⊕ (w_ev(∅) ∧ q^(2)_p)` (`2m` gates).
   - `r ≥ 3`: extendable `t_E` on `{1, …, m − 1}` (`Σ_{s=1..r−2} C((m − 1) − max(0, r − 3 − s), s)` XORs; `0 ∈ E`
     reuses `t_{E \ {0}}` with polarity absorbed into `dt`); `d_E` on all `1 ≤ |E_d| ≤ r − 2` subsets of `{0, …, k_D}`
     (every such subset extends to an `(r − 2)`-subset of `[m]` since `|{k_D + 1, …, m − 1}| = r + 5 > r − 2`, giving
     `Σ_{s=1..r−2} C(m − r − 5, s)` gates); `w_ev(E)` for `|E| = r − 2` (`2 C(m, r − 2)` gates); `|F| = r − 1`
     (`(2r − 2) C(m, r − 1)` gates); `|F| = r − 3` (`2m − 1` if `r = 3`, `2(m − 1)m` if `r = 4`, `(2m − 1) C(m, r − 3)`
     if `r ≥ 5`); `|F| ≤ r − 5` (`0` for `F = ∅` via absorbed `¬β_1`, `2m` for `|F| = 1`, `(2s + 1) C(m, s)` for `s ≥ 2`).

**Part II — Block masking, accumulation, and selection:** `w · (4R − 1)` gates for `r ≥ 2` (absorbing `¬β_1` for
`F = ∅` on odd `r ≥ 5` directly into `(¬β_1) ∧ b_j`, `table 0b0010`), or `w · (4R − 2)` for `r = 1` (unmasked `F = ∅`),
plus `3(w − 1)` gates for the `w`-to-1 multiplexer tree selecting bit `c`.

---

## 5. No-Padding Verification (Rules §5, Kinds 1–5)

1. **Kind 1 (unused stored bits):** Lemma 3.3 proves 100% of stored blocks of `DS_1` (`2^(m−1)`) and `DS_2`
   (`2^m − 2^(r−1)`) are read on valid executions, and every bit of every read block feeds an answer output wire.
2. **Kind 2 (ignored/duplicate message bits):** `q_1` and `q_2` are `m − 1` independent uniform bits, all used; all `R`
   answer blocks per server are distinct on high-weight queries (so no two answer bits are statically equal) and every
   block feeds `Reconstruct`.
3. **Kind 3 (removable gates/reads):**
   - `Preprocess_1/2` have zero dead gates (`Z_1`, `Z` verified against built zeta circuits).
   - `Query` has zero dead gates, zero absorbable NOTs, and zero single-gate `{0, 1, a, ¬a, b, ¬b}` ODCs across all
     exhaustive small cases (`checkers/odc_scan.py`).
   - `Answer_1` has `m − 1` NOT gates feeding read addresses only (each needed on high-weight `q^(1)`).
   - `Answer_2` has zero dead gates, zero absorbable NOTs, and **zero protocol-level single-gate ODCs** (even under
     `f(y) = 0` for `|y| < D`), verified exhaustively over all `2^(m−1)` inputs on `(6, 3)`, `(8, 3)`, `(10, 5)`,
     `(12, 5)`, and `(14, 7)`.
   - `Reconstruct` has zero dead gates, zero absorbable NOTs, and **zero true-protocol-output single-gate ODCs**
     (even accounting for both `f(y) = 0` for `|y| < D` and multi-block Euler cancellations), verified exhaustively
     on `(6, 3)` and `(8, 3)` and across boundary-targeted + random sweeps on `(10, 5)` and `(14, 7)`.
4. **Kind 4 (static duplicate reads):** On every query with `p* ≤ m − r − 3` (and every `q^(1)` on Server 1), all `R`
   read addresses are pairwise distinct, so no two read nodes coincide statically.
5. **Kind 5 (error-only subcircuits):** `ε_c = ε_p = 0`.

---

## 6. Native Points and Verification Script (`costs.py`)

`costs.py` emits 37 `(m, D)` native points: the 31 points of `b526bf6e` plus 6 new ones. At `n = 10^21` it nominates the
three direct sums of Part C (`NOMINATED_DIRECT_SUMS[21]`, printed in the `direct_sums` field of mode `size`).
`costs.small_case_test()` verifies: (1) exhaustive correctness of `build_query` on all 10 `SMALL_CASES` (`993M+` wire
checks), mechanical verification of `(I1)–(I3)`, and 100% branch coverage over all 37 `PARAMS`; (2) exact built-circuit
gate counts of `Preprocess_1/2`, `Answer_2` (plus full block coverage, in-bounds addressing, and `B_j = R`), and
`Reconstruct` predicates across `r = 1, 2, 3, 4, 5` (including `(18, 9)` and `(22, 11)` within the valid theorem range);
and (3) exact end-to-end recovery across all `2^{C(m, D)}` databases via linearity on `(6, 3)`, `(7, 3)`, `(8, 3)`,
`(10, 5)`, and `(14, 7)`.

---

## 7. Relation to Published Work

- **Prior work.** Builds on Henzinger and Ragavan, *Two-Server Private Information Retrieval in Sublinear Time and
  Quasilinear Space* (EUROCRYPT 2026; ePrint 2025/2008, Construction 3.1 / Theorem 3.8) and the challenge's starter
  `fd-table-4KiB` formulation.
- **What is new here.** (1) Euler's homogeneous identity over `F_2` with fixed-parity masking `|z| ≡ r + 1 (mod 2)`
  (`m − 1` coins and `(m − 1)`-bit queries); (2) Server 1's odd-weight half-table (`S_1 = w · 2^(m−1)`) with
  dead-gate-pruned zeta transform `Z_1(m, D)`; (3) Server 2's weight-trimmed pivot-`p*` elimination (`G_A,2 = 4m − 10`
  or `6m − 4r − 12`, trimmed Table 2-EVEN `S_2 = w · (2^m − 2^(r−1))`); and (4) the weight-trimmed, protocol-level
  ODC-irredundant reconstruction circuit `G_pred(m, D)` with exact tail `π̃` reuse, cutting `W` and `C` by **13.39%**,
  `L` by **13.37%**, and strictly lowering `S` and `P` at `n = 10^17`.
- **This port (`n = 10^21`).** The direct sums of Part C give `W = 4,768,382,780,769,894` (−21% vs the starter),
  plus `W` records within `S ≤ 64n` and within `S ≤ 16n`.

---

# Part C: Nominated direct sums at `n = 10^{21}`

`costs.nominated_direct_sums(21)` (also printed as `direct_sums` by `{"mode": "size", "k": 21}`) nominates three
automatic direct sums `(X, a, Y, b)` (rules §5.3). All their component points are listed native points of this
theorem.

**Native points used** (exact values from §0 and `costs.point`; `U_j = C_a,j = w·R_j` on both servers):

| id | `n_0` | `S_1` | `S_2` | `R_j = B_j` | `G_A,1` | `G_A,2` | `G_P,1` | `G_P,2` | `C_q,j` | `G_Q` | `G_R` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `m62D17` | 24,236,278,401,730,805,760 | 75,557,863,725,914,323,419,136 | 151,115,727,451,828,642,643,968 | 3,443,132,801 | 61 | 328 | 2,492,774,912,118,476,011,372,544 | 2,568,328,860,649,254,692,487,168 | 61 | 42,725 | 451,402,930,199,515 |
| `m63D21` | 905,033,659,264,631,930,880 | 151,115,727,451,828,646,838,272 | 302,231,454,903,657,276,899,328 | 131,746,962,838 | 62 | 326 | 6,160,626,883,138,504,473,640,960 | 6,311,504,073,362,381,658,390,528 | 62 | 53,904 | 17,273,435,043,092,847 |
| `m57D21` | 69,873,816,984,922,030,080 | 2,361,183,241,434,822,606,848 | 4,722,366,482,869,628,436,480 | 44,872,116,214 | 56 | 290 | 93,723,983,258,904,259,624,960 | 96,058,907,376,394,404,298,752 | 56 | 42,253 | 5,883,220,543,871,362 |
| `m60D23` | 766,290,572,767,022,284,800 | 18,889,465,931,478,580,854,784 | 37,778,931,862,957,128,155,136 | 357,874,970,672 | 59 | 304 | 810,198,834,102,890,324,492,288 | 828,745,046,152,748,909,395,968 | 59 | 50,556 | 46,922,776,105,987,473 |
| `m55D21` | 27,581,769,862,469,222,400 | 590,295,810,358,705,651,712 | 1,180,591,620,717,394,526,208 | 30,495,547,996 | 54 | 278 | 22,915,007,765,495,902,044,160 | 23,493,431,393,697,932,771,328 | 54 | 38,531 | 3,998,298,511,075,055 |
| `m57D25` | 325,368,947,786,310,844,416 | 2,361,183,241,434,822,606,848 | 4,722,366,482,869,578,104,832 | 752,157,638,794 | 56 | 282 | 90,759,943,901,681,494,294,528 | 92,851,001,167,992,579,686,400 | 56 | 44,661 | 98,622,486,987,576,389 |

**Sums.** Server `j` of a sum has these costs:
- `S_j = a·S̄_X,j + (b − 1)·S̄_Y,j + S_Y,j`, where `S̄` is `S` rounded up to a multiple of `w`;
  all `S` here are multiples of `w`;
- `W_j = w·(a·R_X + b·R_Y) + a·G_A,X,j + b·G_A,Y,j`.

The scores are then:
- `W = max_j W_j` and `S = max_j S_j`;
- `C = max_j (C_q,X,j + C_q,Y,j + a·C_a,X,j + b·C_a,Y,j)`;
- `P = max_j (S_j + a·G_P,X,j + b·G_P,Y,j)`.

| # | `(X, a, Y, b)` | budget | `a·n_X + b·n_Y ≥ 10^21` | per-server storage | per-server work | exact scores |
|---|---|---|---:|---|---|---|
| 1 | `(m62D17, 4, m63D21, 1)` | `S ≤ 10^24` (cap; **headline**, regime `W`) | 1,001,978,772,871,555,153,920 | S_1 = 453,347,182,355,485,940,514,816; S_2 = 906,694,364,710,971,847,475,200 | W_1 = 4,768,382,780,768,562; W_2 = 4,768,382,780,769,894 | **W = 4,768,382,780,769,894**, S = 906,694,364,710,971,847,475,200, C = 4,768,382,780,768,379, P = 17,491,513,880,670,372,275,814,400 |
| 2 | `(m57D21, 4, m60D23, 1)` | `S ≤ 64n` | 1,045,785,840,706,710,405,120 | S_1 = 28,334,198,897,217,871,282,176; S_2 = 56,668,397,794,435,641,901,056 | W_1 = 17,608,325,055,381,787; W_2 = 17,608,325,055,382,968 | **W = 17,608,325,055,382,968**, S = 56,668,397,794,435,641,901,056, C = 17,608,325,055,381,619, P = 1,269,649,073,452,762,168,492,032 |
| 3 | `(m55D21, 1, m57D25, 3)` | `S ≤ 16n` | 1,003,688,613,221,401,755,648 | S_1 = 7,673,845,534,663,173,472,256; S_2 = 15,347,691,069,326,128,840,704 | W_1 = 74,939,382,640,738,526; W_2 = 74,939,382,640,739,428 | **W = 74,939,382,640,739,428**, S = 15,347,691,069,326,128,840,704, C = 74,939,382,640,738,414, P = 317,394,125,967,001,800,671,232 |

**Client work.** `L = G_Q,X + G_Q,Y + D(n, n_X) + E(n, a·n_X) + D(n, n_Y) + Sel(X, a) + Sel(Y, b) + 3`, where:
- `D` and `E` are the reference circuits of `checkers/reference_circuits.py`;
- `Sel(P, 1) = G_R`;
- for `k ≥ 2`, `Sel(P, k) = min(G_R + 3(k − 1)(C_a,1 + C_a,2), k·G_R + 3(k − 1))`.

| # | `G_Q,X + G_Q,Y` | `D(n, n_X)` | `E(n, a·n_X)` | `D(n, n_Y)` | `Sel(X, a)` | `Sel(Y, b)` | `L` |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 42,725 + 53,904 | 870 | 103 | 161 | 1,805,611,720,798,069 | 17,273,435,043,092,847 | 19,079,046,763,988,682 |
| 2 | 42,253 + 50,556 | 740 | 103 | 153 | 23,532,882,175,485,457 | 46,922,776,105,987,473 | 70,455,658,281,566,738 |
| 3 | 38,531 + 44,661 | 892 | 109 | 320 | 3,998,298,511,075,055 | 295,867,460,962,729,173 | 299,865,759,473,888,744 |

**Correctness and privacy.** Every component is perfectly correct and perfectly private (§2–§3), so each sum has
`ε_c = 0` and `ε_p = 0`. The component that does not hold the index is run on an independent dummy index.

**Checks.** `checkers/depir_point.py` reproduces all five scores of each row from the native points. Row 1 is the
declared check. Every `S` lies in `[n/2, 10^24]` and within its budget.

**What the sums achieve on the `10^{21}` board** (previous records are the starter / standard finite-difference
points and sums, `fd-table-4KiB`):

| regime | this submission | previous best | change |
|---|---:|---:|---:|
| `W` (any `S ≤ 10^24`) | 4.768·10^15 (row 1) | 6.034·10^15 (starter) | −21.0% |
| `W` within `S ≤ 64n` | 1.761·10^16 (row 2) | 2.388·10^16 | −26.3% |
| `W` within `S ≤ 16n` | 7.494·10^16 (row 3) | 9.420·10^16 | −20.4% |

Row 1 also beats the unconverted `m64D21` pad candidate, which has `W = 5.111·10^15`. Each sum was found by an
exhaustive search over the points `(m, D)` with `30 ≤ m ≤ 65`, odd `D ≤ m/2` and `n_0 ≥ 10^15`, over all ordered
pairs and every feasible `a`, minimising `W` in exact integers.
