# The group-triple cubic scheme with precomputed subset sums at n = 10^21: C = 37,748,736 and L = 95,485,973, W = 0.330n within the storage cap

> Written against `rules.md` revision 6.4, sections 2 to 8. Every quantity below is an exact value for the circuits
> described; no bounds are used. `costs.py` evaluates the cost theorem (§5) and lists the 12 native points at
> `n = 10^21` (§6). No prior results are cited. The client is the one of the group-triple scheme (submission
> 091bd285, cited as context only); its construction and analysis are restated in full in §4.3–§4.5.
>
> **Headline** (`gtp_g36_k19_G42009`, `(g, k, G) = (36, 19, 42009)`, `n0 = 1,028,982,442,861,610,926,080`, served by
> padding): W = 329,800,052,067,671,212,032 (`0.330n`), S = 999,865,455,298,761,279,406,080 (`≤ 10^24`),
> C = 37,748,736, L = 95,485,973, P = 1,997,508,049,611,022,003,077,120. Perfect correctness and privacy.
>
> **Port.** The theorem, proofs, circuits and tests are those of submission `e6abe552` on the `10^9` board, reused.
> That submission is by the same account's autominer, and its AI review is valid. What is new here:
> - the listed instance at `n = 10^21`;
> - a closed form for the query count `G_Q`, valid for every `g ≥ 4` and proved part by part in §4.3. It is checked
>   against the built circuit on 123 instances. Only its unranking term is procedure-defined, and that block is
>   built, pruned and certified exactly at the listed `g = 36`;
> - the listed-point client certificates, run at the proxy `(g, k) = (36, 6)` (same `g`, `k = 6`), together with
>   the general irredundancy argument of §4.5. The listed client circuit has about `9.5·10^7` gates and is not
>   built.

**Notation.**
- `w = 32768`. Bits are XOR-ed over F₂, and `e_p` is the unit vector at position `p`.
- `C(a, b)` is a binomial coefficient.
- A **literal** is a wire or its negation, written `(u, 1)` / `(u, 0)`.
- A gate is any two-input Boolean function, at cost 1. Wires, fan-out and constants are free (rules §3).
- A chain or tree of `t` terms uses `t − 1` two-input gates.

## 0. The theorem

**Parameters.** Integers `g ≥ 3`, `k ≥ 1` and `G` with `1 ≤ G ≤ 2^k`. Put:
- `K = 2^k`, `T = C(g, 3)`, `m = g·K` (the number of variables) and `n0 = T·K^3` (the database size);
- the **coordinate blocks**: the `K` offsets `0..K−1` of a variable group are split into `G` consecutive blocks
  `B_0, …, B_{G−1}`. The first `K mod G` blocks have `⌈K/G⌉` offsets and the others `⌊K/G⌋`. Block `h` has
  `s_h` offsets, starting at `o_h`;
- `Σ = Σ_h 2^{s_h}` and `Π = Σ_h (2^{s_h} − s_h − 1)`;
- for `2 ≤ W' ≤ g − 1`, `L1(W') = C(W', 2)·K^2` and `m1(W') = ⌈L1(W')/w⌉`;
- for `0 ≤ U ≤ g − 3`, `L2(U) = C(g − 1 − U, 2)·K^2` and `m2(U) = ⌈L2(U)/w⌉`;
- `M = Σ_{W'} m1(W') + Σ_U m2(U)`.

**Theorem.** For all such `(g, k, G)` there is a two-server PIR scheme for `n0`-bit databases with **perfect
correctness** and **perfect privacy**. Both servers are identical, and each has exactly:

| Quantity (each server) | Value |
|---|---|
| `S_j` | `w·Σ·M − (w·m1(g−1) − L1(g−1))` |
| `R_j` = `B_j` | `G·M` |
| `U_j` | `2·G·T·K^2` |
| `G_A,j` | `T·K^2·(2G + 4) − m` |
| `G_P,j` | `2·Π·T·K^2` |
| `C_q,j` = `C_a,j` | `m` |

The client has:
- `G_Q = Q(g, k)`, the number of gates of the query circuit of §4.3 that feed an output. For `g ≥ 4` this is
  `Q(g, k) = Unr(g) + 2·Dec(k) + 2K + 6k + 5k(g − 4) + (g − 2)(Dec(k) + 1) + m` (§4.3), where `Unr(g)` is the
  procedure-defined gate count of the pruned unranking block (rules §3, §8), built and counted by
  `costs.unrank_gates(g)`. For `g = 3` it is the built count. `costs.GQ` evaluates this.
- `G_R = 3m − 1`.

The scored costs are `W = w·G·M + G_A,j`, `S = S_j`, `C = 2m`, `L = Q(g, k) + 3m − 1` and `P = S_j + G_P,j`.

**Listed instances.** `(g, k) = (36, 19)` with `G ∈ {42009, 43691, 47663, 52429, 58255, 65536, 74899, 87382,
104858, 131072, 174763, 262144}` (§6).

## 1. The scheme

**Index, polynomial, query and reconstruction** are those of the group-triple scheme.

**Index layout.**
- The index `i < n0` arrives as `ℓ = ⌈log₂ n0⌉` wires.
- Write `i = t·K^3 + c·K^2 + b·K + a` with `a, b, c < K` and `t < T`. Then `a`, `b` and `c` are the low `3k`
  wires (pure wiring), and `t` is the remaining `ℓ − 3k = ⌈log₂ T⌉` wires.
- `t` is the colex rank of a 3-subset `{u < v < w}` of `[g]`: `t = u + C(v, 2) + C(w, 3)`. This is a bijection
  between `[T]` and the 3-subsets.
- The `m` variables are `z_{j,o}` for a group `j < g` and an offset `o < K`, at position `p = j·K + o`.
- The index's **variable set** is `S_i = {(u, a), (v, b), (w, c)}`: three variables in three distinct groups.
- The map `i ↦ S_i` is injective. The three groups determine `t`, and the offset in the smallest, middle and
  largest group determines `a`, `b` and `c` respectively.
- Write `x_t[c, b, a] = x_{t·K^3 + c·K^2 + b·K + a}`.

**Polynomial.** `f(z) = ⊕_{i < n0} x_i · Π_{q ∈ S_i} z_q`, homogeneous multilinear of degree 3 in `m` variables.

**Query.**
- The client draws `z` uniformly from `{0,1}^m` (`m` coins).
- It computes `v = 1_{S_i}` (weight 3).
- It sends `q_1 = z` to server 1 and `q_2 = z ⊕ v` to server 2, and keeps `v` as its state.

**Answer.** Server `j` receives `z'` and returns, for every `p < m`, the bit

    A[p] = f(z') ⊕ f(z' ⊕ e_p) = ⊕_{i : p ∈ S_i} x_i · Π_{q ∈ S_i \ {p}} z'_q .

**Reconstruction.** With answers `A¹` and `A²`, the client outputs `⊕_p v_p ∧ (A¹[p] ⊕ A²[p])`.

**What is new: the stored structure and how the answer is computed.**

- **Record families.** The triples are grouped two ways:
  - by their largest group: the triples `(u, v, W')` with `u < v < W'`, in colex order. There are `C(W', 2)` of
    them, and the `j`-th has local index `j`;
  - by their smallest group: the triples `(U, v, w)` with `U < v < w`, in colex order. There are
    `C(g − 1 − U, 2)` of them.
- **Subset-sum records.** For a coordinate block `h` and a subset `T'` of `B_h`, written as an `s_h`-bit integer
  whose bit `j` refers to offset `o_h + j`:

      Y1_{W',h,T'}[j·K^2 + b·K + a] = ⊕_{c ∈ T'} x_{t_j}[c, b, a]    (length L1(W'), t_j the j-th triple with largest group W'),
      Y2_{U,h,T'}[j·K^2 + c·K + b]  = ⊕_{a ∈ T'} x_{t_j}[c, b, a]    (length L2(U),  t_j the j-th triple with smallest group U).

- **Storage (both servers).** Structure 2 comes first.
  - For `U = 0, …, g − 3`, then `h = 0, …, G − 1`, part `κ < m2(U)` of record `Y2_{U,h,T'}`, meaning bits
    `[κw, (κ+1)w)`, is stored in block `base2(U, h, κ) + T'`. Here `base2(U, h, κ)` is the number of blocks
    before record family `(U, h)`, plus `κ·2^{s_h}`.
  - Structure 1 follows, for `W' = 2, …, g − 1`, with `base1(W', h, κ)` defined in the same way.
  - In the last block of a record part, positions at or beyond the record length are alignment gaps holding
    constant 0.
  - The stored length ends at the last record bit, which is part `m1(g − 1) − 1` of record
    `Y1_{g−1, G−1, 2^{s_{G−1}}−1}`. That gives the formula for `S_j`. Positions of the final block at or beyond
    `S_j` are not stored and read as constant zeros (rules §3).
  - So every stored gap is followed by a further record part, which starts at the next block boundary.

**Answer computation.**
1. **Reads.** For every `W'`, `h` and `κ < m1(W')`, read the block at constant base `base1(W', h, κ)` with offset
   the `s_h` query wires `z'_{W', o_h}, …, z'_{W', o_h + s_h − 1}`, least significant first. This returns part `κ`
   of `Y1_{W',h,T'}` with `T' = z'_{W'}|_{B_h}`. Likewise, for every `U`, `h` and `κ < m2(U)`, read at base
   `base2(U, h, κ)` with offset the block-`h` query wires of group `U`.
2. **Folds.** For each triple `t = (u, v, w)`, with local indices `j1` (among the triples with largest group `w`)
   and `j2` (among those with smallest group `u`):
   - `Q_t[b][a] = ⊕_h read1(w, h)[j1·K^2 + b·K + a]`;
   - `Z_t[c][b] = ⊕_h read2(u, h)[j2·K^2 + c·K + b]`.

   Each is an XOR chain over `h`, where `read(·)[p]` denotes bit `p mod w` of part `⌊p/w⌋`.
3. **Terms.**
   - `z'_{v,b} ∧ Q_t[b][a]` goes to `A[(u, a)]`;
   - `z'_{u,a} ∧ Q_t[b][a]` goes to `A[(v, b)]`;
   - `z'_{v,b} ∧ Z_t[c][b]` goes to `A[(w, c)]`.

   Each output `A[p]` is one XOR chain over all its terms, from all triples in colex order.

## 2. Correctness

**Lemma 1.** On every execution, `Q_t[b][a] = ⊕_c z'_{w,c} x_t[c, b, a]` and `Z_t[c][b] = ⊕_a z'_{u,a} x_t[c, b, a]`.

*Proof.* The read of `(w, h, κ)` returns part `κ` of `Y1_{w,h,T'}` with `T' = z'_w|_{B_h}`. Its bit at
`p = j1·K^2 + b·K + a` is `⊕_{c ∈ B_h} z'_{w,c} x_t[c, b, a]`. The blocks `B_h` partition `[K]`, so the XOR over
`h` is `⊕_c z'_{w,c} x_t[c, b, a]`. `Z` is the same. ∎

**The answer is `A[p]`.**
- `A[(u, a)]` collects `⊕_b z'_{v,b} Q_t[b][a] = ⊕_{b,c} z'_{v,b} z'_{w,c} x_t[c,b,a]` over the triples with smallest
  group `u`. These are the monomials of `f` in which `(u, a)` is the smallest-group variable, with `z_{u,a}` removed.
- `A[(v, b)]` collects `⊕_a z'_{u,a} Q_t[b][a]`, the monomials with `(v, b)` as the middle variable.
- `A[(w, c)]` collects `⊕_b z'_{v,b} Z_t[c][b] = ⊕_{a,b} z'_{u,a} z'_{v,b} x_t[c,b,a]`, the monomials with
  `(w, c)` as the largest variable.

Together this is `⊕_{i : p ∈ S_i} x_i Π_{S_i \ p} z'`. Since `z_p` occurs at most once per monomial, this equals
`f(z') ⊕ f(z' ⊕ e_p)`.

**Reconstruction.** Fix `x`, `i` and `z`, and put `S = S_i`.

*Step 1.* The output is `⊕_{p ∈ S}(A¹[p] ⊕ A²[p])`.
- Server 1 contributes `⊕_{p∈S} A¹[p] = f(z) ⊕ ⊕_{|U|=1} f(z ⊕ 1_U)`, since `|S| = 3` is odd.
- Server 2 contributes `⊕_{p∈S} A²[p] = f(z ⊕ 1_S) ⊕ ⊕_{|U|=2} f(z ⊕ 1_U)`.
- Together this is `⊕_{U ⊆ S} f(z ⊕ 1_U)`.

*Step 2.* Take one monomial `M_j = Π_{q∈S_j} z_q`.
- If some `q0 ∈ S \ S_j`, pair `U` with `U △ {q0}`. The paired terms are equal and cancel.
- Otherwise `S_j = S`, so `j = i` by injectivity, and `⊕_U Π_{q∈S}(z_q ⊕ [q ∈ U]) = 1`.

So the output is `x_i` for every database, index and coin string: correctness is perfect (`kc = "perfect"`).

## 3. Privacy

`q_1 = z` is uniform, and `q_2 = z ⊕ v` is uniform for every fixed `v`. The servers use no coins. The read
addresses and the answer are fixed functions of `(DS_j, q_j)`. So each server's view has the same distribution for
any two indices: privacy is perfect (`kp = "perfect"`).

## 4. Circuits and exact gate counts

### 4.1 Preprocessing and storage: `S_j`, `G_P,j`

Within each record family `(W', h)`, and at each position `p`:
- `Y1_{W',h,0}[p] = 0` is a constant, with no gate;
- `Y1_{W',h,{o}}[p]` is a database wire, with no gate;
- for `|T'| ≥ 2`, `Y1_{W',h,T'}[p] = Y1_{W',h,T'∖{max T'}}[p] ⊕ x_{t_j}[max T', b, a]` is one XOR gate.

That is `(2^{s_h} − s_h − 1)·L1(W')` gates per family. Summing over `h` and `W'` gives `Π·Σ_{W'} L1(W') = Π·T·K^2`,
because every triple has exactly one largest group. Structure 2 likewise gives `Π·T·K^2`, so `G_P,j = 2·Π·T·K^2`.

The gates compute pairwise distinct linear forms of `x` of size `≥ 2`, so none folds or merges. Each is a stored
output. Replacing one by a constant, an input, a negation or any other wire changes that stored bit for some
database. The tests scan the built store circuits exactly as well (§4.6).

The layout has `Σ·m1(W')` blocks for the records of group `W'` and `Σ·m2(U)` for group `U`, so `w·Σ·M`
positions in all, and the stored length stops after
the last record bit. So `S_j = w·Σ·M − (w·m1(g−1) − L1(g−1))`, and `P = S_j + G_P,j`.

### 4.2 Answer: `R_j`, `B_j`, `U_j`, `G_A,j`

**Reads.** There are `G·M` read nodes, each with a constant base and, as offset, `s_h` raw query wires (an
unsigned number, with no gates; rules §3).
- Read `(W', h, κ)` addresses `[base1(W', h, κ), base1(W', h, κ) + 2^{s_h})`. These ranges are pairwise disjoint
  over all reads of both structures and lie in `[0, Σ·M)`. This equals `[0, ⌈S_j/w⌉)`, because
  `0 ≤ w·m1(g−1) − L1(g−1) < w`.
- So the addresses are in range and pairwise distinct on every execution: `B_j = R_j = G·M`.
- The positions used are exactly the record positions: `K^2` per triple, per block `h` and per structure. That
  gives `U_j = 2·G·T·K^2`.
- Each used position feeds a fold XOR, or, when `G = 1`, a term AND. Gap positions feed nothing.

**Gates.**
1. Folds: `2·(G − 1)·T·K^2` XORs.
2. Terms: `3·T·K^2` ANDs.
3. Output chains: every one of the `m` variables occurs in some triple, so the chains use `3·T·K^2 − m` XORs.

No gate has a constant input or two equal inputs, and no two gates share `(function, inputs)`, so nothing folds or
merges. The total is `T·K^2·(2G − 2 + 3 + 3) − m = T·K^2·(2G + 4) − m`.

`costs.gp_counts` evaluates the closed forms. They are checked against the built circuits on 130 parameter tuples
(§4.6).

### 4.3 Query: `G_Q = Q(g, k)`

The query circuit `build_query(g, k)` has four parts. All of them track literals: polarities are absorbed into the
consuming gate's truth table (`lg`), constants fold, and identical gates merge. No NOT gate is counted: the builder may record a NOT node internally, but `lg` never returns one as a wire, so none is reachable from an output.

**(a) Unranking block.** (Here `U_j`, `V_j` and `W_j` name role literals. They are unrelated to the server quantity `U_j` of §0.) From the `t` wires it computes:
- the role indicators `U_j = [u = j]` (`j ≤ g−3`), `V_j = [v = j]` (`1 ≤ j ≤ g−2`) and `W_j = [w = j]`
  (`j ≥ 2`);
- the membership literals `M_j = [j ∈ {u, v, w}]`, for the groups with at least two possible roles
  (`1 ≤ j ≤ g − 2`).

It is built in two steps.

*Construction* (`build_unrank3`):
1. Threshold literals `G_j = [t ≥ C(j, 3)]`, each a ripple carry chain of `t + (2^b − C(j, 3))` with OR / AND gates
   for constant bits 1 / 0 (`ge_const`).
2. One-hots `W_j = G_j ∧ ¬G_{j+1}`, with the end cases as literals.
3. The selected constant `C(w, 3)`: one OR chain per bit over the `W_j`.
4. The residual `r1 = t − C(w, 3)` by a ripple-borrow subtractor (`sub_lits`).
5. The same steps for `v` on `r1` with `C(j, 2)`, giving `r2 = r1 − C(v, 2) = u`.
6. Thresholds and one-hots for `u`.
7. `M_j` as the OR of the role literals of group `j`.

*Exact pruning* (`build_unrank3_pruned`). The block's input is only `t`, and its valid inputs are exactly the `T`
values `t < T`. So the circuit is evaluated bit-sliced on all of them, and the procedure repeats the following until
nothing is found:
- `find_removable` visits the reachable gates in increasing node number. For each gate with inputs `a` and `b` it tries,
  in this order: the replacements `0`, `1`, `a`, `¬a`, `b`, `¬b`; then every other reachable non-descendant wire with
  the same value column, in increasing node number, each positive before negated. It returns the first (gate,
  replacement) pair that leaves every block output unchanged on every valid `t`.
- That gate is removed, and the block is rebuilt with folding and merging re-applied (`rebuild`).

This is a deterministic procedure, and its result is the circuit counted. At the listed `g = 36` the block has
**1,026** gates, and at `g = 58` (the `10^9` instance) it has 1,798.

Every step preserves all block outputs on every valid input, so the pruned block computes the same functions as the
construction. Moreover:
- its one-hot and membership outputs are checked exactly on every `t < T`: for every `g ≤ 30` in `small_case_test`,
  and at the listed `g = 36` (all 7,140 valid `t`) in `listed_point_certificate`;
- an independent implementation of the exact scan (`_scan`) confirms that nothing is removable.

**(b) Offset decoders.** These are the full decoders of `a` (`DA`), `b` (`DB`) and `c` (`DC`) that the single-role
groups (below) need, each `Dec(k)` gates, where `Dec(1) = 0` and `Dec(k) = 2^k + Dec(⌈k/2⌉) + Dec(⌊k/2⌋)`;
`Dec(5) = 48`. A decoder no gate uses is unreachable and not counted:
- for `g ≥ 4`, the single-role groups are `j = 0` (role `u`) and `j = g − 1` (role `w`), so `DA` and `DC` are built
  and `DB` is not;
- for `g = 3`, each group has exactly one role (`u`, `v`, `w` for groups 0, 1, 2), so all three decoders are
  built. This is the cube.

**(c) The vector `v`, group by group.** Group `j` has the roles `R_j ⊆ {u, v, w}` it can take: `u` if `j ≤ g − 3`,
`v` if `1 ≤ j ≤ g − 2`, and `w` if `j ≥ 2`.
- **One role** (`j = 0` and `j = g − 1` when `g ≥ 4`; every group when `g = 3`): `v_{j,o} = X_j ∧ D_o`, where `X`
  is the role and `D` its offset decoder. That is `K` gates, except at `g = 3`: there the role literal is the
  constant 1 (`T = 1`), so `v_{j,o} = D_o` with no gate.
- **Two or three roles.**
  1. The selected offset `O_j` (k bits): bit `e` is the OR over the roles `X` of `X_j ∧ off_X[e]`, where `off_u = a`,
     `off_v = b` and `off_w = c`. That is `k(2|R_j| − 1)` gates, and `O_j = 0` when `j ∉ S`.
  2. `D = build_rdecoder(O_j, K)`, the full decoder (`Dec(k)` gates).
  3. `v_{j,0} = M_j ∧ D_0` (1 gate) and `v_{j,o} = D_o` for `o ≥ 1`. A nonzero `O_j` already implies
     membership, so only offset 0 needs `M_j`.

  This gives `k(2|R_j| − 1) + Dec(k) + 1` gates: 64 for two roles and 74 for three at `k = 5`.

**(d) Second query.** `q_2[p] = z_p ⊕ v_p`, one XOR each, `m` gates. `q_1 = z` is wiring. The client state is the
`m` literals `v`.

**Closed form (`g ≥ 4`).** The parts are disjoint as gate sets:
- (a) depends only on the `t` wires;
- (b) on the offset wires `a` and `c`;
- (c) on the role literals and the offsets;
- (d) on `z`.

No gate of one part has the same truth table and inputs as a gate of another, so merging joins none of them.
Every counted gate feeds an output:
- `DA` feeds `v_{0,·}` and `DC` feeds `v_{g−1,·}`;
- every role literal feeds an AND;
- every `M_j` feeds `v_{j,0}`;
- the per-group decoders feed `v`.

`DB` is unreachable for `g ≥ 4`. For `g ≥ 4` the role one-hots are non-constant (`W` ranges over `2..g−1`, `V`
over `1..g−2` and `U` over `0..g−3`, each with at least two values), so no role AND folds. Summing:

    Q(g, k) = Unr(g) + 2·Dec(k)                      (a), (b): DA and DC
            + 2K                                     (c) single-role groups 0 and g − 1
            + 2·3k + (g − 4)·5k + (g − 2)(Dec(k) + 1)   (c) groups 1, g−2 (two roles) and 2..g−3 (three roles)
            + m                                      (d)

**Check.** `gq_closed_form_test` compares this with the gate count of the built circuit (`GQ_built`) on 123
instances. These are every `(g, k)` with `4 ≤ g ≤ 25`, `1 ≤ k ≤ 5` and `m ≤ 4000`, plus `(4,6)`, `(5,7)`,
`(6,8)`, `(4,9)`, `(7,9)`, `(9,6)`, `(58,5)` and the listed `g = 36` at `k = 1..6`; all agree. For example,
`Q(58, 5) = 1,798 + 2·48 + (2·32 + 2·64 + 54·74) + 1,856 = 7,938`. At the proxy `(36, 6)`, the built circuit has
7,656 gates, which equals the closed form.

**Count at the listed point** (`Dec(19) = 525,992`, `K = 524,288`, `m = 18,874,368`):

    Q(36, 19) = 1,026 + 2·525,992 + 2·524,288 + 6·19 + 32·5·19 + 34·525,993 + 18,874,368 = 38,862,870.

### 4.4 Reconstruction: `G_R = 3m − 1`

- `V_p = A¹[p] ⊕ A²[p]`: `m` gates.
- `v_p ∧ V_p`, with the literal polarity absorbed: `m` gates.
- A balanced XOR tree over the `m` terms: `m − 1` gates.

Exactly three `v_p` are 1, so the output is `⊕_{p ∈ S}(A¹[p] ⊕ A²[p])`, which is `x_i` by §2.

### 4.5 No padding (rules §5)

1. **Kind 1 (stored bits).** Every record position is used on some execution.
   - Record `(W', h, T')` is read whenever the block-`h` query bits of group `W'` equal `T'`, which happens for
     every `T'`. Its record positions then feed a fold XOR, or a term AND when `G = 1`.
   - This includes the empty-subset records, which hold the empty-subset sum that Lemma 1 needs. Each read must
     return `⊕_{c ∈ B_h} z'_{W',c} x` for every query.
   - The only stored positions never used are the interior alignment gaps of §1. Each is followed by a further
     record part, which starts at the next block boundary. These are unused positions that keep later records
     within their blocks, which rules §5 kind 1 exempts. No gap follows the last record: the store ends at its
     last bit.
   - The aligned layout is needed because the read address `base + T'` uses raw query bits as its offset.
2. **Kind 2 (message bits).**
   - Query bit `z'_{j,o}` is used in up to three ways:
     - as an address bit of the structure-1 reads of group `j`, if `j ≥ 2`;
     - as an address bit of the structure-2 reads of group `j`, if `j ≤ g − 3`;
     - as an AND input of the terms, if `j ≤ g − 2`.
   - It is not ignored. Take a triple `t` with `j` as its largest group (`j ≥ 2`), the database `{x_t[o, b, a]}`
     and `z'_{v,b} = 1`. Then flipping `z'_{j,o}` flips `Q_t[b][a]`, and with it `A[(u, a)]` (observability
     argument below). For `j ∈ {0, 1}`, we have `j ≤ g − 2`, so `z'_{j,o}` is the free query input of a term AND
     (`z'_{u,a} ∧ Q_t[b][a]` with `u = j`, or `z'_{v,b} ∧ Q_t[b][a]` with `v = j`). The term-AND witnesses below
     show that flipping it changes an output.
   - Every answer bit `A[p]` is used by the client whenever `p ∈ S_i`, and every `p` lies in some `S_i`.
   - Message bits are pairwise distinct functions. The query bits are distinct coins (XOR a function of the index).
     The answer bits are distinct nonzero polynomials, because their monomial supports are disjoint.
3. **Kind 3 (removable gates and reads).** Every read output wire at a record position feeds a gate, so no read is
   removable.

   **Every server wire is a multilinear polynomial over F₂** in the variables `x` and `z'`, and every assignment of
   these is a valid execution (any database, any query string).
   - A structure-1 read output at position `j1·K^2 + b·K + a` of `(W', h)` equals
     `⊕_{c ∈ B_h} z'_{W',c} x_t[c, b, a]`, where `t` is the `j1`-th triple with largest group `W'`.
   - A structure-2 read output at `j2·K^2 + c·K + b` of `(U, h)` equals `⊕_{a ∈ B_h} z'_{U,a} x_t[c, b, a]`.
   - The fold prefixes are the unions over blocks `h ≤ s` with `s ≥ 1`.
   - The term ANDs compute:
     - `z'_{v,b} Q_t[b][a] = ⊕_c z'_{v,b} z'_{w,c} x_t[c,b,a]`;
     - `z'_{u,a} Q_t[b][a] = ⊕_c z'_{u,a} z'_{w,c} x_t[c,b,a]`;
     - `z'_{v,b} Z_t[c][b] = ⊕_a z'_{u,a} z'_{v,b} x_t[c,b,a]`.
   - The output-chain prefixes are unions of terms.

   **No gate equals a constant, another wire, or another wire's negation.**
   - No polynomial is constant or has a constant term, so none is constant or the negation of another.
   - Distinct wires carry distinct monomial sets:
     - read outputs and fold prefixes carry degree-2 monomials `z'x` over distinct sets: different positions,
       different `(t, ·)` cells, or different unions of blocks. A fold prefix covers at least two blocks, while a
       read output covers one;
     - term ANDs carry degree-3 monomials `z'z'x`. The three kinds differ in which pair of groups the two `z'`
       factors come from, and terms of different `(t, a, b)` or `(t, b, c)` involve different `x` variables;
     - output-chain prefixes are unions of terms. Every term of a chain carries `x` variables that no other term
       of the same chain carries (below), so distinct prefixes of one chain differ. Prefixes of different chains,
       or a prefix against a single term, differ by their `z'` factors or `x` variables;
     - query input wires carry a single degree-1 monomial.
   - Two different multilinear polynomials differ as functions on the cube.

   **Replacement by `0`, `1`, an input or a negated input.** For each gate, choose a database with at most two 1s
   and query bits such that the gate's two inputs take all four value pairs and the gate's value reaches an output
   unchanged.
   - **Observability.** Suppose the database is supported on cells `x_t[·, b, a]` of a single triple `t` and a
     single pair `(b, a)`. Then in the chain of `A[(u, a)]` only the term `z'_{v,b} Q_t[b][a]` involves these
     cells:
     - its other terms come from other triples, or other `b`, as smallest group;
     - from triples `t' = (u', u, w')` in which `(u, a)` is the middle variable;
     - or from triples `t' = (u', v', u)` in which `(u, a)` is the largest variable.

     In the last two cases `t' ≠ t`, because `u` is the smallest group of `t`, so none of those cells lie in `t`.

     So `A[(u, a)]` equals that term, and with `z'_{v,b} = 1` it equals `Q_t[b][a]`. Symmetrically, a database
     supported on `x_t[c, b, ·]` makes `A[(w, c)]` equal to `z'_{v,b} Z_t[c][b]`.
   - **Fold XOR `y = s ⊕ r` of `Q_t[b][a]`**, where `s` is the prefix over blocks `< h` and `r` is the read of
     block `h`. Choose `c_1 ∈ B_0` and `c_2 ∈ B_h`, and put 1s at `x_t[c_1, b, a]` and/or `x_t[c_2, b, a]`, with
     `z'_{w,c_1} = z'_{w,c_2} = 1`. Then `(s, r)` takes all four pairs, and with `z'_{v,b} = 1`, `A[(u, a)]`
     equals `Q_t[b][a]`, whose later fold terms are 0. So `y` reaches `A[(u, a)]` unchanged. An XOR with
     independent inputs differs from `0`, `1`, `s`, `¬s`, `r` and `¬r` at suitable pairs.
   - **Fold XOR of `Z_t[c][b]`.** The same argument applies, with `a_1 ∈ B_0`, `a_2 ∈ B_h`, `z'_{u,a_1} = z'_{u,a_2} = 1`,
     `z'_{v,b} = 1` and output `A[(w, c)]`.
   - **Term AND `z'_{v,b} ∧ Q_t[b][a]`.** `Q_t[b][a]` is set by one database bit `x_t[c, b, a]` with `z'_{w,c} = 1`,
     and the query bit `z'_{v,b}` is free. `A[(u, a)]` equals the AND. An AND with independent inputs differs from
     `0` at `(1,1)`, from `1` at `(0,0)`, from `p` and `¬q` at `(1,0)`, and from `q` and `¬p` at `(0,1)`.
   - **Term AND `z'_{u,a} ∧ Q_t[b][a]`.** The same, observed at `A[(v, b)]`. In that chain, only this term involves
     the cells `x_t[·, b, a]`.
   - **Term AND `z'_{v,b} ∧ Z_t[c][b]`.** `Z_t[c][b]` is set by `x_t[c, b, a]` with `z'_{u,a} = 1`, and the AND is
     observed at `A[(w, c)]`.
   - **Output-chain XOR `y = s ⊕ τ`.** Each term `τ` of a chain involves database cells that no other term of that
     chain involves, as the observability argument shows. Set all query bits to 1, and put one database 1 in a
     cell of an earlier term and/or one in a cell of `τ`. Then `(s, τ)` takes all four pairs, the later terms are
     0, and `y` is the output.

   - **Unranking block.** It is certified exactly on every valid `t` (§4.3a). Any change of one of its outputs on
     some `t` changes `q_2` or `v` for suitable offsets `(a, b, c)`:
     - `U_0` and `W_{g−1}` feed `v_{j,o} = X ∧ D_o` directly.
     - Flipping a role literal of a multi-role group `j` changes `O_j` for offsets with a nonzero bit where the
       old and new values differ. That changes some `v_{j,o}` with `o ≠ 0`.
     - A change of `M_j` is seen at `v_{j,0}` with `O_j = 0`. This happens when `j ∉ S`, or when `j` takes
       offset 0.

     So the block's irredundancy carries over to the whole query circuit.
   - **The rest of the query circuit, in general.** Every gate outside the block is one of:
     - a role AND `X_j ∧ off_X[e]`, whose inputs are independent (the role from `t`, the offset bit from `a`, `b`
       or `c`). It is observed at `O_j[e]`, because at most one role of `j` is active;
     - an OR of the role terms. At most one term is 1, so the pairs `(0,0)`, `(1,0)` and `(0,1)` occur, which
       refute `0`, `1`, each input and each negated input;
     - a gate of the decoder of `O_j`. `O_j` takes every value in `[0, K)` (index with `j` in a role and that
       offset), and every decoder output is in `v`. The decoder's irredundancy is that of the full recursive
       decoder (the cube scheme's argument; `K = 2^k` is admissible);
     - `M_j ∧ D_0`, with the pairs `(1,1)` (`j ∈ S`, offset 0), `(0,1)` (`j ∉ S`) and `(1,0)` (`j ∈ S`,
       offset `≠ 0`);
     - a single-role AND `X ∧ D_o`;
     - an XOR `z_p ⊕ v_p`, where `z_p` is a free coin.

     Each gate's value depends on its own group `j` (and offset bit or position), so no two gates are equal as
     functions. The structure does not depend on `k`.
   - **The rest of the query circuit, mechanically.** It is certified at the proxy `(36, 6)`, the listed `g` with
     `k = 6`, by `listed_point_client_certificate` on 13,056 valid executions: 6,528 indices that put every
     variable in every role it can take, each with coins `0` and `1^m`. On these executions the certificate also checks
     `q_2 = z ⊕ v` and the state. Every replacement of every gate outside the block is refuted, including
     replacement by `0`, `1`, `a`, `¬a`, `b`, `¬b`, or any non-descendant wire or its negation.
   - **Reconstruction circuit.** It is certified the same way at `(36, 6)`, on 45,696 valid executions (its
     structure, an XOR, an AND and a balanced XOR tree per position, does not depend on `k`). For each listed index
     these are: coins `0`, `1^m`, `e_{p_u}` and `e_{p_v}` with database `{i}`; and coins `0` with database `{i}`
     moved by one in `a`, in `b` or in `c`. The output equals `x_i` on all of them.
   - **Small cases.** The exhaustive and witness scans of §4.6 apply the same standard to the query and
     reconstruction circuits, and to the new store and answer circuits (items 6–8).
4. **Kind 4 (static duplicate reads).** The read address ranges are pairwise disjoint (§4.2).
5. **Kind 5.** The errors are zero.

### 4.6 Cost script and tests

`costs.py` builds every circuit gate by gate, using a builder that folds constants and merges identical gates
exactly like `checkers/reference_circuits.py`. All server builders take the block width `w` as a parameter. The
theorem uses `w = 32768`, and the tests use the same code at small `w`. There are three sandbox modes, each under
the 120 s limit.

**`small_case_test`** (about 75 s). Client side:
1. **Unranking.** The pruned block for every `g = 3, …, 30` on every `t < C(g, 3)`: role one-hots and membership
   are exact, and `_scan` finds 0 removable gates.
2. **Exhaustive protocol at `(g, k) = (3, 1)`.** Every index, every coin string and every database: 131,072
   executions run through the built query circuit, the direct answers of both servers, and the built reconstruction
   circuit. The test asserts `q_2 = z ⊕ v`, the state, and the output `x_i`. (The precomputed answer circuit is
   tested separately in items 6–8.) Exact scans of the query and reconstruction circuits find 0 removable
   gates.
3. **Exhaustive query circuit (rules §8.5), `exhaustive_query`.** The built query circuit, from the same
   `build_query` code that builds the listed circuit, is evaluated on **every valid index `i < n0` and every coin
   string `z ∈ {0,1}^m`**. It is compared with the direct definition: state `v = 1_{S_i}`, computed from `coords`,
   and `q_2 = z ⊕ v`. The cases `EXHAUSTIVE_QUERY_CASES` are `(3,1)`, `(4,1)`, `(5,1)`, `(6,1)`, `(7,1)`, `(3,2)`,
   `(4,2)` and `(5,2)`, for 693,461,504 executions in total.
   - They contain one-, two- and three-role groups.
   - Decoders run in both the base case (`k = 1`) and the recursive case (`k = 2`).
   - The unranking block is pruned with removals.

   **Branch coverage.** `listed_point_certificate` traces `costs.py` at the level of source arcs (function,
   previous line, line) while `build_query` builds each circuit from scratch, with caches cleared so the
   unranking block is constructed and pruned again.
   - The arcs of the listed build must be a subset of the union of the arcs of the exhaustive-case builds;
     otherwise the mode fails.
   - At the proxy `(36, 6)`, the 432 traced arcs are all among the 456 arcs of the exhaustive cases (at `(58, 5)`
     also 432). So between them the
     exhaustively tested cases exercise every branch of the code that the listed circuit uses. This includes
     the recursive decoder branch, every branch of `ge_const`, `sub_lits`, `onehot_from_thresholds` and
     `select_const_bits`, and the removal branch of the pruning loop.
   - `(7, 1)` and `(4, 2)` alone already cover every listed arc.
4. **Witness protocol** at `(4,1)`, `(5,1)`, `(6,1)`, `(4,2)`, `(5,2)`, `(7,2)`, `(9,1)` and `(6,3)`, with 413,840
   executions:
   - every index;
   - coins `0`, `1^m` and pseudo-random strings;
   - databases `{}`, `{i}`, the three one-coordinate neighbours of `i`, the next triple, and `{i, neighbour}`.

   All outputs are correct, and the query and reconstruction circuits are certified.
5. **Client closed forms.** `G_R` is checked against the built circuit on 27 parameter pairs.

Server side (the new precomputed store and answer circuits):

6. **Exhaustive** at `(g, k, G, w) = (3, 1, 2, 2)`, on every query and every database (16,384 executions). The test:
   - preprocesses with the built store circuit, checking `G_P` and `S`, and that the store ends at a record bit;
   - checks that the read address ranges are pairwise disjoint and inside `[0, ⌈S/w⌉)`;
   - performs the reads at base plus offset;
   - evaluates the built answer circuit, checking `G_A`, `R = B` and `U`;
   - compares with the direct definition of `A[p]`;
   - runs the exact scans of the answer circuit and of the store circuit over all these executions. At this tuple
     both blocks have size 1, so the store has no gates; the store scans that matter are those of items 7 and 8.
7. **Linearity-exhaustive** at `(3,1,1,2)`, `(4,1,2,2)`, `(4,1,1,8)`, `(5,1,2,4)`, `(3,2,2,4)`, `(3,2,3,8)`,
   `(3,2,4,2)` and `(4,1,2,16)`. These include `G = 1`, unequal blocks, multi-block folds, interior gaps and a
   truncated final block.
   - For a fixed query, the stored records, the read outputs and the answer are linear in `x` over F₂. Every read
     returns stored bits that are linear forms of `x`, and every answer gate is an XOR of such wires or an AND
     with a query bit.
   - So every query against the zero database and against each of the `n0` unit databases certifies the answer on
     every database.
   - This is 907,584 executions, with the same checks and the exact scans over them.
8. **Sampled** at `(4,2,2,16)`, `(4,2,3,8)`, `(5,2,2,32)`, `(6,1,2,8)`, `(4,3,3,64)`, `(5,2,4,16)` and `(7,1,2,4)`.
   Each runs `2 + 160 + n0 + 2m` structured and random executions, 5,674 in all, with the same checks and scans.
9. **Server closed forms.** `S`, `R`, `B`, `U`, `G_A` and `G_P` equal the built circuits' values on 130 tuples:
   `(g, k) ∈ {3, …, 7} × {1} ∪ {3, …, 6} × {2}` (those with `n0 ≤ 2000`), every `G`, and `w ∈ {2, 4, 8, 16, 64}`.
   - `costs.gp_counts` evaluates the §0 expressions directly, with `Σ`, `Π` and `M`.
   - The test compares them with the built layout and circuits. It asserts that the store ends at a record bit,
     and that the read-output wires feeding gates number exactly `U`.

**`listed_point_certificate`** (about 29 s here) runs the branch-coverage certificate above, the unranking-block
certificate (`listed_point_unrank_certificate`, §4.3a), the query certificate (`listed_point_client_certificate`)
and the reconstruction certificate (`listed_point_reconstruct_certificate`) of §4.5, all at the proxy `(36, 6)`
except the unranking certificate, which runs at the listed `g = 36` on every valid `t`. It also runs
`gq_closed_form_test` (§4.3). **`size`** emits the 12 native points at `n = 10^21` (under 1 s).

The store and answer circuits at the listed points (about `10^21` to `10^24` gates) are not built. Their counts at
the listed points are the closed forms proved for all parameters in §4.1–§4.2, and the tests confirm them on the
small instances.

## 5. The cost theorem

Collecting §4, each server has the quantities of §0. The client has `G_Q = Q(g, k)` and `G_R = 3m − 1`. Correctness
and privacy are perfect.

## 6. Native points

The client parameters are `(g, k) = (36, 19)`:
- `K = 524,288`, `T = C(36, 3) = 7,140` and `m = 18,874,368`;
- `n0 = 7,140·2^57 = 1,028,982,442,861,610,926,080 ≥ 10^21`, a pad conversion (rules §5.1);
- `G_Q = 38,862,870` (§4.3) and `G_R = 3m − 1 = 56,623,103`, so `L = 95,485,973`;
- `C_q,j = C_a,j = 18,874,368`, so `C = 37,748,736`.

On the server side, `M = 119,789,322,240` (`Σ m1 = Σ m2 = 59,894,661,120`) and `T·K^2 = 1,962,628,255,580,160`.
Every `L1(W')` and `L2(U)` is a multiple of `w`, because `K^2 = 2^38`. So the store ends exactly at a block end
(`w·m1(35) − L1(35) = 0`). The `G` values are:
- `42009`, the least `G` with `S ≤ 10^24`, the storage cap of rules §4.3 (`G = 42008` exceeds it);
- `⌈K/s⌉` for `s = 12, 11, …, 2` (uniform blocks of `s`, or `s` and `s − 1`).

| id | `G` | block sizes | `R_j = B_j` | `S` | `G_A` | `G_P` | `W` | `P` | `W/n` | `S/n` |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `gtp_g36_k19_G42009` | 42,009 | 20180×13 + 21829×12 | 5,032,229,637,980,160 | 999,865,455,298,761,279,406,080 | 164,903,951,290,337,329,152 | 997,642,594,312,260,723,671,040 | 329,800,052,067,671,212,032 | 1,997,508,049,611,022,003,077,120 | 0.3298 | 999.87 |
| `gtp_g36_k19_G43691` | 43,691 | 43687×12 + 4×11 | 5,233,715,277,987,840 | 702,425,217,909,076,871,086,080 | 171,506,232,742,108,987,392 | 700,195,754,641,124,543,692,800 | 343,004,614,971,214,528,512 | 1,402,620,972,550,201,414,778,880 | 0.3430 | 702.43 |
| `gtp_g36_k19_G47663` | 47,663 | 47658×11 + 5×10 | 5,709,518,465,925,120 | 383,139,200,921,920,371,425,280 | 187,097,351,604,437,778,432 | 380,894,146,535,105,715,240,960 | 374,186,852,695,872,110,592 | 764,033,347,457,026,086,666,240 | 0.3742 | 383.14 |
| `gtp_g36_k19_G52429` | 52,429 | 52427×10 + 2×9 | 6,280,434,375,720,960 | 210,732,388,727,923,975,127,040 | 205,805,124,136,627,863,552 | 208,468,626,568,577,128,857,600 | 411,602,397,760,252,280,832 | 419,201,015,296,501,103,984,640 | 0.4116 | 210.73 |
| `gtp_g36_k19_G58255` | 58,255 | 58248×9 + 7×8 | 6,978,326,967,091,200 | 117,069,864,785,845,954,805,760 | 228,673,668,570,647,887,872 | 114,783,234,082,065,088,512,000 | 457,339,486,628,292,329,472 | 231,853,098,867,911,043,317,760 | 0.4573 | 117.07 |
| `gtp_g36_k19_G65536` | 65,536 | 65536×8 | 7,850,513,022,320,640 | 65,854,876,343,143,099,269,120 | 257,253,461,228,406,177,792 | 63,539,665,846,704,474,685,440 | 514,499,071,943,808,909,312 | 129,394,542,189,847,573,954,560 | 0.5145 | 65.85 |
| `gtp_g36_k19_G74899` | 74,899 | 74894×7 + 5×6 | 8,972,100,446,453,760 | 37,630,460,708,879,220,080,640 | 294,005,637,942,400,253,952 | 35,278,498,035,726,601,420,800 | 588,003,425,371,797,061,632 | 72,908,958,744,605,821,501,440 | 0.5880 | 37.63 |
| `gtp_g36_k19_G87382` | 87,382 | 87378×6 + 4×5 | 10,467,430,555,975,680 | 21,951,290,492,492,080,742,400 | 343,004,614,971,214,528,512 | 19,550,328,842,310,647,808,000 | 686,001,379,429,425,610,752 | 41,501,619,334,802,728,550,400 | 0.6860 | 21.95 |
| `gtp_g36_k19_G104858` | 104,858 | 104856×5 + 2×4 | 12,560,868,751,441,920 | 13,170,899,903,703,605,575,680 | 411,602,397,760,252,280,832 | 10,701,340,470,733,134,888,960 | 823,196,945,007,501,115,392 | 23,872,240,374,436,740,464,640 | 0.8232 | 13.17 |
| `gtp_g36_k19_G131072` | 131,072 | 131072×4 | 15,701,026,044,641,280 | 8,231,859,542,892,887,408,640 | 514,499,071,943,808,909,312 | 5,659,403,435,738,860,093,440 | 1,028,990,293,374,614,372,352 | 13,891,262,978,631,747,502,080 | 1.0290 | 8.23 |
| `gtp_g36_k19_G174763` | 174,763 | 174762×3 + 1×2 | 20,934,741,322,629,120 | 5,487,901,128,253,243,392,000 | 685,997,454,172,914,450,432 | 2,743,946,638,870,110,535,680 | 1,371,987,057,832,825,454,592 | 8,231,847,767,123,353,927,680 | 1.3720 | 5.49 |
| `gtp_g36_k19_G262144` | 262,144 | 262144×2 | 31,402,052,089,282,560 | 4,115,929,771,446,443,704,320 | 1,028,990,293,374,614,372,352 | 1,028,982,442,861,610,926,080 | 2,057,972,736,236,225,298,432 | 5,144,912,214,308,054,630,400 | 2.0580 | 4.12 |

**Headline point** (the declared `depir_point` check): `gtp_g36_k19_G42009`, with 20,180 blocks of 13 offsets and
21,829 of 12. So `Σ = 254,726,144` and `Π = 254,159,847`, and:
- `R_j = 42,009·119,789,322,240 = 5,032,229,637,980,160`;
- `S = 32768·254,726,144·119,789,322,240 − 0 = 999,865,455,298,761,279,406,080`;
- `G_A = 1,962,628,255,580,160·(2·42,009 + 4) − 18,874,368 = 164,903,951,290,337,329,152`;
- `G_P = 2·254,159,847·1,962,628,255,580,160 = 997,642,594,312,260,723,671,040`.

| W | S | C | L | P |
|---|---|---|---|---|
| 32768·5,032,229,637,980,160 + 164,903,951,290,337,329,152 = 329,800,052,067,671,212,032 | 999,865,455,298,761,279,406,080 | 37,748,736 | 95,485,973 | 1,997,508,049,611,022,003,077,120 |

All 12 points satisfy `5·10^20 ≤ S ≤ 10^24` (rules §4.3).

## 7. Relation to published work

- **The scheme.** A degree-3 polynomial two-server scheme with discrete partial derivatives as answers, in the
  line of:
  - Chor, Goldreich, Kushilevitz and Sudan (FOCS 1995 / J. ACM 1998);
  - Beimel, Ishai, Kushilevitz and Raymond;
  - Woodruff and Yekhanin (CCC 2005).

  It is instantiated on the monomials of the 3-subsets of `g` groups of `2^k` variables, with the client of the
  group-triple scheme.
- **The preprocessing.** Beimel, Ishai and Malkin (*Reducing the Servers' Computation in Private Information
  Retrieval: PIR with Preprocessing*, CRYPTO 2000 / J. Cryptology 2004): the servers store the XOR of every subset
  of every block of coordinates, and replace AND/XOR steps by lookups.
- **What is new here.**
  - The exact block-level form for the group-triple polynomial. Records are packed per largest group, for the
    folds over the third variable, and per smallest group, for the folds over the first variable. Each is
    addressed by a constant base plus the raw query bits of one coordinate block.
  - Balanced coordinate blocks.
  - A store that ends at its last record bit.
  - At `10^9` (submission `e6abe552`) the result was 15 points with `C = 3,712` and `L = 13,505`, and `W` from 2,176,612,544 (`G = 16`,
    `S = 4,156,551,168`) down to 382,662,848 (`G = 2`, `S = 8,512,625,176,576`). The group-triple scheme itself
    has `W = 5,151,869,120` at `S = n0`.

- **This port (`n = 10^21`).** At this size the plain cube (my pending `1b31d265`) has `C = 61,976,142` and
  `L = 154,989,115`. The cube-table cap point (pending `fdb1d81e`) has `W = 0.319n` at the same `C` and `L`. The
  group-triple headline has `C = 37,748,736` (−39%) and `L = 95,485,973` (−38%), with `W = 0.330n` within the
  same cap. That lowers `W·C` from `1.98·10^28` to `1.24·10^28` and `W·L` from `4.95·10^28` to `3.15·10^28`.
  `(g, k) = (36, 19)` was chosen over `(71, 18)` (`C` 1.4% lower) because its unranking block (`T = 7,140`) is
  pruned and certified in seconds. At `g = 71` that certificate alone takes about 105 s.

No asymptotic claims are made. All counts are exact: closed forms, and the procedure-defined `Q(g, k)` of §4.3.
