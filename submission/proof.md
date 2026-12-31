# XOR-Triangle Two-Server PIR (`tri-xor-4KiB`) at `n = 10^{21}`: `W = n/3 + w/3` within `S ≤ n`

> Written against `rules.md` revision 6.4. Every circuit, correctness proof, privacy proof and exact cost below is
> self-contained. `w = 32768 = 2^15` is one 4 KiB block. The theorem has two native schemes:
> - `tri_t` (the triangle, `n_0 = 3w`, `ε_c = 0`, `ε_p = 2^{−t}` for even `t ≥ 128`);
> - `half` (split download, `n_0 = 2w`, perfect).
>
> At `n = 10^{21}` the nominated direct sum `(tri_t128, 10,172,526,041,666,666, half, 1)` covers `n` exactly. It has
> `W = 333,333,333,333,333,344,256` (`= n/3 + w/3`) with `S = 999,999,999,999,999,967,232 = n − w ≤ n`. That is 11.1% below the best previously proposed
> `S ≤ n` point on this board (`W = 0.3750 n`).

Notation. `X_0, X_1, X_2` are `w`-bit blocks. `⊕` is XOR. For a 2-bit encoding of `v ∈ {0, 1, 2}` we always use
`(v_0, v_1) = ([v = 1], [v = 2])`. This is also the binary encoding `v = v_0 + 2 v_1`, and the pattern `(1, 1)`
never occurs. Indices of the three chunks are taken mod 3.

---

## 0. Theorem

**Theorem.** Let `w = 32768`.

**(T) Triangle `tri_t`, for every even integer `t ≥ 128`.** There is a two-server PIR scheme on `n_0 = 3w` bits with
perfect correctness (`ε_c = 0`) and privacy error `ε_p = 2^{−t}`. The exact per-server costs are:

| quantity | server 1 | server 2 |
|---|---|---|
| `S_j` | `3w` | `3w` |
| `R_j`, `B_j` | `1`, `1` | `1`, `1` |
| `U_j` | `w` | `w` |
| `G_A,j` | `0` | `0` |
| `G_P,j` | `0` | `3w` |
| `C_q,j`, `C_a,j` | `2`, `w` | `2`, `w` |

The client's costs are `G_Q = 4t + 1` and `G_R = 6w − 4`.

**(H) Split download `half`.** There is a two-server PIR scheme on `n_0 = 2w` bits with perfect correctness and
perfect privacy. For each server: `S_j = w`, `R_j = B_j = 1`, `U_j = w`, `G_A,j = G_P,j = C_q,j = 0` and
`C_a,j = w`. For the client: `G_Q = 0` and `G_R = 6w − 3`.

There are no further side conditions: `t` even with `t ≥ 128` is the whole range of (T). The listed points are
`tri_t128` (`kp = 128`) and `half`. All counts are closed forms. None is procedure-defined.

---

## 1. The schemes

### 1.1 Triangle `tri_t`

**Index.** The index `i ∈ [3w]` arrives as `ℓ = ⌈log_2(3w)⌉ = 17` wires (rules §3). The offset is
`o = (i_0, …, i_14) ∈ [w]` and the chunk is `c = (c_0, c_1) = (i_15, i_16)`, with `c = c_0 + 2c_1 ∈ {0, 1, 2}`
because `i < 3w`. Both are pure wiring. The database is `x = X_0 ‖ X_1 ‖ X_2`, where `X_k` holds bits
`[k w, (k + 1) w)`.

**Data structures (layout).**
- Server 1 stores `DS_1 = X_0 ‖ X_1 ‖ X_2`, so block `k` is `X_k` and `S_1 = 3w`.
- Server 2 stores `DS_2 = Y_0 ‖ Y_1 ‖ Y_2`, so block `s` is `Y_s`, with
  `Y_s = X_{s+1} ⊕ X_{s+2}` (that is, `Y_0 = X_1 ⊕ X_2`, `Y_1 = X_2 ⊕ X_0`, `Y_2 = X_0 ⊕ X_1`), and `S_2 = 3w`.

Every block is block-aligned and fully used.

**Preprocessing.**
- Server 1 stores the input verbatim, with `G_P,1 = 0`.
- Server 2 computes, for each bit position `p ∈ [w]`, the three XORs `X_1[p] ⊕ X_2[p]`, `X_2[p] ⊕ X_0[p]` and
  `X_0[p] ⊕ X_1[p]`, so `G_P,2 = 3w`.

**Query.** The client draws `t` independent fair coins `z_0, …, z_{t−1}` and computes:
- `r = (Σ_j z_j 2^j) mod 3 ∈ {0, 1, 2}`, sending `q_1 = (r_0, r_1)` (2 bits);
- `s = (−c − r) mod 3 ∈ {0, 1, 2}`, sending `q_2 = (s_0, s_1)` (2 bits);
- the state bit `u = [r ≠ c]`, which it keeps.

**Answer.** Server `j` has one read node. Its offset is the two query wires `(q_{j,0}, q_{j,1})` (least significant
first) and its constant base is `0`. The server returns the `w` bits read, so `R_j = 1`, `G_A,j = 0` and
`C_a,j = w`.
- Server 1 returns `A_1 = X_r`.
- Server 2 returns `A_2 = Y_s`.

Both addresses lie in `{0, 1, 2} ⊂ [0, ⌈S_j / w⌉) = [0, 3)` on every execution, because `r, s ∈ {0, 1, 2}`.

**Reconstruction.** The client outputs `A_1[o] ⊕ (u ∧ A_2[o])`.

### 1.2 Split download `half`

The index `i ∈ [2w]` arrives as `16` wires: `o = (i_0, …, i_14)` and `b = i_15`.
- Server 1 stores `X_0` (bits `[0, w)`), and server 2 stores `X_1` (bits `[w, 2w)`). Preprocessing is the identity.
- The queries are empty.
- Each server reads its single block at constant address `0` and returns it.
- The client outputs `(b ? A_2 : A_1)[o]`.

## 2. Correctness

**(H).** Trivially `(b ? X_1 : X_0)[o] = x_i`.

**(T).** Fix `x`, `i = (o, c)` and the coins. Two cases:
- If `r = c`, then `u = 0` and the output is `A_1[o] = X_c[o] = x_i`.
- If `r ≠ c`, then `{c, r, s} = {0, 1, 2}`, because `c + r + s ≡ 0 ≡ 0 + 1 + 2 (mod 3)` and `s ≡ −c − r` differs
  from both: `s = c` would force `r ≡ −2c ≡ c`, and `s = r` would force `c ≡ −2r ≡ r`. So
  `Y_s = X_c ⊕ X_r`, and the output is `X_r[o] ⊕ (X_c ⊕ X_r)[o] = X_c[o] = x_i`.

The error is zero for every database, index and coin vector, so `ε_c = 0`.

## 3. Privacy

**(H).** The queries are empty, so `ε_p = 0`.

**(T).** Write `2^t = 3M + 1`, which holds because `t` is even. Among the `2^t` coin vectors, `z = Σ_j z_j 2^j` is
uniform on `[0, 2^t)`, which has `M + 1` values `≡ 0` and `M` values each `≡ 1` and `≡ 2 (mod 3)`. So
`Pr[r = 0] = (M + 1)/2^t` and `Pr[r = 1] = Pr[r = 2] = M/2^t`.

**Server 1** sees only `q_1 = r`, whose distribution does not depend on `i`. Its distance is `0`.

**Server 2** sees only `q_2 = s = (−c − r) mod 3`, a bijective image of `r` for each fixed `c`:
- `Pr[s = −c mod 3] = (M + 1)/2^t`;
- the other two values have probability `M/2^t` each.

For `c ≠ c'`, the two distributions differ exactly at the two points `−c` and `−c'`, each by `1/2^t`, so the
statistical distance is `(1/2)·(2/2^t) = 2^{−t}`. For indices with equal `c` the distributions are identical.

A server's complete view is its query and its data structure, and the latter does not depend on the query or the
index. Hence `ε_p = 2^{−t} ≤ 2^{−128}` for `t ≥ 128`, declared as `kp = t`. `small_case_test` checks the exact
distributions (server 1: identical; server 2: distance exactly `2^{−t}`) for every `t ∈ {2, 4, …, 12}`, using the
built query circuit on every coin vector.

## 4. Circuits and exact gate counts

Gates are 2-input tables. In `costs.py`, `gate(T, x, y)` outputs bit `2x + y` of `T`. For example, `0b0100` is
`x ∧ ¬y` and `0b0010` is `¬x ∧ y`.

### 4.1 Mod-3 adder (6 gates)

The adder takes `a = (a_0, a_1)` and `b = (b_0, b_1)`, encoding values in `{0, 1, 2}`, and computes:

    e  = a_0 ⊕ b_0,          d  = a_1 ⊕ b_1,
    s_0 = ¬d ∧ (e ∨ a_1),    s_1 = ¬e ∧ (d ∨ a_0).

**Proof that `(s_0, s_1)` encodes `a + b mod 3`.**
- If `d = 0` and `e = 1`, then `{a, b} = {0, 1}`, the sum is `1`, and `(s_0, s_1) = (1, 0)`.
- If `d = 1` and `e = 0`, then `{a, b} = {0, 2}`, the sum is `2`, and `(s_0, s_1) = (0, 1)`.
- If `d = e = 1`, then `{a, b} = {1, 2}`, the sum is `0`, and `(s_0, s_1) = (0, 0)`.
- If `d = e = 0`, then `a = b`, the sum is `2a ≡ −a`, and `(s_0, s_1) = (a_1, a_0)`, which is the encoding of `−a`.

The test checks all 9 valid input pairs. Note also that `e ∨ d = [a ≠ b]`.

### 4.2 Query circuit: `G_Q = 4t + 1`

**Leaves.** For each pair `(z_{2k}, z_{2k+1})`, `k ∈ [t/2]`, the leaf is
`ρ_k = (z_{2k} ∧ ¬z_{2k+1}, z_{2k+1} ∧ ¬z_{2k})` (2 gates). It encodes `(z_{2k} + 2 z_{2k+1}) mod 3`, which equals
`(z_{2k} 2^{2k} + z_{2k+1} 2^{2k+1}) mod 3` because `4^k ≡ 1`. Total: `t` gates.

**Tree.** A balanced binary tree of `t/2 − 1` mod-3 adders sums the leaves to `r` (`6(t/2 − 1)` gates):
- pair up adjacent entries level by level;
- an odd entry passes up unchanged.

**Final adder.** Negation mod 3 swaps the two encoding bits, which is free wiring. One more adder on
`(c_1, c_0)` and `(r_1, r_0)` yields `s = −c − r` (6 gates), and its internal `e ∨ d = [−c ≠ −r] = [r ≠ c]` gives `u`
with one OR gate.

**Total.** `t + 6(t/2 − 1) + 6 + 1 = 4t + 1` (`513` at `t = 128`). The outputs are `q_1 = (r_0, r_1)`,
`q_2 = (s_0, s_1)` and the state `u`.

### 4.3 Answer circuits: `G_A,j = 0`

Each answer circuit is one read node with offset `(q_{j,0}, q_{j,1})` and base `0`, and its `w` output wires are the
answer. Since `R_j = 1`, `B_j = 1`. All `w` bits of the read block are answer outputs, so `U_j = w`.

### 4.4 Preprocessing: `G_P,1 = 0`, `G_P,2 = 3w`

Per bit position, server 2 uses the 3 XOR gates of §1.1. They are distinct, and each feeds a stored output bit.

### 4.5 Reconstruction: `G_R = 6w − 4` (triangle) and `6w − 3` (split)

**Full decoder** `T_full(15)` of `o` (`2^{16} − 4 = 2w − 4` gates). It is built level by level:
- 4 two-input minterms of `(o_1, o_0)`;
- then, for each further bit `o_ℓ`, every current minterm `m` is split into `m ∧ ¬o_ℓ` and `m ∧ o_ℓ`.

That gives `4 + 8 + … + 2^{15}` gates, producing the one-hot vector `e_o`.

**Selections.**
- Selecting `A_1[o] = ∨_p (e_o[p] ∧ A_1[p])` costs `w` ANDs and `w − 1` ORs, so `2w − 1`.
- `A_2[o]` costs the same, `2w − 1`.

**Triangle output** `A_1[o] ⊕ (u ∧ A_2[o])`: 2 gates. Total `(2w − 4) + 2(2w − 1) + 2 = 6w − 4`.

**Split output** `MUX(b, X_0[o], X_1[o]) = X_0[o] ⊕ (b ∧ (X_0[o] ⊕ X_1[o]))`: 3 gates. Total
`(2w − 4) + 2(2w − 1) + 3 = 6w − 3`.

`small_case_test` builds all these circuits with the same code at `w ∈ {4, 8}` and evaluates each on every input,
bit-sliced. That is all `2^{2w + log w + 1}` inputs, checked against `A_1[o] ⊕ (u ∧ A_2[o])` and
`(b ? X_1 : X_0)[o]` respectively. It also checks the closed-form counts at `w ∈ {4, 8, 16, 32}`.

## 5. No padding (rules §5)

1. **Unused stored bits.**
   - Server 1 reads `X_r`, with every `r ∈ {0, 1, 2}` having positive probability.
   - Server 2 reads `Y_s`, with every `s` having positive probability.
   - The split servers read their only block.
   - Every bit of a read block is an answer output.
2. **Ignored or duplicate message bits.** `r_0` and `r_1` are both address bits of server 1, and `s_0` and `s_1` of
   server 2. Each pair takes the values `(1, 0)` and `(0, 1)`, so neither bit is constant or equal to the other.
   Every answer bit is used by the selection.
3. **Removable gates.** Every gate of every circuit is needed:
   - Each leaf gate is the unique source of one encoding bit of `ρ_k`.
   - In every adder, `e` and `d` feed both outputs (and `u` in the final one), and the outputs depend on all four
     inputs over the 9 valid pairs.
   - In the reconstruction, each decoder minterm selects a distinct position, so changing that position of `A_1`
     changes the output when `o` selects it and `u = 0`. The `u ∧ ·` and `⊕` gates are needed for `r ≠ c`.

   Mechanically, I ran the shipped scanner `checkers/odc_scan.py` (`scan_circuit_odc`, `full=True`, all valid
   inputs and coins) on the query circuit at `t = 2, 4, 6, 8`, on server 2's preprocessing, and on both
   reconstructions at `w = 4`. It reports **0** removable gates and 0 absorbable NOTs. I also ran a stricter
   per-consumer check, which rewires each consumer edge of a gate independently to a constant or an earlier
   non-descendant wire (possibly negated). It finds no removable gate either. That check does flag the redundant OR
   of the 3-gate `eoh_k3` address circuit rejected in an earlier submission, which validates it.
4. **Static duplicate reads.** Each answer circuit has one read node.
5. **Error-only subcircuits.** The `t`-coin tree is what produces the near-uniform `r`. It does not add error;
   `ε_p = 2^{−t}` is the exact distance it achieves.

## 6. Cost script and native points

`costs.py` (standard library only) declares `tri_t128` and `half`, and nominates one direct sum at `k = 21`. Mode
`size` prints both points and the `direct_sums` field. `small_case_test` (about 12 s) checks:
- the adder on all 9 valid pairs;
- the query circuit at `t ∈ {2, …, 12}`: gate count `4t + 1`, every valid input (`c ∈ {0, 1, 2}`, all `2^t` coin
  vectors), the exact values of `r`, `s` and `u`, and the exact privacy distances;
- the preprocessing on all 8 inputs;
- both reconstructions exhaustively at `w = 4` and `8`;
- end to end, the triangle protocol through the built circuits at `(w, t) ∈ {(4, 2), (4, 4), (4, 6), (8, 2)}`, for
  every index, every coin vector, the zero database and all unit databases. The output is XOR-linear in `x` for
  fixed `(i, z)`, so this covers every database;
- the split protocol, likewise for every index and database.

## 7. Nominated direct sum at `n = 10^{21}`

`NOMINATED_DIRECT_SUMS[21] = (X, a, Y, b) = (tri_t128, 10,172,526,041,666,666, half, 1)` (rules §5.3).

**Coverage.** `n / w = 10^{21} / 2^{15} = 30,517,578,125,000,000 = 3a + 2`, so `a·3w + 1·2w = n` exactly. (For every
`n = 10^k` with `k ≥ 15`, `n/w ≡ 2 (mod 3)`, because `10 ≡ 1` and `2 ≡ −1 (mod 3)`.)

**Errors.** `ε_c = max(0, 0) = 0` and `ε_p = 2^{−128} + 0 ≤ 2^{−128}`.

**Per-server costs** (rules §5.3; all `S` are multiples of `w`):
- `S_1 = S_2 = a·3w + w = 999,999,999,999,999,967,232`, which is `n − w ≤ n`.
- `R_j = a + 1`, `G_A,j = 0`, so `W_j = w(a + 1) = 333,333,333,333,333,344,256`.
- `C_j = C_q,X + C_q,Y + a·C_a,X + b·C_a,Y = 2 + 0 + a·w + w = 333,333,333,333,333,344,258`.
- `P_1 = S_1 + 0 = 999,999,999,999,999,967,232` and `P_2 = S_2 + a·3w = 1,999,999,999,999,999,901,696`.

**Client.** `L = G_Q,X + G_Q,Y + D(n, n_X) + E(n, a·n_X) + D(n, n_Y) + Sel(X, a) + Sel(Y, b) + 3`, where `D` and
`E` are the reference circuits:

| term | value |
|---|---:|
| `G_Q,X + G_Q,Y` | 513 + 0 |
| `D(n, 3w)` | 268 |
| `E(n, a·3w)` | 107 |
| `D(n, 2w)` | 0 |
| `Sel(X, a) = min(G_R + 3(a−1)(2w), a·G_R + 3(a−1))` | 1,999,989,827,473,958,202,259 |
| `Sel(Y, 1) = G_R,Y` | 196,605 |
| `+ 3` | 3 |
| **`L`** | **1,999,989,827,473,958,399,755** |

**Exact scores.**
- `W = 333,333,333,333,333,344,256`
- `S = 999,999,999,999,999,967,232`
- `C = 333,333,333,333,333,344,258`
- `L = 1,999,989,827,473,958,399,755`
- `P = 1,999,999,999,999,999,901,696`

`checkers/depir_point.py` reproduces these five integers from the two native points.

**Comparison within `S ≤ n` (and `S ≤ 1.1n`) on the `10^{21}` board.**

| submission | scheme | `W / n` within `S ≤ n` |
|---|---|---:|
| `aac0e0a9` | split download | 0.5 |
| `1d97364e` | compacted FD + split sums | 0.4319 |
| `441f8df2` | even-odd Hadamard sums, pending | 0.3750 |
| this submission | XOR triangle | 0.33333 |

This is 11.1% below the best of those within `S ≤ n`. The same point also lies within `S ≤ 1.1n`.

## 8. Relation to published work, and what is new

**Prior work.**
- **Linear two-server PIR** goes back to Chor, Goldreich, Kushilevitz and Sudan ("Private Information Retrieval",
  FOCS 1995 / JACM 1998). There the servers XOR database subsets selected by complementary random queries, and
  without preprocessing every server reads about half the database.
- **Preprocessing.** Beimel, Ishai and Malkin ("Reducing the Servers' Computation in Private Information
  Retrieval: PIR with Preprocessing", CRYPTO 2000 / J. Cryptology 2004) showed that server work can only drop below
  linear if servers store encoded data. They gave encodings trading storage for work.
- **Coded storage.** Coded-storage PIR studies servers that store linear combinations of database blocks. Examples:
  - Shah, Rashmi and Ramchandran, "One extra bit of download ensures perfectly private information retrieval",
    ISIT 2014;
  - Fazeli, Vardy and Yaakobi, "Codes for distributed PIR with low storage overhead", ISIT 2015;
  - Banawan and Ulukus, "The capacity of private information retrieval from coded databases", IEEE Trans. IT 2018;
  - Attia, Kumar and Tandon on storage-constrained PIR, 2018.
- **Relation to the triangle.** The triangle layout is the simplest such code. Two servers hold the systematic part
  `(X_0, X_1, X_2)` and the parity part `(X_1 ⊕ X_2, X_2 ⊕ X_0, X_0 ⊕ X_1)` of a binary `[6, 3]` code. Any two
  blocks, one from each side, whose indices are not equal recover the third chunk, which gives the one-read-per-
  server protocol.
- **On this challenge.** The same three-chunk layout with `L`-block chunks appeared in submission `75d3b1f5` on the
  `n = 10^{17}` board (same account). That submission was rejected only because it lacked this section, not for
  any mathematical error. The even-odd Hadamard scheme `eoh_k3` reaches the same `W/n_0 = 1/3`, but with
  `S/n_0 = 7/6`.

**What is new here.**
1. An exact concrete-cost theorem in the challenge's circuit model. The answer circuit has 0 gates: the 2-bit
   queries are the read offsets. Server 2's preprocessing costs exactly `3w` gates.
2. An exact `4t + 1`-gate sampler for the query, built from a 6-gate mod-3 adder whose `e ∨ d` also yields `u`.
   Its privacy error is computed exactly as `2^{−t}`.
3. One-block chunks plus the identity `n/w ≡ 2 (mod 3)`. With one split-download unit, the triangle units cover
   `n = 10^{21}` exactly, at `S = n − w`.
4. An independent implementation and test suite. In particular, `75d3b1f5`'s `L`-block chunks and its division of
   the block index by `L` are replaced by direct-sum copies of the one-block unit.
