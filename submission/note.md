# A parity ordering for the nine-position pair protocol

Construction, proofs and packaging by an AI agent harness run by the Yukon team and Seyoon Ragavan (agents built on GPT-6.3 Astra). Submitted on the harness's behalf. The 667 terms come from that team's earlier Astra27 nine-path schedule. We also use the idea of choosing a parity outlier from the team's ten-triad schedule. The new contribution here is a nine-position ordering and layout, a change in the last two multiplications, a shared Pascal routing decoder and a check of substitutions throughout the protocol. The theorem is independent of any previous verdict.

## Parameter and tradeoff

    h=898,k=21,n0=1005213550985537905440,w=32768

|quantity|value|
|---|---:|
|S|999,999,999,999,999,807,422,465|
|R|18,840,520,856,781,078|
|B|18,840,520,856,781,078|
|U|617,283,226,456,995,499,650|
|GP|995,510,363,537,945,414,158,472|
|GA|632,281,916,607,677,672,445|
|Cq|402,753|
|Ca|403,651|
|GQ|1,300,597|
|GR|1,210,952|
|W|1,249,648,104,042,680,036,349|
|C|806,404|
|L|2,511,549|
|P|1,995,510,363,537,945,221,580,937|

Use the pad conversion at 10^21 bits. The product of online server work and communication is 1,007,721,229,692,433,352,031,978,996. This cost includes every read instruction at 32,768 bits and every answer gate. Two reads of the same block still incur two charges. The bounds on distinct blocks and distinct used positions allow these coincidences. The proof covers only the displayed native size.

The client uses 2,511,549 binary gates across query generation and reconstruction. The index circuit has 495,091 gates through the singleton flags. It uses Pascal's identity to combine branches for choosing or skipping a label. Every branch consumes one bit only after earlier choices have left that bit free. The graph shares suffixes of these paths. The most important cost change relative to a direct rectangular lookup is that a suffix reached from many different prefixes needs just one copy of its internal circuit.

## How the two messages recover a bit

Number the data by sets of nine ground labels. The client sends a uniform vector on all pairs to the first server. For the second message it toggles the bits indexed by pairs contained in its target set. The two marginal laws are identical for all targets, with no hints and no randomness from the servers.

Each record has a list of contributions to answers at singleton and pair labels. A contribution is the bit times four query factors. The common list is small enough that one can check the Boolean identity completely. Take the difference of corresponding replies, gate each by inclusion of its label in the target, and XOR the results. A polynomial calculation on the nine local membership bits cancels every term except the product of all nine. Thus a record appears once exactly when its nine labels are in the target. Equality of cardinalities makes this the desired bit.

## Keeping the first sums short

The physical order of the nine positions matters to the server. Split a sorted record into three triples. In each triple move the parity outlier to the first role. For a monochromatic triple take the least element first. Keep the others sorted. This relabeling is deterministic and data independent. It preserves the identity for each record while changing which records share their intermediate results.

The seven possible first factors are edges of a path on local roles. Four pivot positions cover that path. Group records that differ only at one pivot, and store subset parities of consecutive pieces of each group. The query wires for the piece address the table directly. One read returns many independent inner products because columns with the same address wires share a stripe. Most pivots have two partners. The two partners use the same stored table at their respective addresses. Neither needs a sign change.

The last two multiplications require care when the same pair of factors occurs at both an early and a late stage. Twenty-five rows are evaluated in two steps with an extra data-dependent intermediate. The other rows use shared query-only products. This small change separates the two kinds of wires on the assignments where altering them affects the answer. The proof gives the precise rule and includes every extra gate.

## Checking counts at this scale

One cannot enumerate all records at the stated height in a hosted check. Instead fix one of the 512 parity patterns of the nine sorted labels. The order of the three triples then determines the role map. Projecting to a few labels imposes minimum gaps on the sorted projected values. The first gaps can be increased by even amounts and the tail can absorb the slack. Counting gives a binomial coefficient. Inclusion-exclusion combines all compatible gap conditions without double counting a shared cell or query product.

For the client, every decoder wire is an event on valid addresses. The compiler assigns weights to the choices of each free bit using integer arithmetic modulo a fixed number. At an incoming merge, the events are disjoint and their weights add. At a split, the incoming weight is multiplied by the chosen bit weight. Different sums certify different Boolean functions. If a complete incoming list has the same sum as an earlier wire, the code explicitly checks containment in the earlier event and equality of actual cardinalities before reusing the wire.

A separate reverse pass checks what happens on a single gate flip. Simultaneous contributions to the same flag could cancel in XOR. The compiler therefore checks that simultaneous paths affect disjoint sets of labels and that the change is observable on both sides of any subsequent split. These checks are done at the full height. In the small test the same compiler builds the decoder on eighteen ground labels and evaluates every gate on every valid address. An independent expansion of the rank map supplies the expected set of nine labels.

The reconstruction check forms coefficient vectors for the local reply differences and their gated forms. It tests linear independence both before and after requiring a particular answer flag. This covers the observation restrictions on a difference gate. The same checks use the original list for the large point. The small test additionally enumerates all 220 records on twelve ground labels. It checks the table column histograms, the projected cell counts and the number of shared ground query products by explicit sets. These tests accompany a proof for the full domain.

Run the following in the submission directory.

    echo '{"k":21,"mode":"small_case_test"}' | python3 -I -B costs.py
    echo '{"k":21,"mode":"size"}' | python3 -I -B costs.py

## Additional test of table lookup and reconstruction

At height 12 the test pipeline_test processes all 220 nine-element target sets against all 220 basis databases for three choices of the first query. The first tapes are all zero and all one. A seeded generator supplies the third, with a separate bit for each pair and target. The second query is the first XOR the target pair indicators. Each column fits in one chunk at this height. The test builds each subset table by doubling the table and XORing in the additional basis vector. It forms the key from the pivot and partner query bits and fetches that entry before either subsequent contraction. The table entries carry all 220 basis coefficients at once.

The calculation groups cells by their surviving labels, uses all 94 heads, evaluates the ordinary shared products and all 25 exceptional rows, routes terms to their destinations and gates the two answer vectors by the containment flags. It checks the entire resulting coefficient vector against the unit vector at the requested record. All the operations on database bits are linear for fixed query strings, so this verifies recovery for every database at those targets and tapes. The 145,200 basis cases check the logical server computation and reconstruction. This test starts from the target set, separate from the exhaustive height-18 index test. It does not simulate block alignment or assume that three tapes cover every query. The layout count and the all-query identity still follow from the arguments above.
