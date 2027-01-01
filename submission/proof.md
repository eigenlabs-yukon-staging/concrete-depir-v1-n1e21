# Nine labels with parity-ordered tables

## Statement

I claim exactly the following native tuple for the 10^21 challenge. Use one pad conversion. The counts apply on the full native domain. Write h for the ground size, w = 32,768, Q = binom(h,2), A = Q+h and n₀ = binom(h,9).

    h=898,k=21,n0=1005213550985537905440,w=32768

Both servers have the same costs. B and U below are upper bounds. The gate counts, communication, read count and allocation are exact. The client has no hint and uses Q independent uniform bits. Both error parameters are perfect. The data structure is independent of the target, neither server uses coins and the exchange is one round.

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

The index circuit uses a shared directed acyclic graph of subset choices. Its support calculations are checks in the compiler, with no arithmetic on weights in the deployed protocol.

## Local identity and protocol

All arithmetic on bits is over the binary field. The record labels are all nine-element subsets of the integers from 0 through h−1. The next section gives a bijection with the binary indices. A target H has containment flags E_i for the singletons and E_ij = E_i E_j for the unordered pairs. Send the original random bits Y to server one and Y XOR the vector of pair flags to server two, in lexicographic pair order. Retain both kinds of containment flags. Each server sees a uniform pair vector for every target.

Give a record D its local roles as follows. Split its sorted list into three consecutive triples. In each triple select the parity outlier, or the smallest member if monochromatic. Write the selected label first, followed by the other two in increasing order. Assign the three reordered triples respectively to roles (1,0,8), (3,2,4), (5,6,7). A mask is a bit set of roles numbered from zero. Its image in D is the corresponding set of ground labels. For each row r and destination mask a in the finite list TERMS of costs.py, add the record bit times the product of the four query bits at the images of the masks in r to the answer at the image of a. The answers are the A coordinates, singletons first, then pairs, in lexicographic order within each class.

XOR corresponding replies, AND with their respective containment flags and take a left XOR fold in answer order. Thus GR = 3A−1. To check correctness fix D. Write λ for its nine membership bits in H. The local query variables y at server one change to y_e XOR λ^e at server two, where superscripts mean products. For each (r,a), expand the difference after gating by λ^a. The all-y term cancels. A proper subset T of r leaves the y variables in T and the product on the union of a with all pairs outside T. Duplicate λ variables collapse. The exact finite calculation in algebra() toggles this key for each of 667 times 15 choices. Just the empty T and union 511 survive. Thus D contributes exactly when D is contained in H, equivalent to equality. This proof uses no independence between different records.

The list is the seven-edge-path certificate from our team's earlier Astra27 nine-path work. We retain that local identity and change the ordering of records for contractions, the physical tables, the use of only positive query literals, some terminal factorizations and the entire client decoder. The parity rule develops the team's three-pivot ordering in ten-triad. The proof and data here require no previous result.

## Pascal routing decoder

There are I = 495,091 gates through the singleton flags. This is a procedure-defined count. The compiler route_check uses binary gates only. It checks all the distinctions and reachability conditions below on the actual height. Constants in the compiler, block metadata and labels of wires are public descriptions. There is no uncharged evaluation by the client.

### The rank bijection

A block at level d represents exactly 2^d lists. Describe it by a pair (a,j) consisting of a tuple of labels common to all choices on entry, and either a pointer j to an ordered branch or a null pointer for a unit block. Concatenate a to the list being constructed and, at a branch of level d, use bit d−1 of the rank to choose one of two children at level d−1. Zero goes left. The children have their own common labels. Every path specifies one list.

Here is the full algorithm of build, using mode two. Store one block per set bit of each binomial coefficient. Begin with the empty list for zero elements and empty collections for positive sizes. For m from zero to h−1 make the next row, keeping size zero unchanged. For each size j from one through nine take all the old size j blocks, followed by the old size j−1 blocks with m prefixed to their entry tuples. These disjoint collections are the j-subsets of the first m+1 labels by Pascal's identity. Process their levels in increasing order with an initially absent carry. At a level gather, in order, the old skip block if present, the prefixed take block if present, then the carry if present. If there are one or three items put the last in the new row at this level. If two remain, create a fresh ordered branch on those two as the carry for the next level. Otherwise clear the carry. Continue until all levels and carries are exhausted. Branch IDs are given in creation order. Thus the final size-nine row represents every desired set exactly once.

To connect these blocks to the ordinary unsigned rank, put r=floor(log₂ n₀), q=n₀−2^r. On the native domain the low r bits give u in [0,2^r). The high bit r exists as both choices exactly for u<q and is forced zero elsewhere. In inputmap start with the full interval of residues. At a dyadic interval of length 2^d crossing q, split on bit d−1 and recurse on both halves. In an interval wholly below q, split first on bit r and leave a slot of level d on each side. At or above q leave a single such slot. In all cases a slot of level d still has the low d bits completely free.

In match, go from the largest level down. Match as many available subset blocks as possible to slots at that level. Split surplus subset blocks into their two children, prefixing the parent's entry tuple to each. Split surplus slots by the next low-word bit. Use the lists in the code, popping from the end of the block list into the assignment list, appending split children from remaining blocks in list order, left before right. Reconstruct the input tree in zero-first depth-first order. At a slot take the last assignment of its level if available and otherwise split the slot recursively. Total volumes agree and the count of unmatched slots per level is fixed before descending. Hence at unit size every item matches. This defines the order of the database. In particular no arithmetic rank converter is used at query time.

### The emitted gates

Start with the true root, and represent its first two children by the two literals of the tested bit. For each further split of signal z on bit b emit z AND NOT b, then z AND b. All literal polarities are absorbed in two-input truth tables. At an assigned block send its incoming signal to the term list of every entry label, then also to the incoming list for its branch pointer if nonnull. Traverse the input tree in zero-first depth-first order, computing both split gates before either subtree. Visit the stored branches in reverse creation order, skipping empty incoming lists. Combine the incoming signals by an XOR fold, split the result on the branch's specified bit and send each child signal as above, left first. Finally fold each label's term list by XOR in increasing label order, with the fold ordering rule below. A list of one uses its existing signal.

For a valid index exactly one route is taken. In particular arrivals at a branch are disjoint and different emissions of one label are disjoint. The XORs compute their unions. Branches consume only still-free low bits. The result is exactly the singleton vector of the decoded set. Form every pair by AND and then combine with the independent coins. Thus GQ = I+2Q. The first two opposite root literals are two compiler references to one input. I counts every later emitted gate exactly once.

### Exact distinction of wires

Use a sum of weights on valid addresses to distinguish Boolean supports. Take arithmetic modulo p = 2^61−1. Assign lower bit i weight v_i = 37^(73i+59) mod p for one and 1−v_i for zero. Independently weight the top bit the same way if u<q, and give its forced zero weight one otherwise. Multiply along a path. Total mass is one since the two options of each free bit sum to one. The signature of a signal is the sum of the weights where it is one. This is a one-sided test of inequality. No assumption about collisions or primality is needed. Functions equal on all addresses must agree in this test.

A split multiplies the incoming signature by the corresponding two weights, since all bits still to be tested on that path are free with precisely these factors. Fold signatures add by disjointness. Simultaneously count actual support sizes, using the exact path volumes in the initial tree and equal halves afterwards. The top input signature sums the high children of splits testing that bit. The other input signatures are v_i. Complementing a signal replaces its signature by one minus the signature.

The compiler stores all signatures, beginning with the true root. It uses the following ordering and reuse conventions.

1. Before an incoming fold, if its full signature already occurs, use that earlier signal only after checking equal support size and proving containment. Walk backwards from every summand, stopping at the earlier signal. Follow the single route parent of a split child and both summands of a merge. All paths must stop at the named signal, with any lower ID reached before it a failure. Thus each incoming event implies the earlier event. Equality of sizes proves equivalence independently of the signature. This reuse occurs 2 times. The code checks that no label fold uses this shortcut.
2. For ordinary folds start with arrival order, applying one shuffle first on label folds. Test cumulative sums from the second term through the last against earlier signatures of either sign. If any collide shuffle and retry, up to 64 trials, failing on exhaustion. Use the single common seed 95. A shuffle visits indices i from length−1 down through one, updating the seed to (1664525 seed+1013904223) mod 2^32, then swapping indices i and seed mod (i+1). Emit the passing left fold. The subsequent insertion checks include comparisons within the fold.
3. The run checks all built gates have distinct signatures from one another and from both polarities of inputs, constants and other gates. The two literal references to the first tested input are the sole intentional exception. Pair flags are distinct from one another by extending one pair to a target avoiding another. Their support sizes are all binom(h−2,7), less than half the domain. The code checks that neither this size nor its complement occurs among the rank wires or index literals. Independent coins separate all final XORs and their own raw inputs since each pair flag varies.

### Observation on every address

To see why the differences suffice for wire substitutions, the compiler additionally propagates a set of possibly affected membership coordinates and a Boolean guarantee of a nonempty change. Start at every term in a label fold with that singleton change, unconditional because of the XOR path. Combine simultaneous effects only when their possible coordinate sets are disjoint, verified at every addition including the initial terms. Take the union of their sets and the OR of their guarantees. For a merge gate transfer the resulting effect unchanged to both operands. For the two children of a split take the union of their possible sets and the AND of their guarantees, and transfer that to the common route parent. Exactly one of the two children flips when that parent flips. This reverse pass acts on the actual wiring after reuse. A split's controlling bit is always a raw input, never affected by an internal flip. Induction through this XOR and controlled-routing circuit proves the test even when paths reconverge. The code verifies a guaranteed change for every routing gate. Every final label fold gate has a direct XOR path. Any change to a weight-nine vector changes some pair product because its ones are recovered as endpoints of the active pairs. Each pair AND has an unconditional path to a message. Thus every emitted gate is live, and a replacement by any distinct signed non-descendant or constant changes an output on some valid assignment.

The small test at h=18 uses the very same compiler including the reuse checks. It expands the rank bijection independently into all lists, proves uniqueness and cardinality, then evaluates every emitted routing gate bitwise on all 48,620 valid indices and compares the singleton outputs. The compiler checks the same invariants at the stated native height. Pair multiplication and independent coin XORs have direct counts and do not enter I.

## Reconstruction wire test

Use the local variables above and fix one nonzero data bit at D. Write Δ_j for the local difference at destination j and G_j for its product with the containment flag. The same expansion as above before or after including j gives their multilinear coefficients. The code uses a block of 512 λ coefficients per y monomial. There are 1,276 such blocks. Ordinary binary elimination in algebra() checks that the 90 functions Δ_j,G_j have rank 90. For each j it also sets the membership bits of j to one by merging coefficients that differ only there. On that domain Δ_j is nonzero and different from each other Δ, and the 45 G columns have rank 45. These are finite integer identities, with XOR for adding rows and highest-bit elimination. Every local membership pattern extends to a target since h≥18. All local y assignments are available.

Consequently the global differences and gated terms are linearly independent. Restrict any relation to one record at a time. Its local labels have distinct images, the other coordinates vanish, and every destination occurs. This separates every gated term and running XOR prefix on the unconditional observation domain. For a difference at t, restrict to targets containing t and a record containing t. It becomes the local G at t. The restricted tests distinguish all other differences and all non-descendant sums, which omit its own gated term. Raw answers have degree four in y on a record containing their output label even after the shift, whereas differences and decoder sums have degree at most three. Zero data distinguish complements, and the database can be varied with all data-independent wires fixed. Each difference propagates if its flag is true, and every subsequent gate has a single XOR path to the output. This proves the reconstruction test on honest executions.

## Server schedule

Group the terms by row, retaining the destinations of each row. A free pair touches neither the other three masks nor any of those destinations. Let f be the smallest free pair among the seven edges of the path 0,1,…,7 and g the smallest other free pair. Put the remaining two masks l,t in increasing order. The finite list has 601 rows and 94 distinct ordered heads (f,g), with 94 distinct unordered heads. Both choices exist for each row, as checked by schedule().

For a set Z of deleted roles let P(Z) count the distinct assignments of all surviving roles among the records, retaining role names. A cell is one such assignment. The schedule first sums data times the f literal by cells deleting f. For each head, multiply these sums by the g literal and sum by cells deleting f∪g. At each of these cells the remaining two literals and every destination are fixed. These are valid distributive operations since the dropped roles are free. Each sum here and below is a left XOR fold with no gate on its initial term. Use lexicographic order of role tuples, masks and cells unless specified otherwise.

### Tabulating the first factor

For f use the unique odd endpoint p, called its pivot. For each p in 1,3,5,7 a column fixes all roles except p. Order its s feasible labels increasingly. It is used for two f choices when p is 1,3,5 and one when p is 7. Split the s labels into K consecutive chunks with lengths as equal as possible, longer first. For each chunk store every subset parity of the data bits of that column in the chunk. Query by the unchanged bits pairing the pivot labels with the partner. The returned bit is precisely the desired partial sum. In forming each f cell, fold all such returned terms landing there.

The following gives the exact number N of columns and an upper bound H on address groups for each type (p,s). Columns grouped together have identical lists of pivot and partner labels. Counts add over all contributions to a type.

* For p = 1,3,5 let m count the possible integer labels in the entire triple's interval between the adjacent outside labels, using sentinels −1,h at the ends. Take 3≤m≤h−6 and e=h−m−1. At offset i of the smaller retained member in this interval, 0≤i≤m−3, its larger companion has v=floor((m−1−i)/2) choices because they must have equal parity. For the pivot all earlier labels work and of the later labels exactly those of opposite parity work. Thus s=m−1−v. For each of the v choices there are binom(e,5) completions. For an extreme triple one adjacent boundary is fixed and five labels remain. For the middle triple sum binom(y,2) binom(h−z−1,2) over adjacent exterior labels y,z with z=y+m+1. This is the same binomial by choosing five labels with the middle one marking the boundary. Hence add v binom(e,5) to N. For the middle triple both partners are its companions and there are e−4 possible boundaries. Add v(e−4) to H. For an extreme triple the single external partner is in the middle triple, with at most e choices besides the known boundary. Add ve to H.
* For p=7 fix role 6 at label i from 6 through h−3. The possible right companions are exactly the larger same-parity labels, so s=floor((h−1−i)/2). If role 5 precedes i, choose it and the six earlier labels in binom(i,7) ways. Otherwise role 5 must have the opposite parity, with floor((h−i)/2) choices and binom(i,6) earlier sets. Add this sum to N and one to H. Only i is needed to identify all query wires.

The code checks that sum_s sN = n₀ separately for each pivot. For each type put H' = min(N,H) and J = H' + floor((N−H')/w). This is an attainable number of stripes. Indeed the actual groups, ordered by lists of labels, require at most this many on packing w columns per stripe. For group sizes d_i the minimum equals the number of groups plus sum_i floor((d_i−1)/w). Our bound is monotone in the number of groups and does not exceed N. Split groups further up to J, giving earlier groups extra stripes first and distributing columns in each group as evenly as possible, larger stripes first. For (7,1) increment J by one, reserving a single column from the last nonsingleton stripe as a final stripe. Such a stripe exists because the original J<N there.

A chunk's key is the query bits in pivot-label order, first least significant. Reserve one block per subset for that stripe and chunk, placing one result bit per column from offset zero. Enumerate by type, stripe, chunk, then increasing key, except that the reserved final stripe comes last. The offset wires are the key itself with a fixed base equal to the number of preceding blocks. No arithmetic gates are used. Every key is possible. Omitted suffix bits of interior blocks are alignment gaps, written zero. Removing a gap bit would force the next entry to straddle a boundary. Truncate the last block after its one result bit. Every returned column position feeds its fold even on a row whose parity happens to be zero.

For s=dK+r with 0≤r<K write T(s,K)=(K+r)2^d. Allocate K by the following fixed finite rule. Begin at ceil(s/10). List all potential changes from i to i−1, down to ceil(s/14) as final count. Put E=J[T(s,i−1)−T(s,i)], and V=u(N+wJ) for u partners of that pivot. Visit these changes in decreasing lexicographic order of (V/E,i,p,s,E), using exact rational comparison. Accept when i is still current and the new total block count times w is at most 10^(21+3). The initial allocation fits. This is a public layout decision with no adaptive query dependence.

Over types the exact costs and charged upper bounds are

    S = (sum JT − 1) w + 1
    R = sum uJK,   B ≤ R,   U ≤ U* = sum uNK
    GP = sum N(T−K−s).

Here R counts every read, including both reads of a shared stripe chunk. The bounds in the emitted tuple are R and U*. For GP form every nonsingleton subset by XOR of its last record and the preceding subset parity. Singletons are raw and the empty subset is zero. Any support of size at least two identifies the pivot as the sole varying role, hence the column and its chunk. These gates are shared within each subset table and never duplicated. Each drives a stored output, and zero and basis databases separate it from all other possible linear wires and complements.

### Last two factors and exact cost

For a row (f,g,l,t) call the residual {l,t} exceptional if it is also an unordered head. In the order of first occurrence of the original row in TERMS, for each exceptional row choose the first x from l,t such that the unordered triple {f,g,x} is unused and reserve that triple. There are 25 exceptional rows and this greedy rule always succeeds. Multiply the two-factor cell first by the x query bit, then by the other residual bit. For all other rows first multiply the two ground residual query bits, sharing this product globally, then multiply the cell by this product. Let V denote the number of distinct shared query products. Route each resulting term to all its specified answers.

For each pair answer place a term routed only to that answer first, choosing the lexicographically earliest, then the remaining terms in order. Such a term exists for every local pair, checked by algebra(). For singleton answers use lexicographic order. No row can serve two singleton destinations because four pairs miss at least one role and a singleton destination must supply it.

The exact gate count for answering is

    GA = U* − sum_f P(f)
         + sum_heads [2P(f) − P(f∪g)]
         + sum_rows [1 + destination_count + exceptional_indicator] P(f∪g)
         − A + V.

The first sum accounts for all columns returned to the f folds, including repeated reads. The next includes one AND per f cell and one XOR per summand beyond the first in its new cell. The last sum charges terminal gates and all routings, subtracting one initial term per output.

### Finite formulas for P and V

For P keep the roles not deleted. For V keep the distinct roles incident to the two residual factors of a nonexceptional row. Sort the k kept ground labels. In the first count their signature is the ordered list of role names, within the specified deletion mask. In the second it is the unordered pair of edges on indices in the sorted list. Also retain the parity of each kept ground label. Equal signatures with the same k ground values represent exactly the same object.

For each of the 512 parity words in sorted record order form the least increasing sequence of nonnegative labels of those parities. Reorder its triples. For each applicable object above record the gaps before, between and after the k kept labels in that least sequence, stopping the final gap at the last of the nine labels. These are lower bounds. With the prescribed kept parities they are also sufficient. Fill hidden positions in each interval greedily with the required parity. The first k gaps may expand by arbitrary even amounts, and the final gap by any nonnegative amount since the last omitted suffix needs only to fit.

For a gap vector b with total d the number of possibilities is zero if h<k+d, otherwise

    binom(floor((h−k−d)/2)+k,k).

This counts the k nonnegative half-increments with sum at most floor((h−k−d)/2). For each signature and parity take the union of its gap conditions by inclusion-exclusion. Intersections use coordinatewise maxima. In the code, adding one vector adds its own coefficient one and subtracts each old coefficient at the corresponding maximum. Dominated vectors may be discarded. Sum over signatures and parities. These are closed finite counts of projections and of shared products. No extrapolation or sampling is involved.

## Server wire proof

All local query edges except (2,5) occur, checked by algebra(). Every ground pair occurs as a used edge. Choose seven further labels in one of the three surrounding gaps, possible since h≥23. Both given labels then avoid the middle triple and hence role 2. All local destinations occur, the two query messages are each internally independent, and every query coordinate affects a nonzero record coefficient by distinctness of the row monomials. A reconstruction gate uses every answer on a possible target.

Consider each record separately, over freely chosen positive query bits. Every data wire through the terminal multiplication has, on that record, either zero coefficient or a single squarefree monomial of degree one through four. Before the final routing every fold combines disjoint record sets. The four factors of a row are distinct. For a given record the single factors, unordered two-factor heads, reserved triples and complete rows are unique at their respective stages. A monomial built at one stage may of course be propagated through nested XOR sums, but the sums with that coefficient on a given record then form one chain with strictly increasing record support.

The routed answers and their partial sums are distinguished in the basis of (record, four-factor row). Each pair fold contains its private first term. Distinct singleton folds have disjoint supports. Folds increase strictly and omit no terms. This separates even the intermediate sums across different answers. All these XORs have an unconditional path to their own output. Each terminal term also has such a path. Other data gates have lower degree, and zero data distinguish data-independent alternatives and complements.

Here is a stronger observability argument for the earlier data wires. Fix one such wire of degree d≤3, a record in its support and any row extending its monomial M through that wire. Write F for the set of the row's remaining factors. Turn on the query bits of F, leave arbitrary the bits of M and set all others to zero. At an output of that row the tested wire is observable for every such choice. Indeed, its continuation is independent of the factors of M. The removed roles are absent from every remaining factor on the path. Other continuations through that wire would need another set of 4−d factors disjoint from M and contained in F. Equality would be the same row, with only one route to that output. Thus a flip propagates once. The same argument covers useful read bits and partial folds. A zero database excludes complement and query-only alternatives by comparison with the singleton database at the same query.

A substitute with one monomial on the chosen record must contain M and use only variables of the extending row, by varying all M bits in the preceding test. A degree-four routing sum giving one when exactly this row is on must contain the very same term for that record, hence descend from the tested wire. For d=1 no additional variable is common to all extensions of any first factor. For d=2 any reserved triple containing that head and a variable common to every extension is built from that same ordered head. Both statements are checked in routing(). For d=3 only the degree-four case could be longer. An equal-degree substitute therefore needs exactly the tested monomial on every supported record, which by the chain property makes it the same wire or a descendant. A missing read cannot be repaired coordinatewise either. Stripes have nonempty columns, different chunks have disjoint address ranges, and the two partner lists on a shared chunk are different sets of independent query bits. There is no static duplicate.

Finally consider a shared query product on two ground bits. Pick a record, row and output using it. Set the other two factors of this row to one and all other query bits except the tested two to zero. Use the singleton database on that record. The gate is observable for all four settings of the tested bits. Any other use on this record needs another disjoint pair of factors, and the active pair with these same two tested bits specifies a unique row. A single monomial substitute on this domain must contain both tested variables. No other query-only product does. A two-factor data monomial cannot contain them together on this record because the residual is nonexceptional. No reserved triple contains a nonexceptional residual pair either, checked in routing(). A complemented positive monomial cannot be their AND by monotonicity. A degree-four wire vanishes when just the two fixed variables are on, ruling out its complement. For its positive form to work with all four on it would have to include the identical row and hence be a descendant. This completes the comparison with signed alternatives, constants and unrelated wires.

## Verification scope

The finite sums give the counts directly. The independent small check enumerates all nine-subsets of a twelve-label ground set, tabulates column lengths, projections and distinct terminal query products, and compares to the formulas. The shift and rank checks use the full local list, whose size is independent of h. All claimed protocol and wire properties above concern only the indicated native tuple.

## Additional test of table lookup and reconstruction

At height 12 the test pipeline_test processes all 220 nine-element target sets against all 220 basis databases for three choices of the first query. The first tapes are all zero and all one. A seeded generator supplies the third, with a separate bit for each pair and target. The second query is the first XOR the target pair indicators. Each column fits in one chunk at this height. The test builds each subset table by doubling the table and XORing in the additional basis vector. It forms the key from the pivot and partner query bits and fetches that entry before either subsequent contraction. The table entries carry all 220 basis coefficients at once.

The calculation groups cells by their surviving labels, uses all 94 heads, evaluates the ordinary shared products and all 25 exceptional rows, routes terms to their destinations and gates the two answer vectors by the containment flags. It checks the entire resulting coefficient vector against the unit vector at the requested record. All the operations on database bits are linear for fixed query strings, so this verifies recovery for every database at those targets and tapes. The 145,200 basis cases check the logical server computation and reconstruction. This test starts from the target set, separate from the exhaustive height-18 index test. It does not simulate block alignment or assume that three tapes cover every query. The layout count and the all-query identity still follow from the arguments above.
