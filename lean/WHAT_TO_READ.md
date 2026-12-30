# Minimum edges of minor-minimal failures of weighted 3-ideality

Let E be a finite clutter, a family of edges in which none properly contains
another. Suppose E fails weighted 3-ideality, but deleting or contracting
any one vertex gives a weighted 3-ideal family. Then the smallest edge has
size two or three. If the minimum is three, E is weighted 2-ideal, every vertex
belongs to a triple, and for each pair of distinct vertices some triple contains
exactly one of them.

A transversal meets every edge. A cover of demand r assigns nonnegative integer
multiplicities to the vertices so that each edge receives at least r copies.
Weighted r-ideality means that for every nonnegative integer cost vector and
every such cover there is a transversal whose cost, multiplied by r, is at most
the cost of the cover. This formulation also handles infeasible demands.

The sole comparison is `Ding.minimum_edge_structure`. It covers the all-order
threshold in Theorem 1.1(1), the relevant consequence of Theorem 2.2(2) and the
two triple-incidence conclusions of Lemma 2.4(1). It gives no exhaustive
classification through eleven vertices. The other five results remain in the
proof library.

## From minors to triples

The definitions in [Ding/Definitions.lean](Ding/Definitions.lean) let edges have
different sizes. Deletion drops edges through the vertex. Contraction erases the
vertex from each edge. Removing redundant supersets leaves both the multicover
and transversal conditions unchanged.

In [Threshold.lean](Ding/Threshold.lean), a singleton would reduce the problem
to deletion. If every edge had size at least four, every contraction would have
a feasible three-cover placing one copy at each vertex. The weights witnessing
failure would then contradict 3-ideality of the contraction. Applying the same
threshold at demand two proves 2-ideality when the minimum size is three.

In [Twins.lean](Ding/Twins.lean), contracting a vertex missed by all triples
would again leave the one-copy cover feasible. If two vertices belonged to
exactly the same triples, contracting either and doubling the other would force
each of their costs to be strictly smaller than the other. These arguments
combine in [Results.lean](Ding/Results.lean).

## Further results

The [claim map](CLAIM_MAP.tsv) records the proper-trace tests, degenerate
projective planes, colored representation, certificates for the four printed
cores and the cyclic blocker calculation. The certificates do not establish
that the catalogue is exhaustive. [Audit notes](AUDIT_NOTES.md) give details.

## Verification

The [two commands](README.md#how-to-verify) build the proofs and compare the
single statement. The proof files have no placeholders or custom axioms.
On the unchanged library, all 166 axiom reports used only `propext`,
`Classical.choice` and `Quot.sound`. Lean replayed all 24 Ding modules.
The export covered 431 distinct names in 432 requests, including all 166
audited declarations. It excluded three generated unsafe helpers. The 11,683
records have SHA-256 `fdb6f26d434bae17f154a8e2058f34fe3d960f54739ce7bcad697a3ce86cbbf9`.

All seven checker runs passed on this library export. Lean 4.35.0 ran in
default and paranoid modes (`leanchecker --from-export` and
`leanchecker-paranoid --from-export`). `lean4lean --import` counted 11,680
declarations. `con-leche --verified` and `con-ron --verified` each counted
11,683. Bundled NanoDa and standalone NanoDa 0.4.32 each checked 12,592
declarations without typechecking errors and reported a separate diagnostic
when printing axioms. They are two runs of one implementation. The counts
follow each tool's convention.
