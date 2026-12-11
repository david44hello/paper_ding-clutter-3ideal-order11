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

## What is in this repository

The [Lean project](lean/) contains the proof, [claim map](lean/CLAIM_MAP.tsv)
and [verification instructions](lean/README.md#how-to-verify). The [proof guide](lean/WHAT_TO_READ.md)
explains the argument. The [preflight workflow](.github/workflows/palomar-preflight.yml)
specifies the build environment.

Dave Goel, [*Ding's (1993) 3-Ideal Clutter Conjecture Holds Through Order 11
Without 2-Edges*, version 1.00](https://doi.org/10.5281/zenodo.24900606).
[All versions](https://doi.org/10.5281/zenodo.24900605) · [Hexagon](https://hexagonmath.org/2612.00674)

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0.
