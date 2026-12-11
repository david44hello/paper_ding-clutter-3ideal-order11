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

See [the guide](WHAT_TO_READ.md) for the proof and [the claim map](CLAIM_MAP.tsv)
for the supporting results.

## How to verify

Install [Lean with elan](https://lean-lang.org/install/). In `lean/`, using
the pinned Lean and Mathlib 4.35.0 dependencies, run

```sh
bash scripts/check.sh
lake comparator --config=comparator.json
```

The first command checks the frozen hashes, builds the library and verifies
166 named axiom reports including the one compared theorem. The second compares
that theorem with the statement in `RegistryChallenge.lean`, the only file with a
deliberate proof placeholder. On success it prints `Your solution is okay!`

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0.
