# Weighted clutter obstructions and the four order-eleven cores

Version 1.00 · December 10, 2026 · Dave Goel

A clutter is a family of sets called edges, with no edge containing another. A transversal hits every edge. A weighted cover of demand three places an integer number of copies at each vertex and hits each edge at least three times. The question is when the cheapest such cover costs exactly three times the cheapest transversal, for every choice of nonnegative integer vertex costs.

Lean proves the all-order minimum-edge restriction for a minor-minimal failure of this equality. Every such clutter has a minimum edge of size two or three. At width three it is already 2-ideal, every vertex lies in a triple, and the triples distinguish every pair of vertices. The formalization also checks structural and numerical results for the four named order-eleven systems in Table 2. [Frozen public paper](https://zenodo.org/records/24900606)

| Compared declaration | Result |
|---|---|
| `Ding.minimum_edge_structure` | Minimum width, automatic 2-ideality, triple coverage, and distinct triple-incidence columns. |
| `Ding.proper_trace_rules` | Necessary regular-system and spoke tests in each proper deletion–contraction trace. The regular test applies to the paper's odd cycles and small cubic systems. |
| `Ding.projective_threshold` | The degenerate projective plane on a center and at least two leaves is minor-minimal non-`t`-ideal for every demand `t ≥ 2`. |
| `Ding.colored_core_iff` | A reversible representation of an eleven-site cubic Lehman incidence system around any specified mate, using ten edges on seven ordinary sites and four colors. |
| `Ding.four_printed_cores` | For each printed core, exact cubic incidence, weighted failure at demand three, eleven minimum transversals with the indexed mate identity, and the individual extra-edge counts below. |
| `Ding.cyclic_blocker_certificate` | The blocker of the eleven cyclic four-intervals consists of eleven triples and thirty-three quadruples. Its blocker is the original interval family, and it fails weighted 3-ideality. |

For the four-interval blocker, the triples are the translates of `{0,4,8}` modulo 11. The quadruples fall into three translation orbits. The unit-cost cover placing one copy on each vertex costs 11; repeating a minimum transversal three times costs 12.

The supporting library proves this blocker is weighted 2-ideal. After cutting the cycle at any vertex, it extracts two surviving four-intervals within the given two-cover capacities. The contraction threshold then gives 2-ideality on the original eleven sites.

| Table 2 core | Individual extra-edge candidates |
|---|---:|
| Cyclic triples | 132 |
| First modified core | 102 |
| Second modified core | 74 |
| Third modified core | 87 |

Each counted set has size four through six, contains no core triple, and meets every minimum transversal. Classifying entire families of additional edges requires the paper's further trace conditions. The published catalogue supplies the claim that the four printed cores exhaust all isomorphism classes. The paper's universal classification through order eleven also uses results beyond this formalization.

## Reproduction

Use Lean 4.35.0 and the Mathlib revision pinned in `lake-manifest.json`. Run the following in the project directory.

```sh
./scripts/check.sh
lake comparator --config=comparator.json
```

The six intentional placeholders belong to the independent statement file. The solution uses ordinary Lean kernel proofs, including kernel reduction of finite arithmetic certificates. See `CLAIM_MAP.tsv` for the printed theorem labels and `AUDIT_NOTES.md` for representation and verification details.
