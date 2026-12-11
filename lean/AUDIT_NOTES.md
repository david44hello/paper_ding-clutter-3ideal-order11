# Mathematical correspondence and proof scope

Version 1.00 · December 10, 2026 · Dave Goel

The frozen source is *Ding's (1993) 3-Ideal Clutter Conjecture Holds Through Order 11 Without 2-Edges*, v1.00 (35 pages). PDF MD5 is `26110e3a343552d535bf68a5daecbcb0`, and the public TeX MD5 is `a8b3a554054a83f95432e54c727ea0a2`. The theorem numbers below follow the printed PDF.

The sole comparison is `Ding.minimum_edge_structure`. It covers the all-order
threshold in Theorem 1.1(1), the relevant consequence of Theorem 2.2(2) and the
two triple-incidence conclusions of Lemma 2.4(1). It gives no exhaustive
classification through eleven vertices. The other five results remain in the
proof library.

**Weights and minors.** The quantifiers in `RIdeal` range over every natural-valued cost vector and every natural-valued multicover of the specified demand. In the feasible case, `RIdeal_iff_tau` proves equivalence with the equality of the two attained weighted minima. A positive-demand cover is infeasible when the empty edge is present. The helpers handle that case directly. Raw contractions erase the site from each row. Removing redundant supersets preserves covers, transversals and ideality. The formal proper-minor characterization minimizes after contractions and allows every nonempty sequence of operations on distinct sites.

**Structural arguments.** An integer cost vector witnessing failure can be chosen to separate even the all-ones cost from three times the cost of every transversal. The proof obtains the fractional blocker obstruction from these costs and derives the link inequality, without invoking linear-programming duality. Double counting proves the regular proper-trace implication in a stronger form with a degree bound. A missing singleton or pair in the printed uniform tests is detected by a smaller surviving edge, which can be enlarged inside the trace ground set. The spoke test uses cost one on the leaves and one less than the number of leaves on the center.

**Incidence and certificates.** The columns of the mate matrix are indexed by the unique row they meet twice. Intersections with the other ten rows have size one. The colored representation records the ordinary endpoint pair and its color. A single pair can occur in several colors. Reconstructing the rows from the graph gives the inverse direction under the stated mate equations.

Table 2 uses one-based labels. `paperVertex` maps them to `Fin 11`. All row replacements are encoded explicitly. Small integer masks represent subsets, and proved decoding lemmas transfer intersection, inclusion and cardinality tests to finite sets. Kernel evaluation covers all 2,048 subsets for each catalogue entry in blocks. A separate blocker certificate establishes both transversal characterizations of the cyclic four-interval family. The candidate counts are a finite refinement of the size and mate tests in Theorem 7.2(1).

**Attribution and limits.** OpenAI Codex authored and checked the Lean source, using a Claude Duet blueprint for the initial target map. The four constructive catalogue checks, the trace necessities, and the colored reconstruction stand independently of an exhaustive catalogue. The global small-order closure, the full sufficiency theorem for all completions, and the paper's full MNI classification require further arguments. Entries in the claim map specify the checked parts.
