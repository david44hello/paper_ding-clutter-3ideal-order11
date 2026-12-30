# Ding's (1993) 3-Ideal Clutter Conjecture Holds Through Order 11 Without 2-Edges

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (December 20, 2026 UTC; mathematics unchanged, Palomar registry and Lean 4 formalization links added)  
**Preprint (Hexagon Math):** [hexagonmath.org/2612.00674](https://hexagonmath.org/2612.00674)  
**Preprint (Zenodo Concept DOI — latest version):** [10.5281/zenodo.24900605](https://doi.org/10.5281/zenodo.24900605) (v1: [10.5281/zenodo.24900606](https://doi.org/10.5281/zenodo.24900606))  
**Palomar Registry:** [`PALOMAR-2026-12-14-000009`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-14-000009&version=1)  
**Lean 4 Formalization:** [`main/lean`](https://github.com/david44hello/paper_ding-clutter-3ideal-order11/tree/main/lean) (preserved verbatim from Palomar tag [`v2.01`](https://github.com/david44hello/paper_ding-clutter-3ideal-order11/tree/v2.01))

[v2 Preprint PDF](paper/Goel_Ding_3Ideal_Clutter_Order11_v2.pdf) · [v2 LaTeX source](paper/Goel_Ding_3Ideal_Clutter_Order11_v2.tex)

## Abstract

A clutter is a finite family of pairwise incomparable subsets (edges) of a ground set. For an integer r ≥ 1 and nonnegative integer weights w, write τ_r^(w) for the minimum w-weight of a vertex multiset hitting every edge at least r times, with τ^(w) := τ_1^(w). A clutter is r-ideal if τ_r^(w) = r τ^(w) for all such w, and ideal if it is r-ideal for every r ≥ 1. In 1993, Guoli Ding proved that every minor-minimal clutter with τ_2 < 2τ either has a degenerate projective plane J_k (k ≥ 2) as a minor or obeys Alfred Lehman's square-matrix core identity, and conjectured this for all r ≥ 2; in the weighted setting, this asks whether every minor-minimal non-r-ideal clutter is J_k or has a Lehman core. This paper proves by hand that Ding's weighted conjecture holds at r = 3 for all clutters without 2-edges (width at least 3) on up to 11 vertices (width 2 remains open): every nondegenerate minimally non-ideal clutter of minimum edge size r is t-ideal iff t < r; every minor-minimal non-3-ideal clutter of width 3 on n ≤ 11 vertices is minimally non-ideal; and at n = 11 an exact three-rule local characterization classifies all completions of any cubic core by edges of sizes 4, 5, 6 alongside the four published cubic cores and their 4-edge-colored multigraph decomposition. Parts of the results are verified in Lean.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_ding-clutter-3ideal-order11/tree/main/lean (preserved verbatim from tag `v2.01`, registered at [`PALOMAR-2026-12-14-000009`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-14-000009&version=1); checked with Lean 4, lake comparator, and nanoda). This is a partial formalization covering only `Ding.minimum_edge_structure` (the all-order minimum-edge threshold in Theorem 1.1(1), the relevant consequence of Theorem 2.2(2), and the triple-incidence conclusions of Lemma 2.4(1), with no custom Lean axioms). It does not formalize the exhaustive classification through order 11. See [`lean/README.md`](lean/README.md) and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) for the exact scope.

Theorem numbers as in version 2 of the paper.

## Contents

- `paper/Goel_Ding_3Ideal_Clutter_Order11_v2.pdf` — Version `v2` preprint PDF (36 pages, US Letter).
- `paper/Goel_Ding_3Ideal_Clutter_Order11_v2.tex` — Complete standalone comment-free LaTeX source for version `v2`.
- `lean/` — Partial Lean 4 formalization (`Ding.minimum_edge_structure`; preserved verbatim from tag [`v2.01`](https://github.com/david44hello/paper_ding-clutter-3ideal-order11/tree/v2.01), registered at [`PALOMAR-2026-12-14-000009`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-14-000009&version=1)).

## Rights

- **Preprint PDF and LaTeX source (`paper/`):** Copyright (C) Dave Goel 2026–now. All rights reserved.
- **Lean 4 formalization (`lean/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_ding-clutter-3ideal-order11/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_ding-clutter-3ideal-order11/blob/main/timestamps/v2/SHA256SUMS.txt) (42 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 12:48:54 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980928** (`2026-12-20 12:57:57 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
