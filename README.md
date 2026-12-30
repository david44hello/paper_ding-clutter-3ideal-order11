# Ding's (1993) 3-Ideal Clutter Conjecture Holds Through Order 11 Without 2-Edges

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/URVRH.SIEPR  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25797160  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.24900605  
**Hexagon Math:** https://hexagonmath.org/2612.00674

## Abstract

A clutter is a finite family of pairwise incomparable subsets (edges) of a ground set. For an integer r ≥ 1 and nonnegative integer weights w, write τ_r^(w) for the minimum w-weight of a vertex multiset hitting every edge at least r times, with τ^(w) := τ_1^(w) (omitting w when w = 1). A clutter is r-ideal if τ_r^(w) = r τ^(w) for all such w, and ideal if it is r-ideal for every r ≥ 1. In 1993, Ding proved that every minor-minimal clutter with τ_2 < 2τ either has a degenerate projective plane J_k (k ≥ 2) as a minor or obeys Lehman's core identity, and conjectured this for all r ≥ 2; in the weighted setting (logically distinct; Section 1.1), where J_k itself fails r-idealness, this asks whether every minor-minimal non-r-ideal clutter is J_k or has a Lehman core. The conjecture has been open for all r ≥ 3 for over three decades. We prove by hand that Ding's weighted conjecture holds at r = 3 for all clutters without 2-edges (width at least 3) on up to 11 vertices; width 2 remains open. First, every nondegenerate minimally non-ideal clutter of minimum edge size r is t-ideal iff t < r, no minor-minimal non-3-ideal clutter has minimum edge size ≥ 4, and every width-3 example is automatically 2-ideal. Second, every minor-minimal non-3-ideal clutter of width 3 on n ≤ 11 vertices is minimally non-ideal—with no examples for n ∈ {3, 4, 6, 9}, unique clutters b(C_5) (n = 5) and F_7 (n = 7), an (8, 3, 3, 1) core with repeated-pair degree ≤ 2 (n = 8), and the unique Petersen-complement core (n = 10). Third, at n = 11 we give an exact three-rule local characterization of all completions of any 3-regular (cubic) core by edges of sizes 4, 5, 6—including an explicit nonsquare 4-edge example on the cyclic core—alongside the four published cubic cores and their 4-edge-colored multigraph decomposition.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_ding-clutter-3ideal-order11/tree/main/lean (preserved verbatim from tag `v2.01`, registered at [`PALOMAR-2026-12-14-000009`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-14-000009&version=1); checked with Lean 4, lake comparator, and nanoda). This is a partial formalization covering only `Ding.minimum_edge_structure` (the all-order minimum-edge threshold in Theorem 1.1(1), the relevant consequence of Theorem 2.2(2), and the triple-incidence conclusions of Lemma 2.4(1), with no custom Lean axioms). It does not formalize the exhaustive classification through order 11. See [`lean/README.md`](lean/README.md) and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) for the exact scope.

Theorem numbers as in version 3 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-14-000009&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_ding-clutter-3ideal-order11/

## Contents

- `paper/Goel_Ding_3Ideal_Clutter_Order11_v3.pdf`: the paper (v3, 36 pages).
- `paper/Goel_Ding_3Ideal_Clutter_Order11_v3.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_ding-clutter-3ideal-order11/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_ding-clutter-3ideal-order11/blob/main/timestamps/v2/SHA256SUMS.txt) (42 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 12:48:54 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980928** (`2026-12-20 12:57:57 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_ding-clutter-3ideal-order11/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_ding-clutter-3ideal-order11/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 15:35:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982328** (`2026-12-30 16:38:35 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
