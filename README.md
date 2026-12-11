# Minimum-Edge Structure, Proper-Trace Obstructions, Colored Cubic-Core Representation, and Order-11 Certificates for Ding's 3-Ideal Clutter Conjecture — Lean 4 Formalization

**Author:** Dave Goel  
**Paper version:** v1.00 (December 6, 2026)  
**Paper:** *Ding's (1993) 3-Ideal Clutter Conjecture Holds Through Order 11 Without 2-Edges* (35 pp.)  
**Paper DOI:** https://doi.org/10.5281/zenodo.24900605 (v1.00: https://doi.org/10.5281/zenodo.24900606)  
**Hexagon:** https://hexagonmath.org/2612.00674

## Scope of the Lean 4 Formalization

This branch carries the pure Apache-2.0 Lean 4.35.0 formalization of core structural theorems and
finite order-11 certificates from *Ding's (1993) 3-Ideal Clutter Conjecture Holds Through Order 11
Without 2-Edges* (`v1.00`):

- **Six standalone unconditional Palomar Comparator targets (`lean/RegistryChallenge.lean`, 212
  lines, pure Mathlib, zero external hypotheses, `"definition_names": []`, 6 deliberate
  statement-side `sorry` placeholders):**
  1. `Ding.minimum_edge_structure` (**Theorem 1.1(1)**, **Theorem 2.2(2)**, and triple-incidence
     clauses of **Lemma 2.4(1)**): every minor-minimal non-3-ideal clutter at arbitrary order `n`
     has minimum edge size `2` or `3`, and at minimum edge size `3` is weighted 2-ideal, has every
     vertex in a triple, and distinguishes every pair of vertices by a triple.
  2. `Ding.proper_trace_rules` (**Theorem 7.2(1)**): necessity of the regular degree `≤ 3`
     nondivisible-order trace rule and the spoke rule for proper traces.
  3. `Ding.projective_threshold` (**Theorem 2.2(1)**, degenerate branch): every degenerate
     projective plane `J_k` (`k ≥ 2`) is minor-minimal non-`t`-ideal at every weighted demand
     `t ≥ 2`.
  4. `Ding.colored_core_iff` (**Theorem 7.2(2)**): reversible 4-edge-colored multigraph
     representation of an 11-site cubic Lehman system about a specified mate.
  5. `Ding.four_printed_cores` (**Theorem 7.1(1)** and **Table 2**): kernel-verified certificates
     (zero `native_decide`) establishing cubic regularity, clutter property, weighted
     non-3-ideality, all `11` minimum 4-transversals, indexed Lehman mate identity, and individual
     extra-edge candidate counts (`132`, `102`, `74`, `87`) under size, row-containment, and
     mate-hitting tests for all four named Table 2 cores.
  6. `Ding.cyclic_blocker_certificate` (**Theorem 7.1(3)**): exact blocker of the 11 cyclic
     4-intervals (`11` step-4 triples and `33` quadruples), double-blocking recovery, and
     unit-weight non-3-ideality.
- **Supporting unconditional modules (`lean/Ding/`, `24` modules, `160` additional audited
  declarations = `166` total in `lean/PrintAxioms.lean`):**
  - **Lemma 2.1(2)** weighted multicover equivalence, downward monotonicity, minor closure, and
    proper-minor characterization (`RIdeal_iff_tau`, `rIdeal_mono`, `rIdeal_minor_closed`,
    `minorMinimal_iff_proper`);
  - **Lemma 2.4(1)-(3)** fractional obstruction, simultaneous link floor, and complement
    obstruction; **Lemma 2.6** pair-shadow deletion count and `K_4`/`K_5` clique exclusions;
  - **Theorem 3.1** small examples (`b(C_5)` width-3 minor-minimal witness and Fano `F_7`);
  - Weighted 2-ideality of the nonsquare order-11 blocker `b(C_11^4)`
    (`blocker_c11Four_rIdeal_two`) and order-11 trace parameter reductions.

All proof modules build with **zero errors, zero `sorry`, zero custom Lean axioms, and zero
`native_decide`**, depending strictly on Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`). `lean/RegistryChallenge.lean` is statement-side Comparator
scaffolding containing strictly the `6` deliberate `sorry` placeholders.

**Not formalized in Lean:** Universal small-order closure through `n ≤ 11` and full order-11
classification (**Theorems 1.1(2)** and **1.2**), the general nondegenerate branch of
**Theorem 2.2(1)**, Sections 3–6 exhaustive classification (**Theorems 3.1–3.5, 4.1–4.2, 5.4** and
**Propositions 3.3, 5.1–5.3, 6.1–6.4**), exhaustiveness of the four-core Table 2 catalogue, full
completion sufficiency in **Theorem 7.2**, and the full MNI claim for the nonsquare order-11
example `b(C_11^4)`.

## What is in this repository

- `lean/` — Lean 4.35.0 library (`Ding/`), standalone Palomar challenge and solution
  (`RegistryChallenge.lean`, `RegistrySolution.lean`), `comparator.json`, `formalization.yaml`,
  `PrintAxioms.lean`, `CLAIM_MAP.tsv`, `AUDIT_NOTES.md`, `WHAT_TO_READ.md`, and verification script
  (`scripts/check.sh`).
- `.github/workflows/palomar-preflight.yml` — Palomar mechanical preflight workflow.
- `LICENSE`, `NOTICE` — Apache License, Version 2.0.

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0. See `LICENSE` and `NOTICE`.
