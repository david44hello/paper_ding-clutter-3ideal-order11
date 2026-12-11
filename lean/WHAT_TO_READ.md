# What to Read — Proof Guide

This guide explains what `lean/` proves, how its Lean statements correspond to the frozen `v1.00`
manuscript (*Ding's (1993) 3-Ideal Clutter Conjecture Holds Through Order 11 Without 2-Edges*,
Dave Goel, December 6, 2026, 35 pp.), and how the release is verified.

## 1. Standalone Compared Theorems (`RegistryChallenge.lean` / `RegistrySolution.lean`)

All `6` declarations in `comparator.json` are **100% unconditional**, checked with exact definition
matching (`"definition_names": []`), and depend strictly on Mathlib and Lean's three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`Ding.minimum_edge_structure`** (**Theorem 1.1(1)**, **Theorem 2.2(2)**, and triple-incidence
   clauses of **Lemma 2.4(1)**, proved in `Ding/Results.lean` via `Ding/Threshold.lean`,
   `Ding/Shadow.lean`, and `Ding/Twins.lean`):
   - At arbitrary order `n`, any minor-minimal non-3-ideal clutter has minimum edge size `2` or
     `3`, and when every edge has size `≥ 3` it is weighted 2-ideal, covers every vertex by a
     triple, and separates every distinct vertex pair by a triple.
2. **`Ding.proper_trace_rules`** (**Theorem 7.2(1)**, proved in `Ding/Traces.lean`):
   - Necessity of the regular degree `≤ 3` nondivisible-order proper-trace condition and the spoke
     proper-trace condition for minor-minimal non-3-ideal clutters.
3. **`Ding.projective_threshold`** (**Theorem 2.2(1)**, degenerate branch, proved in
   `Ding/Projective.lean`):
   - Every degenerate projective plane `J_k` (`k ≥ 2`) is a clutter and is minor-minimal
     non-`t`-ideal for every weighted demand `t ≥ 2`.
4. **`Ding.colored_core_iff`** (**Theorem 7.2(2)**, proved in `Ding/Colors.lean`):
   - Reversible 4-edge-colored multigraph representation of an 11-site cubic Lehman system about a
     specified mate.
5. **`Ding.four_printed_cores`** (**Theorem 7.1(1)** and **Table 2**, proved in
   `Ding/TableChecks.lean` via `Ding/Table2.lean`, `Ding/TableData.lean`, and
   `Ding/Certificates.lean`):
   - Kernel-checked certificates (zero `native_decide`) verifying cubic regularity, clutter
     property, weighted non-3-ideality, all `11` minimum 4-transversals, indexed Lehman mate
     identity, and individual extra-edge candidate counts (`132`, `102`, `74`, `87`) satisfying
     the size, row-containment, and mate-hitting tests for all four named Table 2 cores.
6. **`Ding.cyclic_blocker_certificate`** (**Theorem 7.1(3)**, proved in
   `Ding/BlockerCertificate.lean` via `Ding/Blocker.lean`):
   - Exact blocker of the 11 cyclic 4-intervals (`11` step-4 triples and `33` quadruples),
     double-blocking recovery, and unit-weight non-3-ideality.

## 2. Supporting Unconditional Modules (`Ding/`, `160` Additional Audited Declarations)

All `166` audited declarations in `PrintAxioms.lean` (`6` compared targets + `160` supporting
theorems across `24` modules under `lean/Ding/`) are 100% unconditional:

- **Weighted multicover & minors (`Ding/Weights.lean`, `Minors.lean`, `TraceMinors.lean`):**
  `RIdeal_iff_tau`, `rIdeal_mono`, `rIdeal_minor_closed`, `minorMinimal_iff_proper`.
- **Structural toolkit (`Ding/LinkFloor.lean`, `Complement.lean`, `Shadow.lean`, `OrderEleven.lean`):**
  `minorMinimal3_fractional_obstruction`, `simultaneous_link_floor`, `complement_obstruction`,
  `minorMinimal_shadow_count`, `minorMinimal_shadow_K4_free`, `minorMinimal_shadow_K5_free`,
  `orderEleven_trace_parameter_reduction`.
- **Small witnesses & nonsquare blocker (`Ding/Small.lean`, `WidthThreeExample.lean`, `BlockerTwo.lean`):**
  `blocker_c5Edges_minorMinimal_three`, `blocker_fanoLines`, `fanoLines_not_rIdeal_three`,
  `blocker_c11Four_rIdeal_two`.

## 3. Not Formalized

Recorded honestly in `CLAIM_MAP.tsv` and `AUDIT_NOTES.md`:
- Universal small-order closure through `n ≤ 11` and full order-11 classification (**Theorems
  1.1(2)** and **1.2**);
- General nondegenerate branch of **Theorem 2.2(1)**;
- Sections 3–6 exhaustive classification (**Theorems 3.1–3.5, 4.1–4.2, 5.4** and **Propositions
  3.3, 5.1–5.3, 6.1–6.4**);
- Exhaustiveness of the four-core Table 2 catalogue, full completion sufficiency in
  **Theorem 7.2**, and the full MNI claim for the nonsquare order-11 example `b(C_11^4)`.

## 4. Verification

See `scripts/check.sh`, `PrintAxioms.lean`, `CLAIM_MAP.tsv`, and `AUDIT_NOTES.md`. Pending
independent cold verification receipts (`scripts/check.sh`, `PrintAxioms.lean`, independent
`leanchecker` `.olean` replay, and sandboxed `bwrap` `lake comparator` across all kernels).
