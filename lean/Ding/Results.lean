/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Ding.TraceMinors
public import Ding.Twins
public import Ding.Projective
public import Ding.Colors
public import Ding.Table2
public import Ding.Blocker
@[expose] public section
namespace Ding
open Finset

/-- The all-order width conclusion of Theorem 1.1(1) and the two minimum-column
constraints of Lemma 2.4(1), for weighted minor-minimal failures. -/
theorem minimum_edge_structure {n : ℕ} (E : Fam n) (hc : IsClutter E) (hm : MinorMinimal E 3) :
    AtLeast E 2 ∧ (∃ e ∈ E, e.card ≤ 3) ∧
      (AtLeast E 3 → RIdeal E 2 ∧ (∀ v, ∃ e ∈ E, e.card = 3 ∧ v ∈ e) ∧
        ∀ u v : Fin n, u ≠ v → ∃ e ∈ E, e.card = 3 ∧ ¬(u ∈ e ↔ v ∈ e)) := by
  exact minorMinimal3_width_and_triples hc hm

/-- The degenerate projective plane is minor-minimal non-t-ideal at every
demand at least two. This uses all nonnegative integer weights. -/
theorem projective_threshold (k t : ℕ) (hk : 2 ≤ k) (ht : 2 ≤ t) :
    IsClutter (Jk k) ∧ MinorMinimal (Jk k) t := by
  exact ⟨Jk_isClutter hk,Jk_minorMinimal hk ht⟩

/-- The colored multigraph representation and its inverse about a specified
mate of the given eleven-site system (Theorem 7.2(2)). -/
theorem colored_core_iff (A : Fam 11) (B : Finset (Fin 11) → Finset (Fin 11))
    (a : Finset (Fin 11)) (ha : a ∈ A) :
    CubicLehman11 A B ↔ ∃ G : FourColorGraph11, G.Valid ∧ G.colors = B a ∧
      G.specialRow = a ∧ G.rows = A ∧ LehmanMates11 A B := by
  constructor
  · intro h
    obtain ⟨G,hG,hc,hs,hr⟩ := fourColor_decomposition h ha
    exact ⟨G,hG,hc,hs,hr,h.toLehmanMates11⟩
  · rintro ⟨G,hG,_,_,rfl,hm⟩
    exact G.reconstruct hG hm

/-- For each printed Table 2 family, check the row and column sums, all
minimum transversals, the indexed mate identity, and the exact number of
individual additional-edge candidates satisfying the size and hitting tests. -/
theorem four_printed_cores (k : Table2.Kind) :
    CubicRows11 (Table2.core k) ∧ IsClutter (Table2.core k) ∧ ¬ RIdeal (Table2.core k) 3 ∧
    (∀ B, Trans (Table2.core k) B → 4 ≤ B.card) ∧
    (∃ M : Fin 11 → Finset (Fin 11),
      (∀ B, (Trans (Table2.core k) B ∧ B.card = 4) ↔ ∃ j, M j = B) ∧
      (univ.image M).card = 11 ∧
      ∀ i j, ((Table2.row k i) ∩ M j).card = 1 + (if i = j then 1 else 0)) ∧
    ∃ X : Fam 11, (∀ e, e ∈ X ↔ Table2.AdmissibleExtra k e) ∧ X.card = Table2.expectedCount k := by
  have h := Table2.certified k
  refine ⟨⟨h.eleven,h.triples,h.degree⟩,h.clutter,h.obstruction,h.minimum.2,?_,?f⟩
  · refine ⟨Table2.mate k,?_,?_,h.dot_product⟩
    · intro B
      rw [← Table2.mem_mates_iff]
      simp [Table2.mates]
    · change (Table2.mates k).card = 11
      rw [← h.all_mates]; exact h.eleven_mates
  case f => exact ⟨Table2.extraEdges k,h.extra_exact,h.extra_count⟩

/-- Exact blocker of the eleven cyclic four-intervals: eleven step-four
triples and thirty-three quadruples. Double blocking recovers the intervals. -/
theorem cyclic_blocker_certificate :
    blocker c11Four = stepFourTriples ∪ c11Quadruples ∧
    stepFourTriples.card = 11 ∧ (∀ e ∈ stepFourTriples, e.card = 3) ∧
    c11Quadruples.card = 33 ∧ (∀ e ∈ c11Quadruples, e.card = 4) ∧
    blocker (blocker c11Four) = c11Four ∧ ¬ RIdeal (blocker c11Four) 3 := by
  exact ⟨blocker_c11Four,stepFourTriples_card,stepFourTriples_edge_card,c11Quadruples_card,
    c11Quadruples_edge_card,blocker_blocker_c11Four,blocker_c11Four_not_rIdeal_three⟩
end Ding
