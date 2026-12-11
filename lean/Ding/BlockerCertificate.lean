/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Ding.Certificates
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
@[expose] public section

namespace Ding
open Finset

variable {n : ℕ} {E F : Fam n} {B : Finset (Fin n)}

/-- Membership in the blocker means being an inclusion-minimal transversal. -/
theorem mem_blocker_iff_minimal_trans :
    B ∈ blocker E ↔ Trans E B ∧ ∀ S, S ⊂ B → ¬ Trans E S := by
  have hits (S : Finset (Fin n)) :
      (∀ e ∈ E, (e ∩ S).Nonempty) ↔ Trans E S := by
    simp [Trans, Finset.Nonempty]
  simp only [blocker, minimize, mem_filter, mem_powerset, subset_univ,
    true_and, hits]
  constructor
  · rintro ⟨ht, hmin⟩
    exact ⟨ht, fun S hs hS => hmin S hS hs⟩
  · rintro ⟨ht, hmin⟩
    exact ⟨ht, fun S hS hs => hmin S hs hS⟩

/-- An antichain generating precisely the transversals is the actual blocker. -/
theorem blocker_eq_of_trans_iff (hc : IsClutter F)
    (ht : ∀ B, Trans E B ↔ ∃ f ∈ F, f ⊆ B) : blocker E = F := by
  ext B
  rw [mem_blocker_iff_minimal_trans]
  constructor
  · rintro ⟨hB, hm⟩
    obtain ⟨f, hf, hsub⟩ := (ht B).1 hB
    have he : f = B := by
      by_contra hn
      exact hm f (ssubset_of_subset_of_ne hsub hn) ((ht f).2 ⟨f, hf, Subset.rfl⟩)
    exact he ▸ hf
  · intro hB
    refine ⟨(ht B).2 ⟨B, hB, Subset.rfl⟩, ?_⟩
    intro S hS htS
    obtain ⟨f, hf, hsub⟩ := (ht S).1 htS
    exact hS.not_ge (hc f hf B hB (hsub.trans hS.le) ▸ hsub)

/-- Every two-coloring has an all-in row of F or an all-out row of E.
Branches stop as soon as either kind of row is forced. -/
def blockerPartitionCheck (E F : Fam n) :
    List (Fin n) → Finset (Fin n) → Finset (Fin n) → Bool
  | vs, yes, no =>
    if (∃ f ∈ F, f ⊆ yes) ∨ (∃ e ∈ E, e ⊆ no) then true else
      match vs with
      | [] => false
      | v :: rest => blockerPartitionCheck E F rest (insert v yes) no &&
          blockerPartitionCheck E F rest yes (insert v no)

private theorem partition_sound (vs : List (Fin n)) (yes no : Finset (Fin n))
    (h : blockerPartitionCheck E F vs yes no = true)
    (hy : yes ⊆ B) (hn : no ⊆ Bᶜ) :
    (∃ f ∈ F, f ⊆ B) ∨ (∃ e ∈ E, e ⊆ Bᶜ) := by
  induction vs generalizing yes no with
  | nil =>
    unfold blockerPartitionCheck at h
    split at h
    · rename_i ht
      rcases ht with ⟨f, hf, hs⟩ | ⟨e, he, hs⟩
      · exact Or.inl ⟨f, hf, hs.trans hy⟩
      · exact Or.inr ⟨e, he, hs.trans hn⟩
    · contradiction
  | cons v rest ih =>
    unfold blockerPartitionCheck at h
    split at h
    · rename_i ht
      rcases ht with ⟨f, hf, hs⟩ | ⟨e, he, hs⟩
      · exact Or.inl ⟨f, hf, hs.trans hy⟩
      · exact Or.inr ⟨e, he, hs.trans hn⟩
    · obtain ⟨hi, ho⟩ := Bool.and_eq_true_iff.mp h
      by_cases hv : v ∈ B
      · exact ih _ _ hi (insert_subset hv hy) hn
      · exact ih _ _ ho hy (insert_subset (mem_compl.mpr hv) hn)

/-- The partition and intersection certificates characterize transversals in both directions. -/
theorem trans_iff_of_blockerPartitionCheck (vs : List (Fin n))
    (h : blockerPartitionCheck E F vs ∅ ∅ = true)
    (hits : ∀ e ∈ E, ∀ f ∈ F, ∃ v ∈ e, v ∈ f) :
    (∀ B, Trans E B ↔ ∃ f ∈ F, f ⊆ B) ∧
    (∀ B, Trans F B ↔ ∃ e ∈ E, e ⊆ B) := by
  have hp (B : Finset (Fin n)) := partition_sound (B := B) vs ∅ ∅ h
    (empty_subset _) (empty_subset _)
  constructor
  · intro B
    constructor
    · intro ht
      obtain hB | ⟨e, he, hs⟩ := hp B
      · exact hB
      obtain ⟨v, hv, hb⟩ := ht e he
      exact False.elim ((mem_compl.mp (hs hv)) hb)
    · rintro ⟨f, hf, hs⟩ e he
      obtain ⟨v, hv, hf'⟩ := hits e he f hf
      exact ⟨v, hv, hs hf'⟩
  · intro B
    constructor
    · intro ht
      obtain ⟨f, hf, hs⟩ | hB := hp Bᶜ
      · obtain ⟨v, hv, hb⟩ := ht f hf
        exact False.elim ((mem_compl.mp (hs hv)) hb)
      · simpa using hB
    · rintro ⟨e, he, hs⟩ f hf
      obtain ⟨v, hv, hf'⟩ := hits e he f hf
      exact ⟨v, hf', hs hv⟩

/-- Compare hitting every source row with containing a target row. -/
def maskTransTest (source target : List ℕ) (b : ℕ) : Bool :=
  (source.all fun a => a &&& b != 0) == (target.any fun f => f &&& b == f)

/-- A bounded mask check suffices for arbitrary finite-set transversals. -/
theorem trans_iff_of_maskTransTest {source target : List ℕ}
    (ha : ∀ a ∈ source, a < 2 ^ n) (hf : ∀ f ∈ target, f < 2 ^ n)
    (check : ∀ b < 2 ^ n, maskTransTest source target b = true)
    (B : Finset (Fin n)) :
    Trans (Mask.family n source) B ↔ ∃ e ∈ Mask.family n target, e ⊆ B := by
  obtain ⟨b, hb, rfl⟩ := Mask.exists_decode B
  rw [Mask.trans_iff ha]
  have eqb : (source.all fun a => a &&& b != 0) = (target.any fun f => f &&& b == f) := by
    simpa [maskTransTest] using check b hb
  calc
    (∀ a ∈ source, a &&& b ≠ 0) ↔ (source.all fun a => a &&& b != 0) = true := by simp
    _ ↔ (target.any fun f => f &&& b == f) = true := by rw [eqb]
    _ ↔ ∃ f ∈ target, f &&& b = f := by simp
    _ ↔ ∃ e ∈ Mask.family n target, e ⊆ Mask.decode n b := by
      constructor
      · rintro ⟨f, hft, hfb⟩
        exact ⟨_, Mask.mem_family.mpr ⟨f, hft, rfl⟩, (Mask.subset_iff (hf f hft)).2 hfb⟩
      · rintro ⟨e, he, hsub⟩
        obtain ⟨f, hft, rfl⟩ := Mask.mem_family.mp he
        exact ⟨f, hft, (Mask.subset_iff (hf f hft)).1 hsub⟩

/-- Bitwise containment tests certify that the decoded rows form a clutter. -/
theorem isClutter_of_mask_antichain {rows : List ℕ} (hb : ∀ a ∈ rows, a < 2 ^ n)
    (hc : ∀ a ∈ rows, ∀ b ∈ rows, a &&& b = a → a = b) :
    IsClutter (Mask.family n rows) := by
  intro e he f hf hsub
  obtain ⟨a, ha, rfl⟩ := Mask.mem_family.mp he
  obtain ⟨b, hb', rfl⟩ := Mask.mem_family.mp hf
  exact congrArg (Mask.decode n) (hc a ha b hb' ((Mask.subset_iff (hb a ha)).1 hsub))

/-- Unit weights and the all-ones cover yield a strict weighted obstruction. -/
theorem not_rIdeal_of_card_gap {r k : ℕ} (hc : AtLeast E r)
    (ht : ∀ B, Trans E B → k ≤ B.card) (hgap : n < r * k) : ¬ RIdeal E r := by
  intro h
  have hy : Cover E r (fun _ => 1) := by
    intro e he
    simpa using hc e he
  obtain ⟨B, hB, hw⟩ := h (fun _ => 1) (fun _ => 1) hy
  have hle : r * B.card ≤ n := by simpa using hw
  exact hgap.not_ge ((Nat.mul_le_mul_left r (ht B hB)).trans hle)

end Ding
