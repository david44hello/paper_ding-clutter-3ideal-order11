/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Ding.Minors
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section
namespace Ding
open Finset

variable {n : ℕ} {E : Fam n} {t : ℕ}

/-- A transversal of a contraction hits the original family. -/
theorem trans_of_contraction {v : Fin n} {B : Finset (Fin n)}
    (h : Trans (contraction E v) B) : Trans E B := trans_con_imp h

/-- A cover that beats every transversal must be positive at each vertex
whose contraction is ideal. -/
theorem cover_pos_of_obstruction {v : Fin n} (hc : RIdeal (contraction E v) t)
    {w y : Fin n → ℕ} (hy : Cover E t y)
    (hbad : ∀ B, Trans E B → (∑ x, w x * y x) < t * ∑ x ∈ B, w x) :
    1 ≤ y v := by
  by_contra! hz
  have hzero : y v = 0 := by omega
  obtain ⟨B, hB, hcost⟩ := hc w y (cover_restrict hy hzero)
  exact (hbad B (trans_con_imp hB)).not_ge hcost

/-- If every contraction is ideal, one weight vector witnesses failure
already at the all-ones cost. -/
theorem unit_cost_obstruction (hbad : ¬ RIdeal E t)
    (hc : ∀ v, RIdeal (contraction E v) t) :
    ∃ w : Fin n → ℕ, ∀ B, Trans E B → (∑ x, w x) < t * ∑ x ∈ B, w x := by
  by_contra! hall
  apply hbad
  intro w y hy
  obtain ⟨B, hB, hcost⟩ := hall w
  by_contra! hfail
  have hpos (v : Fin n) := cover_pos_of_obstruction (hc v) hy hfail
  exact (hfail B hB).not_ge (hcost.trans (sum_le_sum fun v _ => by
    simpa using Nat.mul_le_mul_left (w v) (hpos v)))

/-- Theorem 2.2(2). Every contracted edge can still be covered by ones. -/
theorem threshold (hw : AtLeast E (t + 1))
    (hc : ∀ v, RIdeal (contraction E v) t) : RIdeal E t := by
  by_contra hn
  obtain ⟨w, hbad⟩ := unit_cost_obstruction hn hc
  by_cases hV : Nonempty (Fin n)
  · obtain ⟨v⟩ := hV
    have hcovy : Cover (contraction E v) t (fun _ => 1) := by
      intro f hf
      obtain ⟨e, he, rfl⟩ := mem_image.mp hf
      have hwidth := hw e he
      by_cases hv : v ∈ e
      · have hcard := card_erase_add_one hv
        simpa using (show t ≤ (e.erase v).card by omega)
      · simpa [erase_eq_of_notMem hv] using (show t ≤ e.card by omega)
    obtain ⟨B, hB, hcost⟩ := hc v w _ hcovy
    exact (hbad B (trans_con_imp hB)).not_ge (by simpa using hcost)
  · have hTrans : Trans E ∅ := by
      intro e he
      have hcard := hw e he
      obtain ⟨v, _⟩ := card_pos.mp (show 0 < e.card by omega)
      exact (hV ⟨v⟩).elim
    simpa using hbad ∅ hTrans

/-- If a singleton is an edge of a clutter, its vertex contributes a
mandatory cost. The deletion pays for the remaining transversal. -/
theorem rIdeal_of_singleton_deletion (hE : IsClutter E) {v : Fin n}
    (hs : {v} ∈ E) (hd : RIdeal (deletion E v) t) : RIdeal E t := by
  intro w y hy
  have hforced : t ≤ y v := by simpa using hy {v} hs
  let z (x : Fin n) := if x = v then 0 else y x
  have hz : Cover (deletion E v) t z := by
    intro e he
    obtain ⟨heE, hv⟩ := mem_filter.mp he
    have hsum : ∑ x ∈ e, z x = ∑ x ∈ e, y x := sum_congr rfl fun x hx => by
      have hne : x ≠ v := fun h => hv (h ▸ hx)
      simp [z, hne]
    rw [hsum]
    exact hy e heE
  obtain ⟨B, hB, hcost⟩ := hd w z hz
  refine ⟨insert v B, ?_, ?_⟩
  · intro e he
    by_cases hv : v ∈ e
    · have heq := hE {v} hs e he (singleton_subset_iff.mpr hv)
      exact ⟨v, heq ▸ mem_singleton_self v, mem_insert_self ..⟩
    · obtain ⟨x, hx, hxB⟩ := hB e (mem_filter.mpr ⟨he, hv⟩)
      exact ⟨x, hx, mem_insert_of_mem hxB⟩
  · have hsplit : (∑ x, w x * z x) + w v * y v = ∑ x, w x * y x := by
      rw [← sum_erase_add univ (fun x => w x * z x) (mem_univ v)]
      simp only [z, ite_eq_left rfl, Nat.mul_zero, Nat.add_zero]
      rw [← sum_erase_add univ (fun x => w x * y x) (mem_univ v)]
      congr 1
      exact sum_congr rfl fun x hx => by simp [(mem_erase.mp hx).1]
    have hins : (∑ x ∈ insert v B, w x) ≤ (∑ x ∈ B, w x) + w v := by
      by_cases hv : v ∈ B <;> simp [hv, Nat.add_comm]
    calc
      _ ≤ t * ((∑ x ∈ B, w x) + w v) := Nat.mul_le_mul_left _ hins
      _ = t * (∑ x ∈ B, w x) + w v * t := by rw [Nat.mul_add, Nat.mul_comm t (w v)]
      _ ≤ (∑ x, w x * z x) + w v * y v :=
        Nat.add_le_add hcost (Nat.mul_le_mul_left _ hforced)
      _ = _ := hsplit

theorem minorMinimal3_minEdge_ge2 (hE : IsClutter E) (hm : MinorMinimal E 3) :
    AtLeast E 2 := by
  intro e he
  by_contra! hsmall
  rcases Nat.eq_zero_or_pos e.card with hz | hp
  · have hempty := card_eq_zero.mp hz
    exact hm.1 (rIdeal_of_empty_edge (hempty ▸ he) (by decide))
  · obtain ⟨v, hv⟩ := card_eq_one.mp (show e.card = 1 by omega)
    exact hm.1 (rIdeal_of_singleton_deletion hE (hv ▸ he) (hm.2 v).1)

theorem minorMinimal3_minEdge_le3 (hm : MinorMinimal E 3) : ∃ e ∈ E, e.card ≤ 3 := by
  by_contra! hall
  exact hm.1 (threshold (fun e he => hall e he) (fun v => (hm.2 v).2))

/-- Automatic 2-idealness at width at least three, at every order. -/
theorem minorMinimal3_width3_two_ideal (hm : MinorMinimal E 3)
    (hw : AtLeast E 3) : RIdeal E 2 :=
  threshold hw (fun v => rIdeal_mono (hm.2 v).2 (by decide) (by decide))

/-- Theorem 1.1(1), both width bounds and the width-three conclusion. -/
theorem minorMinimal3_width_classification (hE : IsClutter E)
    (hm : MinorMinimal E 3) :
    AtLeast E 2 ∧ (∃ e ∈ E, e.card ≤ 3) ∧ (AtLeast E 3 → RIdeal E 2) :=
  ⟨minorMinimal3_minEdge_ge2 hE hm, minorMinimal3_minEdge_le3 hm,
    minorMinimal3_width3_two_ideal hm⟩

end Ding
