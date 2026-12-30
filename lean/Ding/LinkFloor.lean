/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Ding.Twins
import Mathlib.Tactic
@[expose] public section
namespace Ding
open Finset
variable {n : ℕ} {E : Fam n}

/-- In a minimal obstruction, a set meeting the link at v costs strictly
more than v in the integer separating weight. -/
theorem link_cost_gap (hm : MinorMinimal E 3) (hw : AtLeast E 3)
    {w : Fin n → ℕ} (hbad : ∀ B, Trans E B → (∑ x, w x) < 3 * ∑ x ∈ B, w x)
    (v : Fin n) (C : Finset (Fin n)) (hv : v ∉ C)
    (hit : ∀ e ∈ E, e.card = 3 → v ∈ e → ∃ x ∈ e, x ∈ C) :
    w v + 1 ≤ ∑ x ∈ C, w x := by
  let y := fun x : Fin n => (if x = v then 0 else 1) + (if x ∈ C then 1 else 0)
  have hcov : Cover (contraction E v) 3 y := by
    intro f hf
    obtain ⟨e,he,rfl⟩ := mem_image.mp hf
    have hbase : (∑ x ∈ e.erase v, if x = v then 0 else 1) = (e.erase v).card := by
      apply Eq.trans (sum_congr rfl (g := fun _ => 1) ?_) (by simp)
      intro x hx; simp [(mem_erase.mp hx).1]
    change 3 ≤ ∑ x ∈ e.erase v, ((if x = v then 0 else 1) + (if x ∈ C then 1 else 0))
    rw [sum_add_distrib,hbase]
    by_cases h : v ∈ e
    · have hcard := card_erase_of_mem h
      have hmin := hw e he
      by_cases eq : e.card = 3
      · obtain ⟨x,hxe,hxc⟩ := hit e he eq h
        have hne : x ≠ v := fun ex => hv (ex ▸ hxc)
        have step := single_le_sum (f := fun x => if x ∈ C then 1 else 0)
          (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hne,hxe⟩)
        simp only [ite_eq_left hxc] at step
        omega
      · omega
    · rw [erase_eq_of_notMem h]
      exact (hw e he).trans (Nat.le_add_right ..)
  obtain ⟨B,hB,hle⟩ := (hm.2 v).2 w y hcov
  have hstrict := hbad B (trans_of_contraction hB)
  have hcost : (∑ x, w x * y x) + w v = (∑ x, w x) + ∑ x ∈ C, w x := by
    simp only [y,mul_add,sum_add_distrib,mul_ite,mul_zero,mul_one]
    have hvsum : (∑ x : Fin n, if x = v then 0 else w x) + w v = ∑ x, w x := by
      rw [← Finset.sum_erase_add _ _ (mem_univ v)]
      rw [← Finset.sum_erase_add _ _ (mem_univ v)]
      simp only [ite_true,add_zero]
      congr 1
      apply sum_congr rfl; intro x hx; simp [(mem_erase.mp hx).1]
    simp only [← sum_filter,filter_mem_eq_inter,univ_inter]
    omega
  omega

/-- Lemma 2.4(1,2). One fractional blocker cover and one positive deficit
work simultaneously for every vertex and every transversal of its link. -/
theorem simultaneous_link_floor (hm : MinorMinimal E 3) (hw : AtLeast E 3) :
    ∃ (z : Fin n → ℝ) (δ : ℝ), 0 < δ ∧ (∀ x, 0 ≤ z x) ∧
      (∑ x, z x) = 3 - δ ∧ (∀ B, Trans E B → 1 ≤ ∑ x ∈ B, z x) ∧
      ∀ v (C : Finset (Fin n)), v ∉ C →
        (∀ e ∈ E, e.card = 3 → v ∈ e → ∃ x ∈ e, x ∈ C) →
        z v + δ ≤ ∑ x ∈ C, z x := by
  obtain ⟨w, hbad⟩ := unit_cost_obstruction hm.1 (fun v => (hm.2 v).2)
  let s : ℝ := ∑ x, (w x : ℝ)
  have hs : 0 ≤ s := sum_nonneg fun x _ => Nat.cast_nonneg _
  have hp : 0 < s+1 := by linarith
  let δ : ℝ := 3/(s+1)
  let z := fun x => δ*(w x : ℝ)
  have hd : 0 < δ := div_pos (by norm_num) hp
  have row (B : Finset (Fin n)) : (∑ x ∈ B, z x) = δ * ((∑ x ∈ B, w x : ℕ) : ℝ) := by
    simp [z,mul_sum]
  refine ⟨z,δ,hd,fun x => mul_nonneg hd.le (Nat.cast_nonneg _),?_,?_,?_⟩
  · rw [row]; unfold δ s; push_cast; field_simp; ring
  · intro B hB
    rw [row]
    have h : s+1 ≤ 3*((∑ x ∈ B, w x : ℕ):ℝ) := by
      dsimp [s]; exact_mod_cast Nat.succ_le_of_lt (hbad B hB)
    unfold δ; rw [div_mul_eq_mul_div,le_div_iff₀ hp,one_mul]; exact h
  · intro v C hv hit
    rw [row]
    have h : (w v:ℝ)+1 ≤ ((∑ x ∈ C, w x : ℕ):ℝ) := by
      exact_mod_cast link_cost_gap hm hw hbad v C hv hit
    simpa [z,mul_add] using mul_le_mul_of_nonneg_left h hd.le
end Ding
