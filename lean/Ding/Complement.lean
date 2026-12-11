/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Ding.Minors
public import Ding.Threshold
import Mathlib.Tactic
@[expose] public section
namespace Ding
open Finset

/-- Lemma 2.4(3). The complement of any transversal of a minimal obstruction
leaves at most one vertex of some edge. The weighted proof uses a minimum
transversal at the cost vector that separates the all-ones cover. -/
theorem complement_obstruction {n : ℕ} {E : Fam n} (hm : MinorMinimal E 3)
    {B : Finset (Fin n)} (hB : Trans E B) : ∃ e ∈ E, (e \ B).card ≤ 1 := by
  by_contra! hneg
  have h0 : ∅ ∉ E := fun he => hm.1 (rIdeal_of_empty_edge he (by decide))
  obtain ⟨e,he,_⟩ := minorMinimal3_minEdge_le3 hm
  obtain ⟨v,_,hv⟩ := hB e he
  let y := fun x : Fin n => if x ∈ B then 0 else 1
  have hc : Cover E 2 y := by
    intro a ha
    have h : a \ B = a.filter (fun x => x ∉ B) := by ext; simp
    have hh := hneg a ha
    rw [h,card_eq_sum_ones,sum_filter] at hh
    simpa [y] using Nat.succ_le_of_lt hh
  obtain ⟨w,hfail⟩ := unit_cost_obstruction hm.1 (fun x => (hm.2 x).2)
  obtain ⟨T,hT,ht⟩ := (rIdeal_mono (hm.2 v).2 (by decide : 0 < 2) (by decide)) w y
    (cover_restrict hc (by simp [y,hv]))
  have hT' := trans_con_imp hT
  obtain ⟨K,hK,eq⟩ := exists_trans_tau w h0
  have h1 := hfail K hK
  rw [eq] at h1
  have h2 := tauR_le_trans (r := 1) w h0 hT'
  have h3 := tauR_le_trans (r := 1) w h0 hB
  have h4 : (∑ x, w x * y x) + (∑ x ∈ B, w x) = ∑ x, w x := by
    rw [← Finset.sum_ite_mem_eq B w, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases h : x ∈ B <;> simp [y,h]
  omega

/-- In width three, a two-site transversal lies together in a minimum triple. -/
theorem covering_pair_in_triple {n : ℕ} {E : Fam n} (hm : MinorMinimal E 3)
    (hw : AtLeast E 3) {B : Finset (Fin n)} (hc : B.card = 2) (hB : Trans E B) :
    ∃ e ∈ E, e.card = 3 ∧ B ⊆ e := by
  obtain ⟨e,he,h⟩ := complement_obstruction hm hB
  have eq := card_sdiff_add_card_inter e B
  have hl := hw e he
  have hu : (e ∩ B).card ≤ B.card := card_le_card inter_subset_right
  have hh : e ∩ B = B := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact ⟨e,he,by omega,hh ▸ inter_subset_left⟩
end Ding
