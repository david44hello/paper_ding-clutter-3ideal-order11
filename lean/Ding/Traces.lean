/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Ding.Definitions
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic
@[expose] public section
namespace Ding
open Finset

/-- Delete outside W ∪ C, then contract C. Supersets of surviving minimal rows
may still be present; upward membership is unaffected. -/
def trace {n : ℕ} (E : Fam n) (W C : Finset (Fin n)) : Fam n :=
  (E.filter (fun e => e ⊆ W ∪ C)).image (fun e => e \ C)

theorem trace_upward {n : ℕ} (E : Fam n) (W C S : Finset (Fin n)) (hs : S ⊆ W) :
    ContainsEdge (trace E W C) S ↔ ContainsEdge E (C ∪ S) := by
  unfold ContainsEdge trace
  constructor
  · rintro ⟨a,ha,has⟩
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    refine ⟨e,(mem_filter.mp he).1,fun v hv => ?_⟩
    by_cases h : v ∈ C
    · exact mem_union_left _ h
    · exact mem_union_right _ (has (mem_sdiff.mpr ⟨hv,h⟩))
  · rintro ⟨e,he,hsub⟩
    refine ⟨e \ C, mem_image_of_mem _ (mem_filter.mpr ⟨he,?_⟩),?_⟩
    · intro v hv
      exact (mem_union.mp (hsub hv)).elim (mem_union_right W) (fun h => mem_union_left _ (hs h))
    · intro v hv
      exact (mem_union.mp (hsub (mem_sdiff.mp hv).1)).resolve_left (mem_sdiff.mp hv).2

theorem trace_supported {n : ℕ} {E : Fam n} {W C e : Finset (Fin n)}
    (he : e ∈ trace E W C) : e ⊆ W := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  intro v hv
  exact (mem_union.mp ((mem_filter.mp ha).2 (mem_sdiff.mp hv).1)).resolve_right (mem_sdiff.mp hv).2

theorem regular_transversal_bound {n : ℕ} (H : Fam n) (B : Finset (Fin n)) (d : ℕ)
    (hit : Trans H B) (deg : ∀ v ∈ B, (H.filter fun e => v ∈ e).card ≤ d) :
    H.card ≤ B.card * d := by
  have h := Finset.card_nsmul_le_card_nsmul (R := ℕ) (s := H) (t := B) (fun e v => v ∈ e)
    (m := 1) (n := d) (fun e he => ?_) (fun v hv => deg v hv)
  · simpa using h
  · obtain ⟨v,hve,hvb⟩ := hit e he
    exact card_pos.mpr ⟨v,mem_filter.mpr ⟨hvb,hve⟩⟩

private theorem indicator_sum {n : ℕ} (s t : Finset (Fin n)) :
    (∑ v ∈ s, if v ∈ t then 1 else 0) = (s ∩ t).card := by
  rw [← sum_filter]
  simp [filter_mem_eq_inter]

/-- Counting obstruction behind the odd-cycle and small cubic trace tests.
Every test row containing a surviving edge is hit by every transversal.
If the number of sites is not divisible by d, an all-ones d-cover is too cheap. -/
theorem regular_trace_obstruction {n : ℕ} (T H : Fam n) (W : Finset (Fin n)) (d : ℕ)
    (hI : RIdeal T d) (supp : ∀ e ∈ T, e ⊆ W) (hsupp : ∀ h ∈ H, h ⊆ W)
    (hrows : H.card = W.card) (hdeg : ∀ v ∈ W, (H.filter fun e => v ∈ e).card ≤ d)
    (hdiv : ¬d ∣ W.card) (htest : ∀ h ∈ H, ContainsEdge T h) :
    ∃ e ∈ T, e.card < d := by
  by_contra! hmin
  let a : Fin n → ℕ := fun v => if v ∈ W then 1 else 0
  have hc : Cover T d a := by
    intro e he
    simpa only [a,indicator_sum,inter_eq_left.mpr (supp e he)] using hmin e he
  obtain ⟨B,hB,hcost⟩ := hI a a hc
  have total : (∑ v, a v * a v) = W.card := by
    simp [a]
  rw [total] at hcost
  change d * (∑ v ∈ B, if v ∈ W then 1 else 0) ≤ W.card at hcost
  rw [indicator_sum] at hcost
  have hit : Trans H (B ∩ W) := by
    intro e he
    obtain ⟨g,hg,hge⟩ := htest e he
    obtain ⟨v,hv,hvb⟩ := hB g hg
    exact ⟨v,hge hv,mem_inter.mpr ⟨hvb,hsupp e he (hge hv)⟩⟩
  have lower := regular_transversal_bound H _ d hit (fun v hv => hdeg v (mem_inter.mp hv).2)
  rw [hrows,mul_comm] at lower
  exact hdiv ⟨_,le_antisymm lower hcost⟩

theorem spoke_trace_obstruction {n : ℕ} (T : Fam n) (W : Finset (Fin n)) (o : Fin n)
    (ho : o ∈ W) (hI : RIdeal T 2) (supp : ∀ e ∈ T, e ⊆ W)
    (hk : 2 ≤ (W.erase o).card) (hl : ContainsEdge T (W.erase o))
    (hs : ∀ v ∈ W.erase o, ContainsEdge T {o,v}) :
    ContainsEdge T {o} ∨ ∃ v ∈ W.erase o, ContainsEdge T ((W.erase o).erase v) := by
  classical
  let L := W.erase o
  change 2 ≤ L.card at hk
  by_contra! h
  have width : AtLeast T 2 := by
    intro e he
    by_contra! hsmall
    by_cases hmem : o ∈ e
    · have hh : e = {o} := eq_singleton_iff_unique_mem.mpr ⟨hmem, fun v hv =>
        card_le_one.mp (by omega) v hv o hmem⟩
      exact h.1 ⟨e,he,hh.le⟩
    · obtain ⟨v,hv,hn⟩ : ∃ v ∈ L, v ∉ e := by
        by_contra! hs
        have hle := Finset.card_le_card (show L ⊆ e from hs)
        omega
      apply h.2 v hv
      exact ⟨e,he,fun u hu => mem_erase.mpr ⟨fun e' => hn (e' ▸ hu),
        mem_erase.mpr ⟨fun e' => hmem (e' ▸ hu),supp e he hu⟩⟩⟩
  let w := fun v : Fin n => (if v ∈ L then 1 else 0) + (if o = v then L.card-1 else 0)
  have cost (S : Finset (Fin n)) : ∑ v ∈ S, w v =
      (S ∩ L).card + (if o ∈ S then L.card-1 else 0) := by
    simp [w,sum_add_distrib]
  obtain ⟨B,hB,hcost⟩ := hI w (fun _ => 1) (fun e he => by simpa using width e he)
  simp only [mul_one] at hcost
  rw [cost,cost] at hcost
  simp only [univ_inter,mem_univ,ite_true] at hcost
  have meets {S : Finset (Fin n)} (hS : ContainsEdge T S) : ∃ v ∈ S, v ∈ B := by
    obtain ⟨e,he,hsub⟩ := hS
    obtain ⟨v,hv,hvb⟩ := hB e he
    exact ⟨v,hsub hv,hvb⟩
  by_cases hb : o ∈ B
  · obtain ⟨v,hv,hvb⟩ := meets hl
    have hh : 0 < (B ∩ L).card := card_pos.mpr ⟨v,mem_inter.mpr ⟨hvb,hv⟩⟩
    simp only [ite_eq_left hb] at hcost
    omega
  · have sub : L ⊆ B := by
      intro v hv
      obtain ⟨u,hu,hub⟩ := meets (hs v hv)
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl | rfl
      · contradiction
      · exact hub
    simp only [inter_eq_right.mpr sub,ite_eq_right hb,add_zero] at hcost
    omega
end Ding
