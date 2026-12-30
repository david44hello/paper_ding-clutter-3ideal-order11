/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Ding.Blocker
public import Ding.Threshold
import Mathlib.Data.Finset.Max

@[expose] public section
namespace Ding
open Finset

private def windowFrom (s : Fin 11) : Finset (Fin 11) := {s, s + 1, s + 2, s + 3}

/-- The seven possible starts in linear order, starting immediately after the cut. -/
private def cutStart (v : Fin 11) (i : Fin 7) : Fin 11 :=
  v + 1 + ⟨i.val, i.isLt.trans (by decide : 7 < 11)⟩

private def cutWindow (v : Fin 11) (i : Fin 7) : Finset (Fin 11) :=
  windowFrom (cutStart v i)

private theorem cutWindow_mem (v : Fin 11) (i : Fin 7) : cutWindow v i ∈ c11Four :=
  mem_image_of_mem _ (mem_univ (cutStart v i))

private theorem cutWindow_avoids : ∀ (v : Fin 11) (i : Fin 7), v ∉ cutWindow v i := by
  decide +kernel

private theorem cutWindow_starts : ∀ v s : Fin 11, v ∉ windowFrom s →
    ∃ i : Fin 7, cutStart v i = s := by decide +kernel

private theorem exists_cutWindow {v : Fin 11} {W : Finset (Fin 11)} (hW : W ∈ c11Four)
    (hv : v ∉ W) : ∃ i : Fin 7, cutWindow v i = W := by
  change W ∈ univ.image windowFrom at hW
  obtain ⟨s, _, rfl⟩ := mem_image.mp hW
  obtain ⟨i, hi⟩ := cutWindow_starts v s hv
  exact ⟨i, congrArg windowFrom hi⟩

/-- Membership is a linear interval in the coordinate measured from v+1. -/
private theorem mem_cutWindow_iff : ∀ (v x : Fin 11) (i : Fin 7),
    x ∈ cutWindow v i ↔
      i.val ≤ (x - (v + 1)).val ∧ (x - (v + 1)).val < i.val + 4 := by
  decide +kernel

private theorem cutWindow_trans (v : Fin 11) (i : Fin 7) :
    Trans (contraction (blocker c11Four) v) (cutWindow v i) := by
  have ht := (trans_blocker_c11Four_iff (cutWindow v i)).2 ⟨_, cutWindow_mem v i, Subset.rfl⟩
  intro e he
  obtain ⟨f, hf, rfl⟩ := mem_image.mp he
  obtain ⟨x, hxf, hx⟩ := ht f hf
  have hne : x ≠ v := fun h => cutWindow_avoids v i (h ▸ hx)
  exact ⟨x, mem_erase.mpr ⟨hne, hxf⟩, hx⟩

/-- A set of total capacity below two can be avoided by an everywhere-positive window. -/
private theorem positive_window_avoiding (v : Fin 11) {y : Fin 11 → ℕ}
    (hy : Cover (contraction (blocker c11Four) v) 2 y)
    (L : Finset (Fin 11)) (hL : (∑ x ∈ L, y x) < 2) :
    ∃ i : Fin 7, (∀ x ∈ cutWindow v i, 0 < y x) ∧
      ∀ x ∈ cutWindow v i, x ∉ L := by
  let Z := univ.filter (fun x => y x = 0)
  let T := insert v (Z ∪ L)
  have hT : ¬ Trans c11Four T := by
    intro ht
    obtain ⟨e, he, hs⟩ := (trans_c11Four_iff T).1 ht
    have he' : e ∈ blocker c11Four := by rwa [blocker_c11Four]
    have sub : e.erase v ⊆ Z ∪ L := by
      intro x hx
      exact (mem_insert.mp (hs (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
    have hsum : (∑ x ∈ Z ∪ L, y x) = ∑ x ∈ L, y x := by
      symm
      apply sum_subset subset_union_right
      intro x hx hxl
      exact (mem_filter.mp ((mem_union.mp hx).resolve_right hxl)).2
    exact hL.not_ge ((hy _ (mem_image_of_mem _ he')).trans
      ((sum_le_sum_of_subset sub).trans_eq hsum))
  unfold Trans at hT
  push Not at hT
  obtain ⟨W, hW, havoid⟩ := hT
  obtain ⟨i, rfl⟩ := exists_cutWindow hW (fun hv => havoid v hv (mem_insert_self ..))
  have avoid (x) (hx : x ∈ cutWindow v i) : x ∉ Z ∪ L :=
    fun h => havoid x hx (mem_insert_of_mem h)
  refine ⟨i, ?_, fun x hx hLx => avoid x hx (mem_union_right _ hLx)⟩
  intro x hx
  exact Nat.pos_of_ne_zero fun hz => avoid x hx (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hz⟩))

/-- Every 2-cover of a single contraction contains two four-interval transversals,
counting multiplicity at points belonging to both. -/
theorem blocker_c11Four_contraction_two_windows (v : Fin 11) (y : Fin 11 → ℕ)
    (hy : Cover (contraction (blocker c11Four) v) 2 y) :
    ∃ A ∈ c11Four, ∃ B ∈ c11Four, v ∉ A ∧ v ∉ B ∧
      Trans (contraction (blocker c11Four) v) A ∧
      Trans (contraction (blocker c11Four) v) B ∧
      ∀ x, (if x ∈ A then 1 else 0) + (if x ∈ B then 1 else 0) ≤ y x := by
  let S := univ.filter (fun i : Fin 7 => ∀ x ∈ cutWindow v i, 0 < y x)
  obtain ⟨i, hi, _⟩ := positive_window_avoiding v hy ∅ (by simp)
  have hS : S.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let a := S.min' hS
  let b := S.max' hS
  have ha : ∀ x ∈ cutWindow v a, 0 < y x := (mem_filter.mp (S.min'_mem hS)).2
  have hb : ∀ x ∈ cutWindow v b, 0 < y x := (mem_filter.mp (S.max'_mem hS)).2
  refine ⟨_, cutWindow_mem v a, _, cutWindow_mem v b, cutWindow_avoids v a,
    cutWindow_avoids v b, cutWindow_trans v a, cutWindow_trans v b, ?_⟩
  intro x
  by_cases hxa : x ∈ cutWindow v a
  · by_cases hxb : x ∈ cutWindow v b
    · simp [hxa, hxb]
      by_contra! hone
      obtain ⟨k, hk, hmiss⟩ := positive_window_avoiding v hy {x} (by simpa using hone)
      have hkS : k ∈ S := mem_filter.mpr ⟨mem_univ _, hk⟩
      have hak : a.val ≤ k.val := S.min'_le k hkS
      have hkb : k.val ≤ b.val := S.le_max' k hkS
      have hright := ((mem_cutWindow_iff v x a).1 hxa).2
      have hleft := ((mem_cutWindow_iff v x b).1 hxb).1
      have hxk := (mem_cutWindow_iff v x k).2 ⟨hkb.trans hleft, by omega⟩
      exact hmiss x hxk (mem_singleton_self _)
    · simp [hxa, hxb]
      have hp := ha x hxa
      omega
  · by_cases hxb : x ∈ cutWindow v b
    · simp [hxa, hxb]
      have hp := hb x hxb
      omega
    · simp [hxa, hxb]

/-- The less expensive of the two windows witnesses weighted 2-ideality. -/
theorem blocker_c11Four_contraction_rIdeal_two (v : Fin 11) :
    RIdeal (contraction (blocker c11Four) v) 2 := by
  intro w y hy
  obtain ⟨A, _, B, _, _, _, hA, hB, hcap⟩ := blocker_c11Four_contraction_two_windows v y hy
  have hw : (∑ x ∈ A, w x) + (∑ x ∈ B, w x) ≤ ∑ x, w x * y x := calc
    _ = ∑ x, w x * ((if x ∈ A then 1 else 0) + (if x ∈ B then 1 else 0)) := by
      simp [Nat.mul_add, mul_ite, sum_add_distrib]
    _ ≤ _ := sum_le_sum fun x _ => Nat.mul_le_mul_left _ (hcap x)
  by_cases h : (∑ x ∈ A, w x) ≤ ∑ x ∈ B, w x
  · exact ⟨A, hA, by omega⟩
  · exact ⟨B, hB, by omega⟩

/-- The explicit nonsquare blocker of the four-interval circulant is 2-ideal. -/
theorem blocker_c11Four_rIdeal_two : RIdeal (blocker c11Four) 2 :=
  threshold blocker_c11Four_width blocker_c11Four_contraction_rIdeal_two

end Ding
