/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Ding.Definitions
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Find

@[expose] public section
namespace Ding
open Finset
variable {n r t : ℕ} {E : Fam n}

/-- If an empty edge is present, positive-demand covers are infeasible. -/
theorem not_cover_of_empty_edge {y : Fin n → ℕ} (he : ∅ ∈ E) (hr : 0 < r) :
    ¬ Cover E r y := by
  intro h
  have := h ∅ he
  simp at this
  omega

theorem rIdeal_of_empty_edge (he : ∅ ∈ E) (hr : 0 < r) : RIdeal E r := by
  intro w y hy
  exact (not_cover_of_empty_edge he hr hy).elim

private def copies (B : Finset (Fin n)) (k : ℕ) (v : Fin n) := if v ∈ B then k else 0

private theorem copies_cover {B : Finset (Fin n)} (h : Trans E B) (k : ℕ) :
    Cover E k (copies B k) := by
  intro e he
  obtain ⟨v, hv, hvB⟩ := h e he
  simpa [copies, hvB] using
    (Finset.single_le_sum (f := copies B k) (fun _ _ => Nat.zero_le _) hv)

private theorem copies_cost (B : Finset (Fin n)) (k : ℕ) (w : Fin n → ℕ) :
    (∑ v, w v * copies B k v) = k * ∑ v ∈ B, w v := by
  simpa only [copies, mul_ite, mul_zero, Nat.mul_comm k, Finset.sum_mul] using
    (Finset.sum_ite_mem_eq B (fun v => w v * k))

theorem exists_cover_cost (E : Fam n) (r : ℕ) (w : Fin n → ℕ) (hE : ∅ ∉ E) :
    ∃ k, ∃ y, Cover E r y ∧ (∑ v, w v * y v) = k := by
  have hu : Trans E univ := by
    intro e he
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr (fun h => hE (h ▸ he))
    exact ⟨v, hv, mem_univ _⟩
  exact ⟨_, _, copies_cover hu r, rfl⟩

/-- The minimum weighted cost of an integral demand-`r` cover on a feasible family. -/
noncomputable def tauR (E : Fam n) (r : ℕ) (w : Fin n → ℕ) (hE : ∅ ∉ E) : ℕ := by
  classical
  exact Nat.find (exists_cover_cost E r w hE)

theorem tauR_attained (E : Fam n) (r : ℕ) (w : Fin n → ℕ) (hE : ∅ ∉ E) :
    ∃ y, Cover E r y ∧ (∑ v, w v * y v) = tauR E r w hE := by
  classical
  exact Nat.find_spec (exists_cover_cost E r w hE)

theorem tauR_le_cost {y : Fin n → ℕ} (w : Fin n → ℕ) (hE : ∅ ∉ E) (hy : Cover E r y) :
    tauR E r w hE ≤ ∑ v, w v * y v := by
  classical
  exact Nat.find_min' (exists_cover_cost E r w hE) ⟨y, hy, rfl⟩

theorem tauR_le_trans {B : Finset (Fin n)} (w : Fin n → ℕ) (hE : ∅ ∉ E)
    (hB : Trans E B) : tauR E r w hE ≤ r * ∑ v ∈ B, w v := by
  exact (tauR_le_cost w hE (copies_cover hB r)).trans_eq (copies_cost B r w)

theorem exists_trans_tau (w : Fin n → ℕ) (hE : ∅ ∉ E) :
    ∃ B, Trans E B ∧ (∑ v ∈ B, w v) = tauR E 1 w hE := by
  obtain ⟨y, hy, hcost⟩ := tauR_attained E 1 w hE
  let B := univ.filter (fun v => 0 < y v)
  have hB : Trans E B := by
    intro e he
    have hpSum : 0 < ∑ u ∈ e, y u := hy e he
    obtain ⟨v, hv, hp⟩ := Finset.sum_pos_iff.mp hpSum
    exact ⟨v, hv, mem_filter.mpr ⟨mem_univ _, hp⟩⟩
  refine ⟨B, hB, le_antisymm ?_ (by simpa using tauR_le_trans (r := 1) w hE hB)⟩
  rw [← hcost, ← Finset.sum_ite_mem_eq B w]
  apply Finset.sum_le_sum
  intro v _
  split_ifs with hv
  · exact Nat.le_mul_of_pos_right _ (mem_filter.mp hv).2
  · exact Nat.zero_le _

/-- Equivalence with the paper's equality of weighted multicover minima. -/
theorem RIdeal_iff_tau (hE : ∅ ∉ E) : RIdeal E r ↔
    ∀ w, tauR E r w hE = r * tauR E 1 w hE := by
  constructor
  · intro h w
    obtain ⟨B, hB, hτ⟩ := exists_trans_tau w hE
    refine le_antisymm ((tauR_le_trans w hE hB).trans_eq (congrArg (r * ·) hτ)) ?_
    obtain ⟨y, hy, hc⟩ := tauR_attained E r w hE
    obtain ⟨T, hT, hTy⟩ := h w y hy
    have hmin : tauR E 1 w hE ≤ ∑ v ∈ T, w v := by simpa using tauR_le_trans (r := 1) w hE hT
    exact (Nat.mul_le_mul_left r hmin).trans (hTy.trans_eq hc)
  · intro h w y hy
    obtain ⟨B, hB, hτ⟩ := exists_trans_tau w hE
    exact ⟨B, hB, by rw [hτ, ← h w]; exact tauR_le_cost w hE hy⟩

/-- Pad a demand-`t` cover by copies of a minimum-weight transversal. -/
theorem rIdeal_mono (h : RIdeal E r) (ht : 0 < t) (htr : t ≤ r) : RIdeal E t := by
  by_cases hE : ∅ ∈ E
  · exact rIdeal_of_empty_edge hE ht
  intro w y hy
  obtain ⟨B, hB, hτ⟩ := exists_trans_tau w hE
  let k := r - t
  have hkt : t + k = r := Nat.add_sub_of_le htr
  have hpad : Cover E r (fun v => y v + copies B k v) := by
    intro e he
    rw [Finset.sum_add_distrib, ← hkt]
    exact Nat.add_le_add (hy e he) (copies_cover hB k e he)
  obtain ⟨T, hT, hle⟩ := h w _ hpad
  have hmin : (∑ v ∈ B, w v) ≤ ∑ v ∈ T, w v := by
    simpa [hτ] using tauR_le_trans (r := 1) w hE hT
  have hle' := (Nat.mul_le_mul_left r hmin).trans hle
  simp only [Nat.mul_add, Finset.sum_add_distrib, copies_cost] at hle'
  rw [← hkt, Nat.add_mul] at hle'
  exact ⟨B, hB, Nat.le_of_add_le_add_right hle'⟩

end Ding
