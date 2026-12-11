/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Ding.Small
public import Ding.Minors
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace Ding
open Finset

private def loadOf {n : ℕ} (B : Finset (Fin n)) (a : ℕ) (u : Fin n) : ℕ :=
  if u ∈ B then a else 0

private theorem load_cost {n : ℕ} (w : Fin n → ℕ) (B : Finset (Fin n)) (a : ℕ) :
    (∑ u, w u * loadOf B a u) = a * ∑ u ∈ B, w u := by
  simp only [loadOf, mul_ite, mul_zero, sum_ite_mem_eq, ← sum_mul, Nat.mul_comm a]

/-- If a cover contains a total of r copies of three transversal types,
a cheapest type has weight at most one r-th of the cover cost for positive r. -/
private theorem round_three {n r : ℕ} {E : Fam n} (w y : Fin n → ℕ)
    {P Q R : Finset (Fin n)} (hP : Trans E P) (hQ : Trans E Q) (hR : Trans E R)
    (a b c : ℕ) (hr : a + b + c = r)
    (hload : ∀ u, loadOf P a u + loadOf Q b u + loadOf R c u ≤ y u) :
    ∃ B, Trans E B ∧ r * (∑ u ∈ B, w u) ≤ ∑ u, w u * y u := by
  let S : Fam n := {P,Q,R}
  let cost (B : Finset (Fin n)) := ∑ u ∈ B, w u
  obtain ⟨B, hB, hmin⟩ := S.exists_min_image cost ⟨P, by simp [S]⟩
  have hT : Trans E B := by
    rcases (by simpa [S] using hB : B = P ∨ B = Q ∨ B = R) with rfl | rfl | rfl
    · exact hP
    · exact hQ
    · exact hR
  refine ⟨B, hT, ?_⟩
  calc
    r * cost B = a * cost B + b * cost B + c * cost B := by rw [← hr, Nat.add_mul, Nat.add_mul]
    _ ≤ a * cost P + b * cost Q + c * cost R := Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_left a (hmin P (by simp [S])))
        (Nat.mul_le_mul_left b (hmin Q (by simp [S])))) (Nat.mul_le_mul_left c (hmin R (by simp [S])))
    _ = ∑ u, w u * (loadOf P a u + loadOf Q b u + loadOf R c u) := by
      simp only [Nat.mul_add, sum_add_distrib, load_cost, cost]
    _ ≤ _ := sum_le_sum fun u _ => Nat.mul_le_mul_left _ (hload u)

private def label (v i : Fin 5) : Fin 5 := v + i

private theorem label_eq {v i j : Fin 5} : label v i = label v j ↔ i = j := by
  exact (by decide +kernel : ∀ v i j : Fin 5, label v i = label v j ↔ i = j) v i j

private theorem positions : ∀ v u : Fin 5,
    u = label v 0 ∨ u = label v 1 ∨ u = label v 2 ∨ u = label v 3 ∨ u = label v 4 := by
  decide +kernel

/-- Deleting v leaves two triples. Relative positions 1 and 4 are common,
and relative positions 2 and 3 meet the two rows separately. -/
private theorem delete_incidence : ∀ v : Fin 5,
    let E := deletion c5BlockerTriples v
    {label v 1, label v 4, label v 2} ∈ E ∧ {label v 1, label v 4, label v 3} ∈ E ∧
    Trans E {label v 1} ∧ Trans E {label v 4} ∧ Trans E {label v 2, label v 3} := by
  unfold Trans
  decide +kernel

/-- Contracting v gives the consecutive pairs of the path 1,3,2,4.
All three indicated transversals also meet every redundant raw row. -/
private theorem contract_incidence : ∀ v : Fin 5,
    let E := contraction c5BlockerTriples v
    {label v 1, label v 3} ∈ E ∧ {label v 3, label v 2} ∈ E ∧ {label v 2, label v 4} ∈ E ∧
    Trans E {label v 1, label v 2} ∧ Trans E {label v 3, label v 2} ∧
    Trans E {label v 3, label v 4} := by
  unfold Trans
  decide +kernel

private theorem c5_delete_ideal (r : ℕ) (v : Fin 5) :
    RIdeal (deletion c5BlockerTriples v) r := by
  intro w y hy
  obtain ⟨h₂, h₃, hP, hQ, hR⟩ := delete_incidence v
  have hy₂ := hy _ h₂
  have hy₃ := hy _ h₃
  simp +decide [label_eq] at hy₂ hy₃
  let a := min r (y (label v 1))
  let b := min (r-a) (y (label v 4))
  let c := r-a-b
  apply round_three w y hP hQ hR a b c
  · dsimp only [a,b,c]
    omega
  · intro u
    rcases positions v u with h | h | h | h | h <;> rw [h] <;>
      simp +decide [loadOf, label_eq] <;> dsimp only [a,b,c] <;> omega

private theorem c5_contract_ideal (r : ℕ) (v : Fin 5) :
    RIdeal (contraction c5BlockerTriples v) r := by
  intro w y hy
  obtain ⟨h₁₃, h₃₂, h₂₄, hP, hQ, hR⟩ := contract_incidence v
  have hy₁₃ := hy _ h₁₃
  have hy₃₂ := hy _ h₃₂
  have hy₂₄ := hy _ h₂₄
  simp +decide [label_eq] at hy₁₃ hy₃₂ hy₂₄
  -- The two leaves supply the deficits of the internal vertices 3 and 2.
  let a := r - y (label v 3)
  let c := r - y (label v 2)
  let b := r-a-c
  apply round_three w y hP hQ hR a b c
  · dsimp only [a,b,c]
    omega
  · intro u
    rcases positions v u with h | h | h | h | h <;> rw [h] <;>
      simp +decide [loadOf, label_eq] <;> dsimp only [a,b,c] <;> omega

theorem blocker_c5Edges_firstMinors_ideal (r : ℕ) (v : Fin 5) :
    RIdeal (deletion (blocker c5Edges) v) r ∧ RIdeal (contraction (blocker c5Edges) v) r := by
  rw [blocker_c5Edges]
  exact ⟨c5_delete_ideal r v, c5_contract_ideal r v⟩

theorem blocker_c5Edges_minorMinimal_three : MinorMinimal (blocker c5Edges) 3 :=
  ⟨blocker_c5Edges_not_rIdeal_three, blocker_c5Edges_firstMinors_ideal 3⟩

/-- Every nonempty sequence begins with an ideal first minor at every positive demand. -/
theorem blocker_c5Edges_properMinor_ideal {r : ℕ} (hr : 0 < r) (ops : List (MinorOp 5))
    (hne : ops ≠ []) : RIdeal (runMinor (blocker c5Edges) ops) r := by
  cases ops with
  | nil => exact (hne rfl).elim
  | cons a tail =>
    refine rIdeal_minor_closed (E := a.apply (blocker c5Edges)) ?_ hr tail
    cases a with
    | delete v => exact (blocker_c5Edges_firstMinors_ideal r v).1
    | contract v => exact rIdeal_minimize_iff.mpr (blocker_c5Edges_firstMinors_ideal r v).2

theorem blocker_c5Edges_width_three :
    IsClutter (blocker c5Edges) ∧ AtLeast (blocker c5Edges) 3 ∧
      ∃ e ∈ blocker c5Edges, e.card = 3 := by
  rw [blocker_c5Edges]
  refine ⟨?_, fun e he => (c5BlockerTriples_edge_card e he).ge, ?_⟩
  · unfold IsClutter
    decide +kernel
  · obtain ⟨e, he⟩ := card_pos.mp (show 0 < c5BlockerTriples.card by rw [c5BlockerTriples_card]; decide)
    exact ⟨e, he, c5BlockerTriples_edge_card e he⟩


end Ding
