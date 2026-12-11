/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Ding.BlockerCertificate
@[expose] public section

namespace Ding
open Finset

/-- The five-cycle, with vertices in cyclic order. -/
def c5Edges : Fam 5 := univ.image fun i : Fin 5 => {i, i + 1}

def c5BlockerTriples : Fam 5 := univ.image fun i : Fin 5 => {i, i + 2, i + 4}

private theorem c5_dual :
    (∀ B, Trans c5Edges B ↔ ∃ f ∈ c5BlockerTriples, f ⊆ B) ∧
    (∀ B, Trans c5BlockerTriples B ↔ ∃ e ∈ c5Edges, e ⊆ B) := by
  apply trans_iff_of_blockerPartitionCheck (List.finRange 5)
  · decide +kernel
  · decide +kernel

theorem blocker_c5Edges : blocker c5Edges = c5BlockerTriples := by
  apply blocker_eq_of_trans_iff _ c5_dual.1
  unfold IsClutter
  decide +kernel

theorem c5BlockerTriples_card : c5BlockerTriples.card = 5 := by decide +kernel

theorem c5BlockerTriples_edge_card : ∀ e ∈ c5BlockerTriples, e.card = 3 := by decide +kernel

theorem trans_blocker_c5Edges_iff (B : Finset (Fin 5)) :
    Trans (blocker c5Edges) B ↔ ∃ e ∈ c5Edges, e ⊆ B := by
  rw [blocker_c5Edges]
  exact c5_dual.2 B

theorem blocker_blocker_c5Edges : blocker (blocker c5Edges) = c5Edges := by
  apply blocker_eq_of_trans_iff _ trans_blocker_c5Edges_iff
  unfold IsClutter
  decide +kernel

theorem c5Edges_edge_card : ∀ e ∈ c5Edges, e.card = 2 := by decide +kernel

theorem trans_blocker_c5Edges_card_ge {B : Finset (Fin 5)}
    (hB : Trans (blocker c5Edges) B) : 2 ≤ B.card := by
  obtain ⟨e, he, hs⟩ := (trans_blocker_c5Edges_iff B).1 hB
  exact (c5Edges_edge_card e he) ▸ card_le_card hs

theorem blocker_c5Edges_not_rIdeal_three : ¬ RIdeal (blocker c5Edges) 3 := by
  apply not_rIdeal_of_card_gap (k := 2) _ (fun _ => trans_blocker_c5Edges_card_ge) (by decide)
  rw [blocker_c5Edges]
  exact fun e he => (c5BlockerTriples_edge_card e he).ge

/-- The seven cyclic translates of the Fano difference set. -/
def fanoLines : Fam 7 := univ.image fun i : Fin 7 => {i, i + 1, i + 3}

theorem fanoLines_card : fanoLines.card = 7 := by decide +kernel

theorem fanoLines_edge_card : ∀ e ∈ fanoLines, e.card = 3 := by decide +kernel

/-- Every pair of distinct points determines exactly one of the displayed lines. -/
theorem fanoLines_pair (i j : Fin 7) (hne : i ≠ j) :
    (fanoLines.filter (fun e => i ∈ e ∧ j ∈ e)).card = 1 := by
  revert hne j i
  decide +kernel

theorem trans_fanoLines_iff (B : Finset (Fin 7)) :
    Trans fanoLines B ↔ ∃ e ∈ fanoLines, e ⊆ B := by
  apply (trans_iff_of_blockerPartitionCheck (E := fanoLines) (F := fanoLines)
    (List.finRange 7) (by decide +kernel) (by decide +kernel)).1

theorem blocker_fanoLines : blocker fanoLines = fanoLines := by
  apply blocker_eq_of_trans_iff _ trans_fanoLines_iff
  unfold IsClutter
  decide +kernel

theorem trans_fanoLines_card_ge {B : Finset (Fin 7)} (hB : Trans fanoLines B) :
    3 ≤ B.card := by
  obtain ⟨e, he, hs⟩ := (trans_fanoLines_iff B).1 hB
  exact (fanoLines_edge_card e he) ▸ card_le_card hs

theorem fanoLines_not_rIdeal_three : ¬ RIdeal fanoLines 3 :=
  not_rIdeal_of_card_gap (fun e he => (fanoLines_edge_card e he).ge)
    (fun _ => trans_fanoLines_card_ge) (by decide)


end Ding
