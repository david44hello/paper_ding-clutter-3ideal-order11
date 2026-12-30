/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Ding.BlockerCertificate
import Mathlib.Tactic.FinCases
@[expose] public section

namespace Ding
open Finset

-- The two equalities below check the cyclic row formulas against these encodings.
private def intervalMasks : List ℕ := [15, 30, 60, 120, 240, 480, 960, 1920, 1793, 1539, 1031]
private def blockerMasks : List ℕ := [
  273, 546, 1092, 137, 274, 548, 1096, 145, 290, 580, 1160,
  163, 326, 652, 1304, 561, 1122, 197, 394, 788, 1576, 1105,
  165, 330, 660, 1320, 593, 1186, 325, 650, 1300, 553, 1106,
  293, 586, 1172, 297, 594, 1188, 329, 658, 1316, 585, 1170]

set_option maxHeartbeats 1000000 in
private theorem interval_decode : c11Four = Mask.family 11 intervalMasks := by decide +kernel
set_option maxHeartbeats 1000000 in
private theorem blocker_decode :
    stepFourTriples ∪ c11Quadruples = Mask.family 11 blockerMasks := by decide +kernel

-- Splitting the 2048 masks into short intervals bounds the depth of kernel reduction.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem c11_blocks (j : Fin 32) :
    (List.range 64).all (fun i =>
      maskTransTest intervalMasks blockerMasks (64 * j.val + i) &&
      maskTransTest blockerMasks intervalMasks (64 * j.val + i)) = true := by
  fin_cases j <;> decide +kernel

private theorem c11_mask_check (b : ℕ) (hb : b < 2 ^ 11) :
    maskTransTest intervalMasks blockerMasks b = true ∧
    maskTransTest blockerMasks intervalMasks b = true := by
  have hj : b / 64 < 32 := by omega
  have h := List.all_eq_true.mp (c11_blocks ⟨b / 64, hj⟩) (b % 64)
    (List.mem_range.mpr (Nat.mod_lt b (by decide)))
  simpa [Nat.div_add_mod] using h

private theorem c11_dual :
    (∀ B, Trans c11Four B ↔ ∃ f ∈ stepFourTriples ∪ c11Quadruples, f ⊆ B) ∧
    (∀ B, Trans (stepFourTriples ∪ c11Quadruples) B ↔ ∃ e ∈ c11Four, e ⊆ B) := by
  rw [interval_decode, blocker_decode]
  have ha : ∀ a ∈ intervalMasks, a < 2 ^ 11 := by decide +kernel
  have hf : ∀ f ∈ blockerMasks, f < 2 ^ 11 := by decide +kernel
  exact ⟨trans_iff_of_maskTransTest ha hf (fun b hb => (c11_mask_check b hb).1),
    trans_iff_of_maskTransTest hf ha (fun b hb => (c11_mask_check b hb).2)⟩

set_option maxHeartbeats 1000000 in
theorem blocker_c11Four : blocker c11Four = stepFourTriples ∪ c11Quadruples := by
  apply blocker_eq_of_trans_iff _ c11_dual.1
  rw [blocker_decode]
  exact isClutter_of_mask_antichain (by decide +kernel) (by decide +kernel)

theorem trans_c11Four_iff (B : Finset (Fin 11)) :
    Trans c11Four B ↔ ∃ f ∈ stepFourTriples ∪ c11Quadruples, f ⊆ B :=
  c11_dual.1 B

theorem trans_blocker_c11Four_iff (B : Finset (Fin 11)) :
    Trans (blocker c11Four) B ↔ ∃ e ∈ c11Four, e ⊆ B := by
  rw [blocker_c11Four]
  exact c11_dual.2 B

theorem blocker_blocker_c11Four : blocker (blocker c11Four) = c11Four := by
  apply blocker_eq_of_trans_iff _ trans_blocker_c11Four_iff
  unfold IsClutter
  decide +kernel

theorem c11Four_card : c11Four.card = 11 := by decide +kernel

theorem c11Four_edge_card : ∀ e ∈ c11Four, e.card = 4 := by decide +kernel

theorem stepFourTriples_card : stepFourTriples.card = 11 := by decide +kernel

theorem stepFourTriples_edge_card : ∀ e ∈ stepFourTriples, e.card = 3 := by decide +kernel

theorem c11Quadruples_card : c11Quadruples.card = 33 := by decide +kernel

theorem c11Quadruples_edge_card : ∀ e ∈ c11Quadruples, e.card = 4 := by decide +kernel

/-- The size layers of the actual blocker recover the two specified families. -/
theorem blocker_c11Four_layers :
    (blocker c11Four).filter (fun e => e.card = 3) = stepFourTriples ∧
    (blocker c11Four).filter (fun e => e.card = 4) = c11Quadruples := by
  rw [blocker_c11Four]
  constructor <;> ext e <;> simp only [mem_filter, mem_union] <;>
    have ht := stepFourTriples_edge_card e <;>
    have hq := c11Quadruples_edge_card e <;> grind

theorem blocker_c11Four_card : (blocker c11Four).card = 44 := by
  rw [blocker_c11Four]
  decide +kernel

theorem blocker_c11Four_width : AtLeast (blocker c11Four) 3 := by
  rw [blocker_c11Four]
  intro e he
  rcases mem_union.mp he with h | h
  · exact (stepFourTriples_edge_card e h).ge
  · rw [c11Quadruples_edge_card e h]
    decide

theorem trans_blocker_c11Four_card_ge {B : Finset (Fin 11)}
    (hB : Trans (blocker c11Four) B) : 4 ≤ B.card := by
  obtain ⟨e, he, hsub⟩ := (trans_blocker_c11Four_iff B).1 hB
  exact (c11Four_edge_card e he) ▸ card_le_card hsub

theorem trans_blocker_c11Four_card_four_iff (B : Finset (Fin 11)) :
    Trans (blocker c11Four) B ∧ B.card = 4 ↔ B ∈ c11Four := by
  constructor
  · rintro ⟨hB, hcard⟩
    obtain ⟨e, he, hsub⟩ := (trans_blocker_c11Four_iff B).1 hB
    have heq : e = B := eq_of_subset_of_card_le hsub (by rw [hcard, c11Four_edge_card e he])
    exact heq ▸ he
  · intro he
    exact ⟨(trans_blocker_c11Four_iff B).2 ⟨B, he, Subset.rfl⟩, c11Four_edge_card B he⟩

theorem blocker_c11Four_not_rIdeal_three : ¬ RIdeal (blocker c11Four) 3 :=
  not_rIdeal_of_card_gap blocker_c11Four_width (fun _ => trans_blocker_c11Four_card_ge) (by decide)

/-- Multiplication by four gives the isomorphism from the consecutive cubic core. -/
theorem stepFourTriples_cyclic_relabel :
    Function.Bijective (fun i : Fin 11 => 4 * i) ∧
      (univ.image fun i : Fin 11 => ({i, i + 1, i + 2} : Finset (Fin 11))).image
        (fun e => e.image (fun i => 4 * i)) = stepFourTriples := by
  constructor
  · constructor
    · change ∀ ⦃i j : Fin 11⦄, 4 * i = 4 * j → i = j
      decide +kernel
    · change ∀ j : Fin 11, ∃ i, 4 * i = j
      decide +kernel
  · decide +kernel


end Ding
