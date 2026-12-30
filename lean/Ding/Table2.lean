/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Ding.TableChecks
public import Mathlib.Data.Matrix.Mul
@[expose] public section

namespace Ding.Table2
open Finset

private theorem block_exists {m : ℕ} (hm : m < 2^11) : ∃ j : Fin 32, m ∈ interval j := by
  refine ⟨⟨m / 64, by omega⟩, ?_⟩
  simp only [interval, List.mem_range'_1]
  omega

private theorem hitsAll_iff (k : Kind) (m : ℕ) :
    hitsAll (rowMasks k) m = true ↔ Trans (core k) (Mask.decode 11 m) := by
  rw [core_eq_family, Mask.trans_iff (rowMasks_lt k)]
  simp [hitsAll]

/-- Every transversal of size at most four appears in the indexed mate list. -/
theorem small_trans_mem (k : Kind) {B : Finset (Fin 11)} (h : Trans (core k) B)
    (hc : B.card ≤ 4) : B ∈ mates k := by
  obtain ⟨m, hm, rfl⟩ := Mask.exists_decode B
  obtain ⟨j, hj⟩ := block_exists hm
  have hcheck := List.all_eq_true.mp (blocks_correct k j).1 m hj
  rw [Mask.card_decode] at hc
  have ht := (hitsAll_iff k m).mpr h
  have hmem : m ∈ mateMasks k := by
    simpa [ht, Nat.not_lt.mpr hc] using hcheck
  exact (mates_eq_family k) ▸ (Mask.mem_family.mpr ⟨m, hmem, rfl⟩)

theorem mate_trans (k : Kind) (j : Fin 11) : Trans (core k) (mate k j) := by
  intro e he
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  have hpos : 0 < ((row k i) ∩ (mate k j)).card := by rw [incidence]; omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  exact ⟨v, Finset.mem_inter.mp hv⟩

theorem mem_mates_iff (k : Kind) (B : Finset (Fin 11)) :
    B ∈ mates k ↔ Trans (core k) B ∧ B.card = 4 := by
  constructor
  · intro h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact ⟨mate_trans k i, mate_card k i⟩
  · exact fun ⟨h, hc⟩ => small_trans_mem k h hc.le

theorem trans_card_ge (k : Kind) {B : Finset (Fin 11)} (h : Trans (core k) B) :
    4 ≤ B.card := by
  by_contra! hc
  have he := ((mem_mates_iff k B).mp (small_trans_mem k h hc.le)).2
  omega

theorem transversal_number_four (k : Kind) :
    (∃ B, Trans (core k) B ∧ B.card = 4) ∧
    ∀ B, Trans (core k) B → 4 ≤ B.card :=
  ⟨⟨mate k 0, mate_trans k 0, mate_card k 0⟩, fun _ => trans_card_ge k⟩

/-- The semantic family of size-four transversals, defined independently of the masks. -/
def fourTransversals (E : Fam 11) : Fam 11 :=
  (univ.powersetCard 4).filter (fun B => ∀ e ∈ E, ∃ v ∈ e, v ∈ B)

theorem fourTransversals_eq (k : Kind) : fourTransversals (core k) = mates k := by
  ext B
  simp [fourTransversals, mem_mates_iff, Trans, and_comm]

theorem fourTransversals_card (k : Kind) : (fourTransversals (core k)).card = 11 := by
  rw [fourTransversals_eq, mates_card]

/-- The incidence matrix of an indexed row family. -/
def incidenceMatrix (f : Fin 11 → Finset (Fin 11)) : Matrix (Fin 11) (Fin 11) ℕ :=
  Matrix.of (fun i v => if v ∈ f i then 1 else 0)

/-- The mate row with index j has its unique double hit at core row j. -/
theorem matrix_identity (k : Kind) :
    incidenceMatrix (row k) * (incidenceMatrix (mate k)).transpose =
      Matrix.of (fun _ _ => 1) + 1 := by
  ext i j
  rw [Matrix.mul_apply]
  calc
    _ = ∑ v : Fin 11, (if v ∈ row k i ∩ mate k j then (1 : ℕ) else 0) := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases hr : v ∈ row k i <;> by_cases hm : v ∈ mate k j <;>
        simp [incidenceMatrix, Matrix.transpose_apply, hr, hm]
    _ = ((row k i) ∩ (mate k j)).card :=
      (Finset.card_eq_sum_ite (Finset.subset_univ _)).symm
    _ = _ := by simpa [Matrix.add_apply, Matrix.one_apply] using incidence k i j

theorem unique_doubled_mate (k : Kind) (i : Fin 11) :
    ∃! B, Trans (core k) B ∧ B.card = 4 ∧ ((row k i) ∩ B).card = 2 := by
  refine ⟨mate k i, ⟨mate_trans k i, mate_card k i, by simp [incidence]⟩, ?_⟩
  rintro B ⟨ht, hc, hd⟩
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (small_trans_mem k ht hc.le)
  rw [incidence] at hd
  by_cases hij : i = j
  · rw [hij]
  · simp [hij] at hd

theorem edge_card (k : Kind) {e : Finset (Fin 11)} (he : e ∈ core k) : e.card = 3 := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  exact row_card k i

theorem isClutter (k : Kind) : IsClutter (core k) := by
  intro a ha b hb hab
  exact Finset.eq_of_subset_of_card_le hab (by rw [edge_card k ha, edge_card k hb])

theorem unit_obstruction (k : Kind) :
    Cover (core k) 3 (fun _ => 1) ∧
    ∀ B, Trans (core k) B → (∑ _v : Fin 11, (1 : ℕ) * 1) < 3 * ∑ _v ∈ B, (1 : ℕ) := by
  constructor
  · intro e he
    simpa using (edge_card k he).ge
  · intro B ht
    have h := trans_card_ge k ht
    simp
    omega

theorem not_threeIdeal (k : Kind) : ¬ RIdeal (core k) 3 := by
  intro h
  obtain ⟨B, ht, hw⟩ := h (fun _ => 1) (fun _ => 1) (unit_obstruction k).1
  exact (Nat.not_le_of_lt ((unit_obstruction k).2 B ht)) hw

private theorem extraTest_iff (k : Kind) (m : ℕ) :
    extraTest k m = true ↔ AdmissibleExtra k (Mask.decode 11 m) := by
  have hrow : (∀ a ∈ rowMasks k, a &&& m ≠ a) ↔
      ∀ a ∈ core k, ¬ a ⊆ Mask.decode 11 m := by
    rw [core_eq_family]
    constructor
    · intro h _ ha
      obtain ⟨a, hmask, rfl⟩ := Mask.mem_family.mp ha
      exact fun hs => h a hmask ((Mask.subset_iff (rowMasks_lt k a hmask)).mp hs)
    · intro h a ha he
      exact h _ (Mask.mem_family.mpr ⟨_, ha, rfl⟩) ((Mask.subset_iff (rowMasks_lt k a ha)).mpr he)
  have hmate : (∀ a ∈ mateMasks k, a &&& m ≠ 0) ↔
      ∀ B, Trans (core k) B → B.card = 4 → (B ∩ Mask.decode 11 m).Nonempty := by
    constructor
    · intro h B ht hc
      have hb := (mem_mates_iff k B).mpr ⟨ht, hc⟩
      rw [mates_eq_family] at hb
      obtain ⟨a, ha, rfl⟩ := Mask.mem_family.mp hb
      exact (Mask.hits_iff (mateMasks_lt k a ha)).mp (h a ha)
    · intro h a ha
      have hb : Mask.decode 11 a ∈ mates k := by
        rw [mates_eq_family]
        exact Mask.mem_family.mpr ⟨_, ha, rfl⟩
      obtain ⟨ht, hc⟩ := (mem_mates_iff k _).mp hb
      exact (Mask.hits_iff (mateMasks_lt k a ha)).mpr (h _ ht hc)
  simp [extraTest, hitsAll, AdmissibleExtra, Mask.card_decode, hrow, hmate, and_assoc, and_comm]

private theorem mem_extraMasks (k : Kind) (m : ℕ) (hm : m < 2^11) :
    m ∈ extraMasks k ↔ extraTest k m = true := by
  simp only [extraMasks, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨j, hj⟩
    rw [← (blocks_correct k j).2] at hj
    exact (List.mem_filter.mp hj).2
  · intro h
    obtain ⟨j, hj⟩ := block_exists hm
    exact ⟨j, (blocks_correct k j).2 ▸ List.mem_filter.mpr ⟨hj, h⟩⟩

private theorem extraMasks_lt (k : Kind) : ∀ m ∈ extraMasks k, m < 2^11 := by
  intro m hm
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hm
  rw [← (blocks_correct k j).2] at hj
  have hb := List.mem_range'_1.mp (List.mem_filter.mp hj).1
  have := j.isLt
  omega

theorem mem_extraEdges_iff (k : Kind) (e : Finset (Fin 11)) :
    e ∈ extraEdges k ↔ AdmissibleExtra k e := by
  obtain ⟨m, hm, rfl⟩ := Mask.exists_decode e
  rw [← extraTest_iff, ← mem_extraMasks k m hm]
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := Mask.mem_family.mp h
    exact (Mask.decode_inj (extraMasks_lt k a ha) hm).mp he ▸ ha
  · exact fun h => Mask.mem_family.mpr ⟨_, h, rfl⟩

theorem extraEdges_card (k : Kind) : (extraEdges k).card = expectedCount k := by
  have hd : (extraMasks k).Nodup := by cases k <;> decide +kernel
  rw [extraEdges, Mask.card_family (extraMasks_lt k) hd]
  cases k <;> decide +kernel

/-- Finite-set conclusions for any named row of the four-entry catalogue. -/
structure CoreCertificate (k : Kind) : Prop where
  clutter : IsClutter (core k)
  eleven : (core k).card = 11
  triples : ∀ e ∈ core k, e.card = 3
  degree : ∀ v : Fin 11, ((core k).filter (v ∈ ·)).card = 3
  minimum : (∃ B, Trans (core k) B ∧ B.card = 4) ∧ ∀ B, Trans (core k) B → 4 ≤ B.card
  all_mates : fourTransversals (core k) = mates k
  eleven_mates : (fourTransversals (core k)).card = 11
  dot_product : ∀ i j, ((row k i) ∩ (mate k j)).card = 1 + (if i = j then 1 else 0)
  matrix_product : incidenceMatrix (row k) * (incidenceMatrix (mate k)).transpose =
    Matrix.of (fun _ _ => 1) + 1
  doubled : ∀ i, ∃! B, Trans (core k) B ∧ B.card = 4 ∧ ((row k i) ∩ B).card = 2
  ones : Cover (core k) 3 (fun _ => 1) ∧ ∀ B, Trans (core k) B →
    (∑ _v : Fin 11, (1 : ℕ) * 1) < 3 * ∑ _v ∈ B, (1 : ℕ)
  obstruction : ¬ RIdeal (core k) 3
  extra_exact : ∀ e, e ∈ extraEdges k ↔ AdmissibleExtra k e
  extra_count : (extraEdges k).card = expectedCount k

theorem certified (k : Kind) : CoreCertificate k :=
  ⟨isClutter k, core_card k, fun _ => edge_card k, cubic k, transversal_number_four k,
   fourTransversals_eq k, fourTransversals_card k, incidence k, matrix_identity k, unique_doubled_mate k,
   unit_obstruction k, not_threeIdeal k, mem_extraEdges_iff k, extraEdges_card k⟩

end Ding.Table2
