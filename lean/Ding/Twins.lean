/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Ding.Threshold
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section
namespace Ding
open Finset

variable {n : ℕ} {E : Fam n}

/-- Lemma 2.4(1), vertex coverage by minimum edges. -/
theorem minorMinimal3_vertex_in_triple (hm : MinorMinimal E 3)
    (hw : AtLeast E 3) (v : Fin n) : ∃ e ∈ E, e.card = 3 ∧ v ∈ e := by
  by_contra! hmiss
  obtain ⟨w, hbad⟩ := unit_cost_obstruction hm.1 (fun x => (hm.2 x).2)
  have hones : Cover (contraction E v) 3 (fun _ => 1) := by
    intro f hf
    obtain ⟨e, he, rfl⟩ := mem_image.mp hf
    have hwidth := hw e he
    by_cases hv : v ∈ e
    · have hlarge : e.card ≠ 3 := fun h => hmiss e he h hv
      have hcard := card_erase_add_one hv
      simpa using (show 3 ≤ (e.erase v).card by omega)
    · simpa [erase_eq_of_notMem hv] using hwidth
  obtain ⟨B, hB, hcost⟩ := (hm.2 v).2 w _ hones
  exact (hbad B (trans_con_imp hB)).not_ge (by simpa using hcost)

/-- Contracting a vertex and doubling a mate on all its triples transfers
one unit of cost. Any obstructing weight must strictly increase along this
transfer. -/
private theorem weight_lt_of_triple_imp (hm : MinorMinimal E 3) (hw : AtLeast E 3)
    {u v : Fin n} (huv : u ≠ v)
    (himp : ∀ e ∈ E, e.card = 3 → u ∈ e → v ∈ e)
    {w : Fin n → ℕ} (hbad : ∀ B, Trans E B → (∑ x, w x) < 3 * ∑ x ∈ B, w x) :
    w u < w v := by
  let z (x : Fin n) : ℕ := (if x = u then 0 else 1) + (if x = v then 1 else 0)
  have hz : Cover (contraction E u) 3 z := by
    intro f hf
    obtain ⟨e, he, rfl⟩ := mem_image.mp hf
    have hsum : (∑ x ∈ e.erase u, z x) =
        (e.erase u).card + (if v ∈ e.erase u then 1 else 0) := by
      unfold z
      rw [sum_add_distrib]
      congr 1
      · calc
          _ = ∑ _x ∈ e.erase u, 1 := sum_congr rfl fun x hx => by simp [(mem_erase.mp hx).1]
          _ = _ := by simp
      · simp
    rw [hsum]
    have hwidth := hw e he
    by_cases hu : u ∈ e
    · have hcard := card_erase_add_one hu
      by_cases ht : e.card = 3
      · have hv := mem_erase.mpr ⟨Ne.symm huv, himp e he ht hu⟩
        rw [ite_eq_left hv]
        omega
      · omega
    · rw [erase_eq_of_notMem hu]
      omega
  have hbase : (∑ x, w x * (if x = u then 0 else 1)) + w u = ∑ x, w x := by
    calc
      _ = (∑ x, w x * (if x = u then 0 else 1)) + (∑ x, if x = u then w x else 0) := by simp
      _ = ∑ x, (w x * (if x = u then 0 else 1) + (if x = u then w x else 0)) :=
        sum_add_distrib.symm
      _ = _ := sum_congr rfl fun x _ => by by_cases h : x = u <;> simp [h]
  have hshift : (∑ x, w x * (if x = v then 1 else 0)) = w v := by simp [mul_ite]
  have htotal : (∑ x, w x * z x) + w u = (∑ x, w x) + w v := by
    simp only [z, Nat.mul_add, sum_add_distrib, hshift]
    omega
  obtain ⟨B, hB, hcost⟩ := (hm.2 u).2 w z hz
  have hstrict := hbad B (trans_con_imp hB)
  omega

/-- Lemma 2.4(1), distinct vertices have distinct triple incidence columns. -/
theorem minorMinimal3_no_twins (hm : MinorMinimal E 3)
    (hw : AtLeast E 3) {u v : Fin n} (huv : u ≠ v) :
    ∃ e ∈ E, e.card = 3 ∧ ¬ (u ∈ e ↔ v ∈ e) := by
  by_contra! hall
  obtain ⟨w, hbad⟩ := unit_cost_obstruction hm.1 (fun x => (hm.2 x).2)
  have hlt := weight_lt_of_triple_imp hm hw huv (fun e he ht => (hall e he ht).mp) hbad
  have hgt := weight_lt_of_triple_imp hm hw huv.symm (fun e he ht => (hall e he ht).mpr) hbad
  exact (Nat.lt_asymm hlt hgt)

/-- The strict integer cost obstruction gives a real fractional blocker
cover of total weight below three. The bound holds on all transversals. -/
theorem minorMinimal3_fractional_obstruction (hm : MinorMinimal E 3) :
    ∃ z : Fin n → ℝ, (∀ x, 0 ≤ z x) ∧ (∑ x, z x) < 3 ∧
      ∀ B, Trans E B → 1 ≤ ∑ x ∈ B, z x := by
  obtain ⟨w, hbad⟩ := unit_cost_obstruction hm.1 (fun v => (hm.2 v).2)
  let s : ℝ := ∑ x, (w x : ℝ)
  have hs : 0 ≤ s := sum_nonneg fun x _ => Nat.cast_nonneg _
  have hd : 0 < s + 1 := add_pos_of_nonneg_of_pos hs zero_lt_one
  have hthree : (0 : ℝ) < 3 := by exact_mod_cast (by decide : (0 : ℕ) < 3)
  let z (x : Fin n) : ℝ := 3 * (w x : ℝ) / (s + 1)
  have hsum (B : Finset (Fin n)) :
      (∑ x ∈ B, z x) = 3 * (∑ x ∈ B, (w x : ℝ)) / (s + 1) := by
    simp only [z, mul_sum, sum_div]
  refine ⟨z, fun x => div_nonneg (mul_nonneg hthree.le (Nat.cast_nonneg _)) hd.le, ?_, ?_⟩
  · rw [hsum, div_lt_iff₀ hd]
    change 3 * s < 3 * (s + 1)
    exact mul_lt_mul_of_pos_left (lt_add_one _) hthree
  · intro B hB
    rw [hsum, le_div_iff₀ hd, one_mul]
    have h := Nat.succ_le_of_lt (hbad B hB)
    dsimp [s]
    exact_mod_cast h

/-- The ones vector has no fractional three-packing. Mass is scaled by
three, so the vertex capacities are one. -/
theorem minorMinimal3_no_unit_packing (hm : MinorMinimal E 3)
    (S : Fam n) (m : Finset (Fin n) → ℝ)
    (htrans : ∀ B ∈ S, Trans E B) (hmass : ∀ B ∈ S, 0 ≤ m B)
    (htotal : (∑ B ∈ S, m B) = 3) :
    ¬ (∀ v : Fin n, (∑ B ∈ S, if v ∈ B then m B else 0) ≤ 1) := by
  intro hcap
  obtain ⟨z, hz, hsmall, hhit⟩ := minorMinimal3_fractional_obstruction hm
  have hrow (B : Finset (Fin n)) :
      m B * (∑ v ∈ B, z v) = ∑ v, (if v ∈ B then m B else 0) * z v := by
    simp [mul_sum, ite_mul]
  have hle : (3 : ℝ) ≤ ∑ v, z v := calc
    3 = ∑ B ∈ S, m B := htotal.symm
    _ ≤ ∑ B ∈ S, m B * (∑ v ∈ B, z v) := sum_le_sum fun B hB => by
      simpa using mul_le_mul_of_nonneg_left (hhit B (htrans B hB)) (hmass B hB)
    _ = ∑ v, (∑ B ∈ S, if v ∈ B then m B else 0) * z v := by
      simp_rw [hrow, sum_mul]
      rw [sum_comm]
    _ ≤ ∑ v, z v := sum_le_sum fun v _ => by
      simpa using mul_le_mul_of_nonneg_right (hcap v) (hz v)
  exact hsmall.not_ge hle

/-- Width classification together with the two minimum-triple incidence
properties at every order. -/
theorem minorMinimal3_width_and_triples (hE : IsClutter E) (hm : MinorMinimal E 3) :
    AtLeast E 2 ∧ (∃ e ∈ E, e.card ≤ 3) ∧ (AtLeast E 3 →
      RIdeal E 2 ∧ (∀ v : Fin n, ∃ e ∈ E, e.card = 3 ∧ v ∈ e) ∧
      ∀ u v : Fin n, u ≠ v → ∃ e ∈ E, e.card = 3 ∧ ¬ (u ∈ e ↔ v ∈ e)) := by
  obtain ⟨hmin, hmax, htwo⟩ := minorMinimal3_width_classification hE hm
  exact ⟨hmin, hmax, fun hw => ⟨htwo hw, minorMinimal3_vertex_in_triple hm hw,
    fun _ _ huv => minorMinimal3_no_twins hm hw huv⟩⟩

end Ding
