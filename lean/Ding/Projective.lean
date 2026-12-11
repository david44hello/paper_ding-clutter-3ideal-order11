/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Ding.Definitions
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace Ding
open Finset

private theorem leaf_iff {k : ℕ} {v : Fin (k+1)} : v ∈ JLeaves k ↔ v ≠ 0 := by
  refine Fin.cases ?_ (fun i => ?_) v
  · simp [JLeaves, Fin.succEmb]
  · simp [JLeaves, Fin.succEmb]

private theorem leaves_card (k : ℕ) : (JLeaves k).card = k := by simp [JLeaves]

private theorem edges_iff {k : ℕ} {e : Finset (Fin (k+1))} :
    e ∈ Jk k ↔ e = JLeaves k ∨ ∃ v ∈ JLeaves k, JSpoke v = e := by simp [Jk]

private theorem leaves_edge (k : ℕ) : JLeaves k ∈ Jk k := edges_iff.mpr (Or.inl rfl)

private theorem spoke_edge {k : ℕ} {v : Fin (k+1)} (hv : v ∈ JLeaves k) :
    JSpoke v ∈ Jk k := edges_iff.mpr (Or.inr ⟨v, hv, rfl⟩)

private theorem spoke_sum {k : ℕ} {v : Fin (k+1)} (hv : v ∈ JLeaves k)
    (f : Fin (k+1) → ℕ) : ∑ u ∈ JSpoke v, f u = f 0 + f v := by
  simp [JSpoke, Ne.symm (leaf_iff.mp hv)]

private theorem total_sum {k : ℕ} (f : Fin (k+1) → ℕ) :
    ∑ u, f u = f 0 + ∑ u ∈ JLeaves k, f u := by
  have hall : (univ : Finset (Fin (k+1))) = insert 0 (JLeaves k) := by
    ext x
    simp [leaf_iff, Classical.em]
  rw [hall, sum_insert (by simp [leaf_iff])]

theorem Jk_isClutter {k : ℕ} (hk : 2 ≤ k) : IsClutter (Jk k) := by
  intro a ha b hb hab
  rcases edges_iff.mp ha with rfl | ⟨u, hu, rfl⟩ <;>
    rcases edges_iff.mp hb with rfl | ⟨v, hv, rfl⟩
  · rfl
  · have hs : JLeaves k ⊆ {v} := by
      intro x hx
      simpa [JSpoke, leaf_iff.mp hx] using hab hx
    have := card_le_card hs
    simp [leaves_card] at this
    omega
  · exact False.elim ((leaf_iff.mp (hab (by simp [JSpoke] : (0 : Fin (k+1)) ∈ JSpoke u))) rfl)
  · have heq : u = v := by
      simpa [JSpoke, leaf_iff.mp hu] using hab (by simp [JSpoke] : u ∈ JSpoke u)
    rw [heq]

private theorem spoke_trans {k : ℕ} {p : Fin (k+1)} (hp : p ∈ JLeaves k) :
    Trans (Jk k) (JSpoke p) := by
  intro e he
  rcases edges_iff.mp he with rfl | ⟨u, hu, rfl⟩
  · exact ⟨p, hp, by simp [JSpoke]⟩
  · exact ⟨0, by simp [JSpoke], by simp [JSpoke]⟩

private theorem leaves_or_spoke {k : ℕ} {B : Finset (Fin (k+1))} (hB : Trans (Jk k) B) :
    JLeaves k ⊆ B ∨ ∃ p ∈ JLeaves k, JSpoke p ⊆ B := by
  by_cases h : 0 ∈ B
  · obtain ⟨p, hp, hpB⟩ := hB _ (leaves_edge k)
    exact Or.inr ⟨p, hp, insert_subset h (singleton_subset_iff.mpr hpB)⟩
  · left
    intro p hp
    obtain ⟨q, hq, hqB⟩ := hB _ (spoke_edge hp)
    rcases (by simpa [JSpoke] using hq : q = 0 ∨ q = p) with rfl | rfl
    · contradiction
    · exact hqB

/-- The integral obstruction from Theorem 2.2(1). The center costs k-1
and each leaf costs one. Boost the all-ones cover on a single spoke. -/
theorem Jk_not_tIdeal {k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t) : ¬ RIdeal (Jk k) t := by
  let p : Fin (k+1) := (⟨0, by omega⟩ : Fin k).succ
  have hp : p ∈ JLeaves k := leaf_iff.mpr (Fin.succ_ne_zero _)
  let w : Fin (k+1) → ℕ := fun u => if u = 0 then k-1 else 1
  let y : Fin (k+1) → ℕ := fun u => if u = 0 ∨ u = p then t-1 else 1
  have hwL (u) (hu : u ∈ JLeaves k) : w u = 1 := by simp [w, leaf_iff.mp hu]
  have hLy : ∑ u ∈ JLeaves k, y u = (t-1) + (k-1) := by
    rw [← insert_erase hp, sum_insert (notMem_erase _ _)]
    have hrest : ∑ u ∈ (JLeaves k).erase p, y u = ∑ _u ∈ (JLeaves k).erase p, 1 := by
      apply sum_congr rfl
      intro u hu
      simp [y, leaf_iff.mp (mem_of_mem_erase hu), ne_of_mem_erase hu]
    rw [hrest]
    simp [y, card_erase_of_mem hp, leaves_card]
  have hy : Cover (Jk k) t y := by
    intro e he
    rcases edges_iff.mp he with rfl | ⟨u, hu, rfl⟩
    · rw [hLy]
      omega
    · rw [spoke_sum hu]
      have : 1 ≤ y u := by dsimp [y]; split <;> omega
      simp only [y, true_or, ite_true, eq_self] at *
      omega
  intro h
  obtain ⟨B, hB, hcost⟩ := h w y hy
  have hfloor : k ≤ ∑ u ∈ B, w u := by
    rcases leaves_or_spoke hB with hL | ⟨q, hq, hs⟩
    · have hsum : ∑ u ∈ JLeaves k, w u = k := by
        calc
          _ = ∑ _u ∈ JLeaves k, 1 := sum_congr rfl hwL
          _ = _ := by simp [leaves_card]
      exact hsum.ge.trans (sum_le_sum_of_subset (f := w) hL)
    · have hsum := sum_le_sum_of_subset (f := w) hs
      rw [spoke_sum hq, hwL q hq] at hsum
      have hw0 : w 0 = k-1 := by simp [w]
      rw [hw0] at hsum
      omega
  have htotal : ∑ u, w u * y u = (k-1)*(t-1) + ((t-1)+(k-1)) := by
    rw [total_sum]
    have hL : ∑ u ∈ JLeaves k, w u * y u = ∑ u ∈ JLeaves k, y u := by
      exact sum_congr rfl fun u hu => by rw [hwL u hu, one_mul]
    rw [hL, hLy]
    simp [w, y]
  rw [htotal] at hcost
  have hle := (Nat.mul_le_mul_left t hfloor).trans hcost
  have hk' : k = (k-1)+1 := by omega
  have ht' : t = (t-1)+1 := by omega
  have hid : t*k = ((t-1)+1)*((k-1)+1) := congrArg₂ Nat.mul ht' hk'
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at hid
  rw [Nat.mul_comm (t-1) (k-1)] at hid
  omega

/-- Rounding a single edge chooses a least-weight vertex in it. -/
private theorem choose_in_edge {n t : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty)
    (w y : Fin n → ℕ) (hy : t ≤ ∑ u ∈ S, y u) :
    ∃ p ∈ S, t * w p ≤ ∑ u ∈ S, w u * y u := by
  obtain ⟨p, hp, hmin⟩ := S.exists_min_image w hS
  refine ⟨p, hp, ?_⟩
  calc
    t * w p ≤ (∑ u ∈ S, y u) * w p := Nat.mul_le_mul_right _ hy
    _ = ∑ u ∈ S, w p * y u := by rw [Nat.mul_comm, mul_sum]
    _ ≤ _ := sum_le_sum fun u hu => Nat.mul_le_mul_right _ (hmin u hu)

private theorem delete_center_ideal {k : ℕ} (hk : 2 ≤ k) (t : ℕ) :
    RIdeal (deletion (Jk k) 0) t := by
  intro w y hy
  have hL : JLeaves k ∈ deletion (Jk k) 0 := mem_filter.mpr ⟨leaves_edge k, by simp [leaf_iff]⟩
  have hne : (JLeaves k).Nonempty := card_pos.mp (by rw [leaves_card]; omega)
  obtain ⟨p, hp, hcost⟩ := choose_in_edge _ hne w y (hy _ hL)
  refine ⟨{p}, ?_, ?_⟩
  · intro e he
    obtain ⟨he', hn⟩ := mem_filter.mp he
    rcases edges_iff.mp he' with rfl | ⟨u, hu, rfl⟩
    · exact ⟨p, hp, mem_singleton_self _⟩
    · exact False.elim (hn (by simp [JSpoke]))
  · rw [sum_singleton, total_sum (fun u => w u * y u)]
    omega

private theorem contract_center_ideal {k : ℕ} (hk : 2 ≤ k) (t : ℕ) :
    RIdeal (contraction (Jk k) 0) t := by
  intro w y hy
  have hne : (JLeaves k).Nonempty := card_pos.mp (by rw [leaves_card]; omega)
  have hleaf (u) (hu : u ∈ JLeaves k) : t ≤ y u := by
    have h := hy _ (mem_image_of_mem (fun e => e.erase 0) (spoke_edge hu))
    simpa [JSpoke, leaf_iff.mp hu, Ne.symm (leaf_iff.mp hu)] using h
  refine ⟨JLeaves k, ?_, ?_⟩
  · intro e he
    obtain ⟨e', he', rfl⟩ := mem_image.mp he
    rcases edges_iff.mp he' with rfl | ⟨u, hu, rfl⟩
    · obtain ⟨u, hu⟩ := hne
      exact ⟨u, mem_erase.mpr ⟨leaf_iff.mp hu, hu⟩, hu⟩
    · exact ⟨u, mem_erase.mpr ⟨leaf_iff.mp hu, by simp [JSpoke]⟩, hu⟩
  · rw [total_sum (fun u => w u * y u)]
    apply le_trans _ (Nat.le_add_left _ _)
    rw [mul_sum]
    exact sum_le_sum fun u hu => (Nat.mul_comm t (w u)).le.trans (Nat.mul_le_mul_left _ (hleaf u hu))

/-- After deleting a leaf, exactly the spokes to the remaining leaves survive.
The cheaper of the center and all remaining leaves rounds every cover. -/
private theorem delete_leaf_ideal {k : ℕ} {v : Fin (k+1)} (hv : v ∈ JLeaves k) (t : ℕ) :
    RIdeal (deletion (Jk k) v) t := by
  let S := (JLeaves k).erase v
  have hedge {e} : e ∈ deletion (Jk k) v ↔ ∃ u ∈ S, JSpoke u = e := by
    constructor
    · intro he
      obtain ⟨he', hn⟩ := mem_filter.mp he
      rcases edges_iff.mp he' with rfl | ⟨u, hu, rfl⟩
      · exact False.elim (hn hv)
      · exact ⟨u, mem_erase.mpr ⟨fun h => hn (by simp [JSpoke, h]), hu⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact mem_filter.mpr ⟨spoke_edge (mem_of_mem_erase hu), by
        simp [JSpoke, leaf_iff.mp hv, Ne.symm (ne_of_mem_erase hu)]⟩
  intro w y hy
  let a := min t (y 0)
  let d := t - a
  let m := min (w 0) (∑ u ∈ S, w u)
  have had : a + d = t := by dsimp [a,d]; omega
  have hd (u) (hu : u ∈ S) : d ≤ y u := by
    have h := hy _ (hedge.mpr ⟨u, hu, rfl⟩)
    rw [spoke_sum (mem_of_mem_erase hu)] at h
    dsimp [d,a]
    omega
  have hcenter : a*m ≤ w 0 * y 0 := by
    rw [Nat.mul_comm a]
    exact Nat.mul_le_mul (min_le_left ..) (min_le_right ..)
  have hrest : d*m ≤ ∑ u ∈ JLeaves k, w u * y u := by
    calc
      d*m ≤ (∑ u ∈ S, w u)*d := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (min_le_right ..)
      _ = ∑ u ∈ S, w u * d := sum_mul ..
      _ ≤ ∑ u ∈ S, w u * y u := sum_le_sum fun u hu => Nat.mul_le_mul_left _ (hd u hu)
      _ ≤ _ := sum_le_sum_of_subset (erase_subset ..)
  have hcost : t*m ≤ ∑ u, w u * y u := by
    rw [total_sum (fun u => w u * y u), ← had, Nat.add_mul]
    exact Nat.add_le_add hcenter hrest
  by_cases h : w 0 ≤ ∑ u ∈ S, w u
  · refine ⟨{0}, ?_, by simpa [m, min_eq_left h] using hcost⟩
    intro e he
    obtain ⟨u, hu, rfl⟩ := hedge.mp he
    exact ⟨0, by simp [JSpoke], mem_singleton_self _⟩
  · refine ⟨S, ?_, by simpa [m, min_eq_right (le_of_not_ge h)] using hcost⟩
    intro e he
    obtain ⟨u, hu, rfl⟩ := hedge.mp he
    exact ⟨u, by simp [JSpoke], hu⟩

private theorem erased_edge {k : ℕ} (v : Fin (k+1)) {e : Finset (Fin (k+1))}
    (he : e ∈ Jk k) : e.erase v ∈ contraction (Jk k) v :=
  mem_image_of_mem (fun a => a.erase v) he

private theorem erased_spoke_trans {k : ℕ} {p v : Fin (k+1)} (hv : v ∈ JLeaves k)
    (hp : p ∈ (JLeaves k).erase v) : Trans (contraction (Jk k) v) (JSpoke p) := by
  intro e he
  obtain ⟨e', he', rfl⟩ := mem_image.mp he
  rcases edges_iff.mp he' with rfl | ⟨u, hu, rfl⟩
  · exact ⟨p, hp, by simp [JSpoke]⟩
  · exact ⟨0, mem_erase.mpr ⟨Ne.symm (leaf_iff.mp hv), by simp [JSpoke]⟩, by simp [JSpoke]⟩

/-- Contracting a leaf forces the center and one remaining leaf.
The center also meets every remaining raw spoke. -/
private theorem contract_leaf_ideal {k : ℕ} (hk : 2 ≤ k) {v : Fin (k+1)}
    (hv : v ∈ JLeaves k) (t : ℕ) : RIdeal (contraction (Jk k) v) t := by
  intro w y hy
  have hne : ((JLeaves k).erase v).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem hv, leaves_card]
    omega
  obtain ⟨p, hp, hcost⟩ := choose_in_edge _ hne w y (hy _ (erased_edge v (leaves_edge k)))
  have hsingle : (JSpoke v).erase v = {0} := by
    ext x
    simp only [mem_erase, JSpoke, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hn, hx | hx⟩
      · exact hx
      · exact (hn hx).elim
    · rintro rfl
      exact ⟨Ne.symm (leaf_iff.mp hv), Or.inl rfl⟩
  have hcenter := hy _ (erased_edge v (spoke_edge hv))
  rw [hsingle, sum_singleton] at hcenter
  refine ⟨JSpoke p, erased_spoke_trans hv hp, ?_⟩
  rw [spoke_sum (mem_of_mem_erase hp), total_sum (fun u => w u * y u), Nat.mul_add]
  apply Nat.add_le_add
  · rw [Nat.mul_comm t]
    exact Nat.mul_le_mul_left (w 0) hcenter
  · exact hcost.trans (sum_le_sum_of_subset (f := fun u => w u * y u) (erase_subset v (JLeaves k)))

theorem Jk_firstMinors_ideal {k : ℕ} (hk : 2 ≤ k) (t : ℕ) (v : Fin (k+1)) :
    RIdeal (deletion (Jk k) v) t ∧ RIdeal (contraction (Jk k) v) t := by
  by_cases h : v = 0
  · subst v
    exact ⟨delete_center_ideal hk t, contract_center_ideal hk t⟩
  · exact ⟨delete_leaf_ideal (leaf_iff.mpr h) t, contract_leaf_ideal hk (leaf_iff.mpr h) t⟩

theorem Jk_minorMinimal {k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t) :
    MinorMinimal (Jk k) t :=
  ⟨Jk_not_tIdeal hk ht, Jk_firstMinors_ideal hk t⟩

/-- Under unit weights the ordinary transversal number equals two. -/
theorem Jk_unit_tau {k : ℕ} (hk : 2 ≤ k) :
    IsLeast {c : ℕ | ∃ B, Trans (Jk k) B ∧ B.card = c} 2 := by
  let p : Fin (k+1) := (⟨0, by omega⟩ : Fin k).succ
  have hp : p ∈ JLeaves k := leaf_iff.mpr (Fin.succ_ne_zero _)
  constructor
  · exact ⟨JSpoke p, spoke_trans hp, by simp [JSpoke, Ne.symm (leaf_iff.mp hp)]⟩
  · rintro c ⟨B, hB, rfl⟩
    rcases leaves_or_spoke hB with hL | ⟨q, hq, hs⟩
    · exact hk.trans (by simpa [leaves_card] using card_le_card hL)
    · simpa [JSpoke, Ne.symm (leaf_iff.mp hq)] using card_le_card hs

/-- The unit-weight three-cover number equals six for at least four leaves,
even though these clutters fail weighted three-idealness. -/
theorem Jk_unit_tau3 {k : ℕ} (hk : 4 ≤ k) :
    IsLeast {c : ℕ | ∃ y, Cover (Jk k) 3 y ∧ (∑ u, y u) = c} 6 := by
  let p : Fin (k+1) := (⟨0, by omega⟩ : Fin k).succ
  have hp : p ∈ JLeaves k := leaf_iff.mpr (Fin.succ_ne_zero _)
  constructor
  · let y : Fin (k+1) → ℕ := fun u => if u ∈ JSpoke p then 3 else 0
    refine ⟨y, ?_, ?_⟩
    · intro e he
      obtain ⟨u, hu, hup⟩ := spoke_trans hp e he
      have hyu : y u = 3 := by simp [y, hup]
      exact hyu.ge.trans (single_le_sum (f := y) (fun _ _ => Nat.zero_le _) hu)
    · dsimp [y]
      rw [sum_ite_mem_eq (JSpoke p) (fun _ => 3), spoke_sum hp]
  · rintro c ⟨y, hy, rfl⟩
    rw [total_sum]
    have hL := hy _ (leaves_edge k)
    by_cases h : 3 ≤ y 0
    · omega
    · have hu (u) (hu : u ∈ JLeaves k) : 3 - y 0 ≤ y u := by
        have hsp := hy _ (spoke_edge hu)
        rw [spoke_sum hu] at hsp
        omega
      have hsum := sum_le_sum hu
      simp only [sum_const, leaves_card, Nat.nsmul_eq_mul] at hsum
      have hfour := Nat.mul_le_mul_right (3-y 0) hk
      omega


end Ding
