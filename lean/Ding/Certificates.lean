/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Ding.Definitions
public import Mathlib.Data.Fintype.Fin
@[expose] public section

namespace Ding.Mask
open Finset

/-- Decode the low n bits, with bit zero at the first vertex. -/
def decode (n m : ℕ) : Finset (Fin n) := univ.filter (fun v => m.testBit v.val)

@[simp] theorem mem_decode {n m : ℕ} (v : Fin n) :
    v ∈ decode n m ↔ m.testBit v.val = true := by simp [decode]

@[simp] theorem decode_zero (n : ℕ) : decode n 0 = ∅ := by ext; simp

theorem exists_decode {n : ℕ} (s : Finset (Fin n)) :
    ∃ m < 2^n, decode n m = s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Nat.two_pow_pos _, decode_zero _⟩
  | insert v s _ ih =>
    obtain ⟨m, hm, rfl⟩ := ih
    refine ⟨2^v.val ||| m, Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) v.isLt) hm, ?_⟩
    ext w
    simp only [mem_decode, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, Finset.mem_insert, Fin.ext_iff]
    rw [eq_comm (a := v.val)]

theorem decode_inj {n a b : ℕ} (ha : a < 2^n) (hb : b < 2^n) :
    decode n a = decode n b ↔ a = b := by
  refine ⟨fun h => Nat.eq_of_testBit_eq fun i => ?_, congrArg _⟩
  by_cases hi : i < n
  · have he := Finset.ext_iff.mp h ⟨i, hi⟩
    simpa using he
  · have hn : 2^n ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hn), Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hn)]

theorem decode_and (n a b : ℕ) : decode n (a &&& b) = decode n a ∩ decode n b := by
  ext; simp [Nat.testBit_and]

theorem hits_iff {n a b : ℕ} (ha : a < 2^n) :
    (a &&& b) ≠ 0 ↔ (decode n a ∩ decode n b).Nonempty := by
  rw [← decode_and, Finset.nonempty_iff_ne_empty, ← decode_zero n]
  exact (not_congr (decode_inj (lt_of_le_of_lt Nat.and_le_left ha) (Nat.two_pow_pos n))).symm

theorem subset_iff {n a b : ℕ} (ha : a < 2^n) :
    decode n a ⊆ decode n b ↔ a &&& b = a := by
  rw [← Finset.inter_eq_left, ← decode_and, decode_inj (lt_of_le_of_lt Nat.and_le_left ha) ha]

/-- Count set bits in the low n places by structural recursion on the width. -/
def weight : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, m => (if m.testBit 0 then 1 else 0) + weight n (m >>> 1)

theorem card_decode (n m : ℕ) : (decode n m).card = weight n m := by
  induction n generalizing m with
  | zero => simp [decode, weight]
  | succ n ih =>
    simp only [decode, Fin.card_filter_univ_succ', Fin.val_zero, Fin.val_succ, weight]
    rw [← ih]; simp [decode, Nat.testBit_shiftRight, Nat.add_comm]

def family (n : ℕ) (l : List ℕ) : Fam n := l.toFinset.image (decode n)

theorem mem_family {n : ℕ} {l : List ℕ} {s : Finset (Fin n)} :
    s ∈ family n l ↔ ∃ m ∈ l, decode n m = s := by simp [family]

theorem card_family {n : ℕ} {l : List ℕ} (hb : ∀ m ∈ l, m < 2^n) (hd : l.Nodup) :
    (family n l).card = l.length := by
  unfold family
  rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup hd]
  intro a ha b hb' he
  exact (decode_inj (hb a (by simpa using ha)) (hb b (by simpa using hb'))).mp he

theorem trans_iff {n b : ℕ} {l : List ℕ} (hb : ∀ a ∈ l, a < 2^n) :
    Trans (family n l) (decode n b) ↔ ∀ a ∈ l, a &&& b ≠ 0 := by
  constructor
  · intro h a ha
    obtain ⟨v, he, hv⟩ := h _ (mem_family.mpr ⟨_, ha, rfl⟩)
    exact (hits_iff (hb a ha)).mpr ⟨v, Finset.mem_inter.mpr ⟨he, hv⟩⟩
  · intro h _ he
    obtain ⟨a, ha, rfl⟩ := mem_family.mp he
    obtain ⟨v, hv⟩ := (hits_iff (hb a ha)).mp (h a ha)
    exact ⟨v, Finset.mem_inter.mp hv⟩

end Ding.Mask
