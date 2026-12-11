/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Finset.Fin

/-!
# Minimum edges of minor-minimal failures of weighted 3-ideality

The sole comparison is the structural result at every finite order in
Theorem 1.1(1), with the triple-incidence conclusions of Lemma 2.4(1).
It does not establish the classification through eleven vertices.
-/

@[expose] public section
namespace Ding
open Finset
abbrev Fam (n : ℕ) := Finset (Finset (Fin n))
def IsClutter {n : ℕ} (E : Fam n) : Prop := ∀ a ∈ E, ∀ b ∈ E, a ⊆ b → a = b
def Cover {n : ℕ} (E : Fam n) (r : ℕ) (y : Fin n → ℕ) : Prop :=
  ∀ e ∈ E, r ≤ ∑ v ∈ e, y v
def Trans {n : ℕ} (E : Fam n) (B : Finset (Fin n)) : Prop :=
  ∀ e ∈ E, ∃ v ∈ e, v ∈ B
def RIdeal {n : ℕ} (E : Fam n) (r : ℕ) : Prop :=
  ∀ (w y : Fin n → ℕ), Cover E r y → ∃ B, Trans E B ∧ r * (∑ v ∈ B, w v) ≤ ∑ v, w v * y v
def deletion {n : ℕ} (E : Fam n) (v : Fin n) : Fam n := E.filter (fun e => v ∉ e)
def contraction {n : ℕ} (E : Fam n) (v : Fin n) : Fam n := E.image (fun e => e.erase v)
def MinorMinimal {n : ℕ} (E : Fam n) (r : ℕ) : Prop :=
  ¬RIdeal E r ∧ ∀ v, RIdeal (deletion E v) r ∧ RIdeal (contraction E v) r
def AtLeast {n : ℕ} (E : Fam n) (k : ℕ) : Prop := ∀ e ∈ E, k ≤ e.card

/-- Suppose a finite clutter fails weighted 3-ideality and every single
deletion and contraction satisfies it. Its minimum edge size is two or three.
In the latter case it is weighted 2-ideal, every vertex belongs to a triple,
and for each pair of distinct vertices a triple contains exactly one of them. -/
theorem minimum_edge_structure {n : ℕ} (E : Fam n) (hc : IsClutter E) (hm : MinorMinimal E 3) :
    AtLeast E 2 ∧ (∃ e ∈ E, e.card ≤ 3) ∧
      (AtLeast E 3 → RIdeal E 2 ∧ (∀ v, ∃ e ∈ E, e.card = 3 ∧ v ∈ e) ∧
        ∀ u v : Fin n, u ≠ v → ∃ e ∈ E, e.card = 3 ∧ ¬(u ∈ e ↔ v ∈ e)) := by
  sorry
end Ding
