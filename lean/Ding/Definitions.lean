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
def minimize {n : ℕ} (E : Fam n) : Fam n := E.filter (fun e => ∀ f ∈ E, ¬f ⊂ e)
def MinorMinimal {n : ℕ} (E : Fam n) (r : ℕ) : Prop :=
  ¬RIdeal E r ∧ ∀ v, RIdeal (deletion E v) r ∧ RIdeal (contraction E v) r
def AtLeast {n : ℕ} (E : Fam n) (k : ℕ) : Prop := ∀ e ∈ E, k ≤ e.card
def blocker {n : ℕ} (E : Fam n) : Fam n :=
  minimize (univ.powerset.filter (fun B => ∀ e ∈ E, (e ∩ B).Nonempty))

/-- Upward membership, retaining the distinction between a set and a minimal edge. -/
def ContainsEdge {n : ℕ} (E : Fam n) (S : Finset (Fin n)) := ∃ e ∈ E, e ⊆ S


/-- The k successor vertices opposite the center 0. -/
def JLeaves (k : ℕ) : Finset (Fin (k+1)) := univ.map (Fin.succEmb k)

def JSpoke {k : ℕ} (v : Fin (k+1)) : Finset (Fin (k+1)) := {0, v}

/-- The degenerate projective plane, with one leaf edge and k spokes. -/
def Jk (k : ℕ) : Fam (k+1) := insert (JLeaves k) ((JLeaves k).image JSpoke)


/-- Row and column sums of the square cubic incidence matrix on eleven sites. -/
structure CubicRows11 (A : Fam 11) : Prop where
  row_count : A.card = 11
  row_size : ∀ r ∈ A, r.card = 3
  degree : ∀ v : Fin 11, (A.filter (v ∈ ·)).card = 3

/-- A mate indexed by each row. The intersection cardinalities are the entries of
the matrix product with the transposed mate matrix. Values off the row family are unused. -/
structure LehmanMates11 (A : Fam 11) (B : Finset (Fin 11) → Finset (Fin 11)) : Prop where
  mate_size : ∀ a ∈ A, (B a).card = 4
  hits : ∀ r ∈ A, ∀ a ∈ A, (r ∩ B a).card = if r = a then 2 else 1

structure CubicLehman11 (A : Fam 11) (B : Finset (Fin 11) → Finset (Fin 11)) : Prop
    extends CubicRows11 A, LehmanMates11 A B


/-- A colored edge consists of a color and an unordered set of ordinary endpoints.
Distinct colors may use the same pair. A given color and pair occur at most once. -/
structure FourColorGraph11 where
  colors : Finset (Fin 11)
  special : Fin 11
  distinguished : Finset (Fin 11)
  edges : Finset (Fin 11 × Finset (Fin 11))

namespace FourColorGraph11
variable (G : FourColorGraph11)

def specialRow := insert G.special G.distinguished
def edgeRow (p : Fin 11 × Finset (Fin 11)) := insert p.1 p.2
def rows : Fam 11 := insert G.specialRow (G.edges.image edgeRow)
def multiplicity (v : Fin 11) := (G.edges.filter (fun p => p.1 = v)).card
def degree (v : Fin 11) := (G.edges.filter (fun p => v ∈ p.2)).card

structure Shape : Prop where
  colors_card : G.colors.card = 4
  special_out : G.special ∉ G.colors
  distinguished_sub : G.distinguished ⊆ G.colors
  distinguished_card : G.distinguished.card = 2
  edge_shape : ∀ p ∈ G.edges, p.1 ∈ G.colors ∧ p.2 ⊆ G.colorsᶜ ∧ p.2.card = 2

structure Valid : Prop extends G.Shape where
  edge_count : G.edges.card = 10
  color_count : ∀ v ∈ G.colors, G.multiplicity v = if v ∈ G.distinguished then 2 else 3
  ordinary_degree : ∀ v ∉ G.colors, G.degree v = if v = G.special then 2 else 3

end FourColorGraph11

/-- The four consecutive vertices starting at each residue modulo eleven. -/
def c11Four : Fam 11 :=
  univ.image fun i : Fin 11 => {i, i + 1, i + 2, i + 3}

def stepFourTriples : Fam 11 :=
  univ.image fun i : Fin 11 => {i, i + 4, i + 8}

/-- The three translation orbits of minimal four-point transversals. -/
def c11Quadruples : Fam 11 :=
  (univ.image fun i : Fin 11 => {i, i + 1, i + 5, i + 7}) ∪
  (univ.image fun i : Fin 11 => {i, i + 2, i + 5, i + 7}) ∪
  (univ.image fun i : Fin 11 => {i, i + 2, i + 5, i + 8})


namespace Table2
/-- The four entries in Table 2, in printed order. -/
inductive Kind where
  | circulant | modified1 | modified2 | modified3
  deriving DecidableEq, Repr

/-- Convert the paper's labels 1 through 11 to vertices 0 through 10. -/
def paperVertex (v : ℕ) : Fin 11 := ⟨(v - 1) % 11, Nat.mod_lt _ (by decide)⟩

def paperTriple (a b c : ℕ) : Finset (Fin 11) :=
  {paperVertex a, paperVertex b, paperVertex c}

/-- The printed row with one-based start i+1 is centered at the next site. -/
def row (k : Kind) (i : Fin 11) : Finset (Fin 11) :=
  match k, i.val + 1 with
  | .modified1, 1 => paperTriple 1 3 5
  | .modified1, 4 => paperTriple 2 4 6
  | .modified2, 1 => paperTriple 1 2 9
  | .modified2, 4 => paperTriple 5 6 9
  | .modified2, 7 => paperTriple 3 7 8
  | .modified2, 9 => paperTriple 4 10 11
  | .modified3, 1 => paperTriple 1 2 9
  | .modified3, 6 => paperTriple 3 7 8
  | .modified3, 9 => paperTriple 6 10 11
  | _, _ => {i, i+1, i+2}

def core (k : Kind) : Fam 11 := univ.image (row k)

def expectedCount : Kind → ℕ
  | .circulant => 132
  | .modified1 => 102
  | .modified2 => 74
  | .modified3 => 87

def AdmissibleExtra (k : Kind) (e : Finset (Fin 11)) : Prop :=
  4 ≤ e.card ∧ e.card ≤ 6 ∧
  (∀ a ∈ core k, ¬ a ⊆ e) ∧
  ∀ B, Trans (core k) B → B.card = 4 → (B ∩ e).Nonempty

end Table2
end Ding
