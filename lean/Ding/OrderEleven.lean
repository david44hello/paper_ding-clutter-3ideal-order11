/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Ding.Colors
public import Ding.Traces
public import Ding.BlockerCertificate

@[expose] public section
namespace Ding
open Finset

variable {A E : Fam 11} {W C : Finset (Fin 11)}

/-- Each four-transversal of the core still hits the extension when all
extra edges meet every such transversal. -/
theorem four_transversal_extends
    (hextra : ∀ e ∈ E, e ∉ A → ∀ T, Trans A T → T.card = 4 → (e ∩ T).Nonempty)
    {T : Finset (Fin 11)} (ht : Trans A T) (hfour : T.card = 4) : Trans E T := by
  intro e he
  by_cases ha : e ∈ A
  · exact ht e ha
  · obtain ⟨v, hv⟩ := hextra e he ha T ht hfour
    exact ⟨v, (mem_inter.mp hv).1, (mem_inter.mp hv).2⟩

/-- Every named mate attains the transversal floor in the extension. -/
theorem LehmanMates11.extension_transversal {B : Finset (Fin 11) → Finset (Fin 11)}
    (hm : LehmanMates11 A B)
    (hextra : ∀ e ∈ E, e ∉ A → ∀ T, Trans A T → T.card = 4 → (e ∩ T).Nonempty)
    {a : Finset (Fin 11)} (ha : a ∈ A) : (B a).card = 4 ∧ Trans E (B a) := by
  refine ⟨hm.mate_size a ha, four_transversal_extends hextra ?_ (hm.mate_size a ha)⟩
  intro r hr
  have hits := hm.hits r hr a ha
  have hpos : 0 < (r ∩ B a).card := by rw [hits]; split <;> decide
  obtain ⟨v, hv⟩ := card_pos.mp hpos
  exact ⟨v, (mem_inter.mp hv).1, (mem_inter.mp hv).2⟩

/-- At width at least four every original triple meets the deletion set.
A triple surviving deletion can only get smaller under contraction. -/
theorem wide_trace_deleted_transversal (hA : CubicRows11 A)
    (hAE : A ⊆ E) (hwide : AtLeast (trace E W C) 4) : Trans A (W ∪ C)ᶜ := by
  intro r hr
  by_contra! hmiss
  have hs : r ⊆ W ∪ C := by
    intro v hv
    by_contra hn
    exact hmiss v hv (mem_compl.mpr hn)
  have hrow : r \ C ∈ trace E W C := mem_image_of_mem _ (mem_filter.mpr ⟨hAE hr, hs⟩)
  have hsmall := card_le_card (sdiff_subset (s := r) (t := C))
  have hsize := hA.row_size r hr
  have hlarge := hwide _ hrow
  omega

/-- Four deleted sites in the wide case meet every edge, so no row survives. -/
theorem wide_trace_eq_empty_of_four_deleted (hA : CubicRows11 A) (hAE : A ⊆ E)
    (hextra : ∀ e ∈ E, e ∉ A → ∀ T, Trans A T → T.card = 4 → (e ∩ T).Nonempty)
    (hwide : AtLeast (trace E W C) 4) (hfour : (W ∪ C)ᶜ.card = 4) :
    trace E W C = ∅ := by
  have htrans := four_transversal_extends hextra (wide_trace_deleted_transversal hA hAE hwide) hfour
  apply eq_empty_of_forall_notMem
  intro f hf
  obtain ⟨e, he, _⟩ := mem_image.mp hf
  obtain ⟨heE, hs⟩ := mem_filter.mp he
  obtain ⟨v, hve, hv⟩ := htrans e heE
  exact mem_compl.mp hv (hs hve)

/-- First order-eleven exclusion in Theorem 7.2(1). A nonempty wide trace
requires at least five deletions and has at most six remaining sites. -/
theorem wide_trace_card_bound (hA : CubicRows11 A) (hAE : A ⊆ E)
    (hextra : ∀ e ∈ E, e ∉ A → ∀ T, Trans A T → T.card = 4 → (e ∩ T).Nonempty)
    (hwide : AtLeast (trace E W C) 4) (hne : (trace E W C).Nonempty) :
    5 ≤ (W ∪ C)ᶜ.card ∧ W.card ≤ 6 := by
  have hmin := hA.transversal_floor _ (wide_trace_deleted_transversal hA hAE hwide)
  have hne4 : (W ∪ C)ᶜ.card ≠ 4 := fun h =>
    hne.ne_empty (wide_trace_eq_empty_of_four_deleted hA hAE hextra hwide h)
  have hsites := (W ∪ C).card_add_card_compl
  simp only [Fintype.card_fin] at hsites
  have hsub : W.card ≤ (W ∪ C).card := card_le_card subset_union_left
  omega

/-- The lower bound seven for the Lehman parameters at width at least four
contradicts the six-site bound on an actual nonempty trace. -/
theorem wide_trace_excludes_lehman_parameters (hA : CubicRows11 A) (hAE : A ⊆ E)
    (hextra : ∀ e ∈ E, e ∉ A → ∀ T, Trans A T → T.card = 4 → (e ∩ T).Nonempty)
    {q s d : ℕ} (hq : 4 ≤ q) (hs : 2 ≤ s) (hd : d ≤ s - 1)
    (hw : AtLeast (trace E W C) q) (hne : (trace E W C).Nonempty) :
    W.card ≠ q * s - d := by
  have hbound := (wide_trace_card_bound hA hAE hextra (fun e he => hq.trans (hw e he)) hne).2
  have hprod := Nat.mul_le_mul_right s hq
  omega

/-- On ten sites there is one omitted vertex. Deleting it removes precisely
its three incident triples. Contracting it projects one of them to a pair. -/
theorem ten_site_trace_cases (hA : CubicRows11 A)
    (htriples : A = E.filter (fun e => e.card = 3))
    (hW : W.card = 10) (hdis : Disjoint W C) :
    (C = ∅ ∧ ((trace E W C).filter (fun e => e.card = 3)).card = 8) ∨
    (C = Wᶜ ∧ ∃ p ∈ trace E W C, p.card = 2) := by
  have hc : Wᶜ.card = 1 := by simp [Finset.card_compl, hW]
  obtain ⟨v, hv⟩ := card_eq_one.mp hc
  have hvout : v ∉ W := mem_compl.mp (hv ▸ mem_singleton_self v)
  have hsub (e : Finset (Fin 11)) : e ⊆ W ↔ v ∉ e := by
    constructor
    · exact fun hs he => hvout (hs he)
    · intro h x hx
      by_contra hout
      have hxv : x ∈ Wᶜ := mem_compl.mpr hout
      rw [hv, mem_singleton] at hxv
      exact h (hxv ▸ hx)
  rcases C.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · left
    refine ⟨rfl, ?_⟩
    have hrows : (trace E W ∅).filter (fun e => e.card = 3) = A.filter (v ∉ ·) := by
      ext e
      simp [trace, htriples, hsub, and_left_comm, and_comm]
    rw [hrows]
    have htotal := card_filter_add_card_filter_not (s := A) (fun e => v ∈ e)
    rw [hA.degree v, hA.row_count] at htotal
    omega
  · right
    have hCW : C ⊆ Wᶜ := fun y hy => mem_compl.mpr (fun hyW => disjoint_left.mp hdis hyW hy)
    have heq : C = Wᶜ := by
      apply Subset.antisymm hCW
      have hxv : x = v := mem_singleton.mp (hv ▸ hCW hx)
      rw [hv, singleton_subset_iff]
      exact hxv ▸ hx
    refine ⟨heq, ?_⟩
    have hinc : 0 < (A.filter (v ∈ ·)).card := by rw [hA.degree]; decide
    obtain ⟨r, hr⟩ := card_pos.mp hinc
    obtain ⟨hrA, hvr⟩ := mem_filter.mp hr
    have hrE := (mem_filter.mp (htriples ▸ hrA)).1
    have hall : W ∪ C = univ := by rw [heq, union_compl]
    have hrow : r \ C ∈ trace E W C := mem_image_of_mem _ (mem_filter.mpr ⟨hrE, by simp [hall]⟩)
    refine ⟨r \ C, hrow, ?_⟩
    rw [heq, hv, sdiff_singleton_eq_erase, card_erase_of_mem hvr, hA.row_size r hrA]

/-- Second order-eleven exclusion. The width-three ten-site trace has
exactly eight triples, all inherited by deletion. -/
theorem ten_site_wide_trace_triples (hA : CubicRows11 A)
    (htriples : A = E.filter (fun e => e.card = 3)) (hW : W.card = 10)
    (hdis : Disjoint W C) (hw : AtLeast (trace E W C) 3) :
    C = ∅ ∧ ((trace E W C).filter (fun e => e.card = 3)).card = 8 := by
  rcases ten_site_trace_cases hA htriples hW hdis with h | ⟨_, p, hp, hpair⟩
  · exact h
  · have hlarge := hw p hp
    omega

/-- The full eleven-site extension has transversal number four and fails
weighted 3-idealness. The named mates give attained upper bounds. -/
theorem orderEleven_extension_obstruction {B : Finset (Fin 11) → Finset (Fin 11)}
    (hA : CubicRows11 A) (hm : LehmanMates11 A B)
    (htriples : A = E.filter (fun e => e.card = 3)) (hwidth : AtLeast E 3)
    (hextra : ∀ e ∈ E, e ∉ A → ∀ T, Trans A T → T.card = 4 → (e ∩ T).Nonempty) :
    (∃ T : Finset (Fin 11), T.card = 4 ∧ Trans E T) ∧ (∀ T, Trans E T → 4 ≤ T.card) ∧ ¬ RIdeal E 3 := by
  have hAE : A ⊆ E := htriples ▸ filter_subset _ _
  have hfloor (T) (hT : Trans E T) := hA.transversal_floor T (fun e he => hT e (hAE he))
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < A.card by rw [hA.row_count]; decide)
  exact ⟨⟨B a, hm.extension_transversal hextra ha⟩, hfloor,
    not_rIdeal_of_card_gap hwidth hfloor (by decide)⟩

/-- Arithmetic reduction for a proper trace possessing enough distinct
minimum rows for a square core and satisfying the Lehman parameter equation.
The possible widths are two, or three on five, seven or eight sites. -/
theorem orderEleven_trace_parameter_reduction (hA : CubicRows11 A)
    (htriples : A = E.filter (fun e => e.card = 3))
    (hextra : ∀ e ∈ E, e ∉ A → ∀ T, Trans A T → T.card = 4 → (e ∩ T).Nonempty)
    (hproper : W ≠ univ) (hdis : Disjoint W C) {q s d : ℕ}
    (hq : 2 ≤ q) (hs : 2 ≤ s) (hd : 1 ≤ d) (hdq : d ≤ q - 1) (hds : d ≤ s - 1)
    (hparam : W.card = q * s - d) (hwidth : AtLeast (trace E W C) q)
    (hrows : W.card ≤ ((trace E W C).filter (fun e => e.card = q)).card) :
    q = 2 ∨ (q = 3 ∧ W.card ∈ ({5, 7, 8} : Finset ℕ)) := by
  have hAE : A ⊆ E := htriples ▸ filter_subset _ _
  have hprod := Nat.mul_le_mul_right s hq
  have hpos : 0 < ((trace E W C).filter (fun e => e.card = q)).card := by omega
  obtain ⟨r, hr⟩ := card_pos.mp hpos
  have hne : (trace E W C).Nonempty := ⟨r, (mem_filter.mp hr).1⟩
  have hsmall : ¬ 4 ≤ q := fun h =>
    wide_trace_excludes_lehman_parameters hA hAE hextra h hs hds hwidth hne hparam
  by_cases htwo : q = 2
  · exact Or.inl htwo
  · have hthree : q = 3 := by omega
    subst q
    refine Or.inr ⟨rfl, ?_⟩
    have hlt : W.card < 11 := by
      simpa using card_lt_card (ssubset_of_subset_of_ne (subset_univ W) hproper)
    have hten : W.card ≠ 10 := by
      intro h
      have height := (ten_site_wide_trace_triples hA htriples h hdis hwidth).2
      omega
    simp only [mem_insert, mem_singleton]
    omega

end Ding
