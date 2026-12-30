/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Ding.Minors
public import Ding.Traces
import Mathlib.Tactic
@[expose] public section
namespace Ding
open Finset
variable {n r : ℕ}

private def delSet (E : Fam n) (D : Finset (Fin n)) : Fam n :=
  E.filter (fun e => Disjoint D e)
private def conSet (E : Fam n) (C : Finset (Fin n)) : Fam n := E.image (fun e => e \ C)

private theorem delSet_insert (E : Fam n) (D : Finset (Fin n)) (v : Fin n) :
    delSet E (insert v D) = delSet (deletion E v) D := by
  ext e
  simp [delSet,deletion,disjoint_insert_left,and_assoc]

private theorem conSet_insert (E : Fam n) (C : Finset (Fin n)) (v : Fin n) :
    conSet E (insert v C) = conSet (contraction E v) C := by
  unfold conSet contraction
  rw [image_image]
  congr 1
  funext e
  ext x
  simp [and_assoc,and_left_comm]

private theorem ideal_delSet (E : Fam n) (h : RIdeal E r) (D : Finset (Fin n)) :
    RIdeal (delSet E D) r := by
  induction D using Finset.induction_on generalizing E with
  | empty => simpa [delSet] using h
  | insert v D _ ih => rw [delSet_insert]; exact ih _ (deletion_rIdeal h v)

private theorem ideal_conSet (E : Fam n) (h : RIdeal E r) (C : Finset (Fin n)) (hr : 0 < r) :
    RIdeal (conSet E C) r := by
  induction C using Finset.induction_on generalizing E with
  | empty => simpa [conSet] using h
  | insert v C _ ih => rw [conSet_insert]; exact ih _ (contraction_rIdeal h hr v)

theorem trace_ideal_of_minimal {E : Fam n} (hm : MinorMinimal E r) (hr : 0 < r)
    (W C : Finset (Fin n)) (hW : W ≠ univ) (_hc : Disjoint W C) : RIdeal (trace E W C) r := by
  let D := (W ∪ C)ᶜ
  have ed : delSet E D = E.filter (fun e => e ⊆ W ∪ C) := by
    ext e
    simp only [delSet,mem_filter]
    apply and_congr_right; intro _
    rw [Finset.disjoint_left]; simp only [D,mem_compl]
    constructor
    · intro h v hv; by_contra hn; exact h hn hv
    · intro h v hv he; exact hv (h he)
  change RIdeal (conSet (E.filter (fun e => e ⊆ W ∪ C)) C) r
  rw [← ed]
  rcases D.eq_empty_or_nonempty with empty | ⟨v,hv⟩
  · rw [empty]; simp [delSet]
    obtain ⟨v,hv⟩ : C.Nonempty := by
      by_contra! hn
      have hw : W = univ := by simpa [D,hn] using empty
      exact hW hw
    rw [← insert_erase hv,conSet_insert]
    exact ideal_conSet _ (hm.2 v).2 _ hr
  · have hadd : insert v (D.erase v) = D := insert_erase hv
    rw [← hadd,delSet_insert]
    exact ideal_conSet _ (ideal_delSet _ (hm.2 v).1 _) _ hr

/-- The proper trace tests of Theorem 7.2(1), in a form valid on arbitrary
ground sets. Smaller row-degree bounds and other nondivisible orders work too. -/
theorem proper_trace_rules {n : ℕ} (E : Fam n) (hm : MinorMinimal E 3)
    (W C : Finset (Fin n)) (proper : W ≠ univ) (hc : Disjoint W C) :
    (∀ (d : ℕ) (H : Fam n), 1 ≤ d → d ≤ 3 → ¬d ∣ W.card →
      H.card = W.card → (∀ h ∈ H, h ⊆ W) →
      (∀ v ∈ W, (H.filter fun e => v ∈ e).card ≤ d) →
      (∀ h ∈ H, ContainsEdge E (C ∪ h)) →
      ∃ S ⊆ W, S.card < d ∧ ContainsEdge E (C ∪ S)) ∧
    (∀ o ∈ W, let L := W.erase o
      2 ≤ L.card → ContainsEdge E (C ∪ L) →
      (∀ v ∈ L, ContainsEdge E (C ∪ {o,v})) →
      ContainsEdge E (C ∪ {o}) ∨ ∃ v ∈ L, ContainsEdge E (C ∪ L.erase v)) := by
  have hi := trace_ideal_of_minimal hm (by decide) W C proper hc
  constructor
  · intro d H hd hd3 hnd hrows hsup hdeg hedge
    obtain ⟨e,he,hs⟩ := regular_trace_obstruction (trace E W C) H W d
      (rIdeal_mono hi hd hd3) (fun _ => trace_supported) hsup hrows hdeg hnd
      (fun h hh => (trace_upward E W C h (hsup h hh)).mpr (hedge h hh))
    have hsub := trace_supported he
    exact ⟨e,hsub,hs,(trace_upward E W C e hsub).mp ⟨e,he,Subset.rfl⟩⟩
  · intro o ho L hk hl hs
    have hL : L ⊆ W := erase_subset _ _
    have hpair (v : Fin n) (hv : v ∈ L) : ({o,v} : Finset (Fin n)) ⊆ W :=
      Finset.insert_subset_iff.mpr ⟨ho, singleton_subset_iff.mpr (hL hv)⟩
    obtain h | ⟨v,hv,h⟩ := spoke_trace_obstruction (trace E W C) W o ho
      (rIdeal_mono hi (by decide) (by decide)) (fun _ => trace_supported) hk
      ((trace_upward E W C L hL).mpr hl)
      (fun v hv => (trace_upward E W C _ (hpair v hv)).mpr (hs v hv))
    · exact Or.inl ((trace_upward E W C _ (singleton_subset_iff.mpr ho)).mp h)
    · exact Or.inr ⟨v,hv,(trace_upward E W C _ ((erase_subset _ _).trans hL)).mp h⟩

/-- Choosing exactly d−1 sites recovers the singleton and pair conclusions
in the two uniform trace rules as printed. -/
theorem regular_trace_exact_size {E : Fam n} (hm : MinorMinimal E 3)
    (W C : Finset (Fin n)) (proper : W ≠ univ) (hc : Disjoint W C)
    (d : ℕ) (H : Fam n) (hd : 1 ≤ d) (hd3 : d ≤ 3)
    (hdiv : ¬d ∣ W.card) (hsz : d-1 ≤ W.card) (hrows : H.card = W.card)
    (hs : ∀ h ∈ H, h ⊆ W) (hg : ∀ v ∈ W, (H.filter fun e => v ∈ e).card ≤ d)
    (hh : ∀ h ∈ H, ContainsEdge E (C ∪ h)) :
    ∃ S ⊆ W, S.card = d-1 ∧ ContainsEdge E (C ∪ S) := by
  obtain ⟨S,hSW,hlen,e,he,hsub⟩ := (proper_trace_rules E hm W C proper hc).1 d H
    hd hd3 hdiv hrows hs hg hh
  obtain ⟨T,hST,hTW,hcard⟩ := exists_subsuperset_card_eq hSW (by omega : S.card ≤ d-1) hsz
  exact ⟨T,hTW,hcard,e,he,hsub.trans (union_subset_union_right hST)⟩
end Ding
