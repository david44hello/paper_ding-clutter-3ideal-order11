/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Ding.Definitions
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.ByContra

/-! The triple shadow of a width-at-least-three family and the deletion count
of Lemma 2.6. The clique bound uses integer weights on triple incidences. -/

@[expose] public section
namespace Ding
open Finset
variable {n : ℕ} {E : Fam n}

/-- Triples containing the specified set of sites. -/
def shadowTriples (E : Fam n) (p : Finset (Fin n)) : Fam n :=
  E.filter (fun e => e.card = 3 ∧ p ⊆ e)

/-- Every unordered pair of distinct sites in `S` is witnessed by a triple. -/
def ShadowClique (E : Fam n) (S : Finset (Fin n)) : Prop :=
  ∀ p ∈ S.powersetCard 2, (shadowTriples E p).Nonempty

private theorem four_sites_impossible (hi : RIdeal E 3) (hw : AtLeast E 3)
    {S : Finset (Fin n)} (hs : S.card = 4) (hc : ShadowClique E S) : False := by
  classical
  let H := E.filter (fun e => e.card = 3)
  let deg (u : Fin n) := (H.filter (fun e => u ∈ e)).card
  let w (u : Fin n) := 4 * deg u - (if u ∈ S then 1 else 0)
  have hdeg (u) (hu : u ∈ S) : 0 < deg u := by
    obtain ⟨v, hv, hne⟩ := S.exists_mem_ne (by omega) u
    have hp : {u,v} ∈ S.powersetCard 2 := mem_powersetCard.mpr
      ⟨Finset.insert_subset hu (singleton_subset_iff.mpr hv), by simp [hne.symm]⟩
    obtain ⟨e, he⟩ := hc _ hp
    obtain ⟨heE, he3, hpe⟩ := mem_filter.mp he
    exact card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨heE,he3⟩, hpe (by simp)⟩⟩
  have incidence (A : Finset (Fin n)) :
      (∑ u ∈ A, deg u) = ∑ e ∈ H, (A ∩ e).card := by
    simp_rw [deg, card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    rw [← filter_mem_eq_inter, sum_filter]
  have weight_sum (A : Finset (Fin n)) :
      (∑ u ∈ A, w u) + (A ∩ S).card = 4 * ∑ e ∈ H, (A ∩ e).card := by
    rw [← incidence, mul_sum, ← filter_mem_eq_inter, card_eq_sum_ones, sum_filter,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    by_cases hu : u ∈ S
    · have := hdeg u hu
      simp [w,hu]; omega
    · simp [w,hu]
  have htotal := weight_sum univ
  have htrips : (∑ e ∈ H, e.card) = 3 * H.card := by
    rw [sum_congr rfl (g := fun _ => 3) (fun e he => (mem_filter.mp he).2)]
    simp [H,Nat.mul_comm]
  simp only [univ_inter, htrips, hs] at htotal
  have hcov : Cover E 3 (fun _ => 1) := fun e he => by simpa using hw e he
  obtain ⟨B,hB,hle⟩ := hi w _ hcov
  simp only [mul_one] at hle
  have hcost := weight_sum B
  have hcap : (B ∩ S).card ≤ 4 := hs ▸ (card_le_card inter_subset_right : (B ∩ S).card ≤ S.card)
  have hhit (e) (he : e ∈ H) : 1 ≤ (B ∩ e).card := by
    obtain ⟨u,hu,huB⟩ := hB e (mem_filter.mp he).1
    exact card_pos.mpr ⟨u,mem_inter.mpr ⟨huB,hu⟩⟩
  have hsum : H.card ≤ ∑ e ∈ H, (B ∩ e).card := by
    simpa using sum_le_sum hhit
  have heq : (∑ e ∈ H, (B ∩ e).card) = H.card := by omega
  have hone (e) (he : e ∈ H) : (B ∩ e).card ≤ 1 := by
    have hrest := sum_le_sum (s := H.erase e)
      (fun f hf => hhit f (mem_of_mem_erase hf))
    have hadd := H.sum_erase_add (fun f => (B ∩ f).card) he
    simp only [sum_const, Nat.nsmul_eq_mul, mul_one, card_erase_of_mem he] at hrest
    omega
  have hsmall : (B ∩ S).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    by_contra hne
    have hp : {u,v} ∈ S.powersetCard 2 := mem_powersetCard.mpr
      ⟨Finset.insert_subset (mem_inter.mp hu).2 (singleton_subset_iff.mpr (mem_inter.mp hv).2), by simp [hne]⟩
    obtain ⟨e, he⟩ := hc _ hp
    obtain ⟨heE, he3, hpe⟩ := mem_filter.mp he
    apply hne
    exact card_le_one.mp (hone e (mem_filter.mpr ⟨heE,he3⟩)) u
      (mem_inter.mpr ⟨(mem_inter.mp hu).1,hpe (by simp)⟩) v
      (mem_inter.mpr ⟨(mem_inter.mp hv).1,hpe (by simp)⟩)
  omega

/-- Every clique in the triple shadow of a 3-ideal family of width at least three
has at most three sites. -/
theorem ideal_shadow_clique_card_le_three (hi : RIdeal E 3) (hw : AtLeast E 3)
    {S : Finset (Fin n)} (hc : ShadowClique E S) : S.card ≤ 3 := by
  by_contra! h
  obtain ⟨T, hTS, h4⟩ := exists_subset_card_eq (show 4 ≤ S.card by omega)
  exact four_sites_impossible hi hw h4 (fun p hp => hc p (powersetCard_mono hTS hp))


/-- Lemma 2.6(2), the four-site exclusion at order eleven and above. -/
theorem minorMinimal_shadow_K4_free (hm : MinorMinimal E 3) (hw : AtLeast E 3)
    (hn : 11 ≤ n) {S : Finset (Fin n)} (hs : S.card = 4) : ¬ ShadowClique E S := by
  classical
  intro hc
  let P := S.powersetCard 2
  let row (p : Finset (Fin n)) := if hp : p ∈ P then (hc p hp).choose else ∅
  have hrow (p) (hp : p ∈ P) : row p ∈ shadowTriples E p := by
    simpa [row,hp] using (hc p hp).choose_spec
  let W := S ∪ P.biUnion (fun p => row p \ p)
  have hbudget : W.card ≤ 10 := calc
    W.card ≤ S.card + (P.biUnion (fun p => row p \ p)).card := card_union_le _ _
    _ ≤ S.card + ∑ p ∈ P, (row p \ p).card := Nat.add_le_add_left card_biUnion_le _
    _ = S.card + ∑ _p ∈ P, 1 := by
      congr 1
      apply sum_congr rfl
      intro p hp
      obtain ⟨_, h3, hsub⟩ := mem_filter.mp (hrow p hp)
      rw [card_sdiff_of_subset hsub, h3, (mem_powersetCard.mp hp).2]
    _ = 10 := by simp [P,card_powersetCard,hs]; decide
  obtain ⟨x, hx, hxW⟩ := exists_mem_notMem_of_card_lt_card
    (show W.card < (univ : Finset (Fin n)).card by simpa using (show W.card < n by omega))
  have hsurvive : ShadowClique (deletion E x) S := by
    intro p hp
    obtain ⟨he,h3,hsub⟩ := mem_filter.mp (hrow p hp)
    refine ⟨row p, mem_filter.mpr ⟨mem_filter.mpr ⟨he,?_⟩,h3,hsub⟩⟩
    intro hxrow
    apply hxW
    by_cases hxp : x ∈ p
    · exact mem_union_left _ ((mem_powersetCard.mp hp).1 hxp)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_sdiff.mpr ⟨hxrow,hxp⟩⟩)
  have bound := ideal_shadow_clique_card_le_three (hm.2 x).1
    (fun e he => hw e (mem_filter.mp he).1) hsurvive
  omega


/-- Unordered pairs in `S` contained in exactly `k` triples. The paper's
`d(S)` and `p(S)` use `k = 0` and `k = 1`, respectively. -/
def pairsOfTripleDegree (E : Fam n) (S : Finset (Fin n)) (k : ℕ) : Fam n :=
  (S.powersetCard 2).filter (fun p => (shadowTriples E p).card = k)

private theorem sites_le_three_add_missing (hi : RIdeal E 3) (hw : AtLeast E 3)
    (S : Finset (Fin n)) : S.card ≤ 3 + (pairsOfTripleDegree E S 0).card := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hc : ShadowClique E S
    · exact (ideal_shadow_clique_card_le_three hi hw hc).trans (Nat.le_add_right ..)
    unfold ShadowClique at hc
    push Not at hc
    obtain ⟨p,hp,hno⟩ := hc
    have hp2 := (mem_powersetCard.mp hp).2
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < p.card by omega)
    have huS := (mem_powersetCard.mp hp).1 hu
    have hsmall := ih (S.erase u) (erase_ssubset huS)
    have hp0 : p ∈ pairsOfTripleDegree E S 0 := mem_filter.mpr
      ⟨hp, by simpa using hno⟩
    have hstrict : pairsOfTripleDegree E (S.erase u) 0 ⊂ pairsOfTripleDegree E S 0 := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
      · intro q hq
        obtain ⟨hq,h0⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨powersetCard_mono (erase_subset _ _) hq,h0⟩
      · intro h
        have hmem := (mem_powersetCard.mp (mem_filter.mp (h.symm ▸ hp0)).1).1 hu
        exact (notMem_erase _ _) hmem
    have := card_lt_card hstrict
    rw [card_erase_of_mem huS] at hsmall
    omega

/-- Deletions outside a pair which leave it in no surviving triple. -/
private def missingAfterDeletion (E : Fam n) (p : Finset (Fin n)) : Finset (Fin n) :=
  (univ \ p).filter (fun x => (shadowTriples (deletion E x) p).card = 0)

private theorem missingAfterDeletion_bound (p : Finset (Fin n)) (hp : p.card = 2) :
    (missingAfterDeletion E p).card ≤
      (if (shadowTriples E p).card = 0 then n - 2 else 0) +
      (if (shadowTriples E p).card = 1 then 1 else 0) := by
  classical
  let T := shadowTriples E p
  let D := missingAfterDeletion E p
  change D.card ≤ (if T.card = 0 then n - 2 else 0) + (if T.card = 1 then 1 else 0)
  have houtside {x} (hx : x ∈ D) : x ∉ p := (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hmeet {x e} (hx : x ∈ D) (he : e ∈ T) : x ∈ e := by
    by_contra hxe
    obtain ⟨heE,h3,hpe⟩ := mem_filter.mp he
    have hmem : e ∈ shadowTriples (deletion E x) p :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨heE,hxe⟩,h3,hpe⟩
    have hpos := card_pos.mpr ⟨e,hmem⟩
    have hzero : (shadowTriples (deletion E x) p).card = 0 := (mem_filter.mp hx).2
    omega
  by_cases h0 : T.card = 0
  · have hsub : D ⊆ univ \ p := filter_subset _ _
    have hle := card_le_card hsub
    simpa [h0,card_sdiff_of_subset (subset_univ p),hp] using hle
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨_,he3,hpe⟩ := mem_filter.mp he
  have hsub : D ⊆ e \ p := fun x hx => mem_sdiff.mpr ⟨hmeet hx he,houtside hx⟩
  have hle : D.card ≤ 1 := by
    simpa [card_sdiff_of_subset hpe,he3,hp] using card_le_card hsub
  by_cases h1 : T.card = 1
  · simpa [h0,h1] using hle
  simp only [h0,h1,ite_false,zero_add]
  by_contra! hpos
  obtain ⟨x,hx⟩ := card_pos.mp hpos
  have row_eq (f) (hf : f ∈ T) : insert x p = f := by
    obtain ⟨_,h3,hpf⟩ := mem_filter.mp hf
    exact eq_of_subset_of_card_le (insert_subset (hmeet hx hf) hpf)
      (by simp [h3,hp,card_insert_of_notMem (houtside hx)])
  have hcard : T.card ≤ 1 := card_le_one.mpr
    (fun f hf g hg => (row_eq f hf).symm.trans (row_eq g hg))
  omega

private theorem count_missing_deletions (S : Finset (Fin n)) :
    (∑ x, (pairsOfTripleDegree (deletion E x) (S.erase x) 0).card) ≤
      (n - 2) * (pairsOfTripleDegree E S 0).card + (pairsOfTripleDegree E S 1).card := by
  classical
  let P := S.powersetCard 2
  have family_eq (x : Fin n) :
      pairsOfTripleDegree (deletion E x) (S.erase x) 0 =
        P.filter (fun p => x ∈ missingAfterDeletion E p) := by
    ext p
    simp only [pairsOfTripleDegree, P, missingAfterDeletion, mem_filter, mem_powersetCard,
      mem_sdiff, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hsub,h2⟩,hzero⟩
      exact ⟨⟨hsub.trans (erase_subset _ _),h2⟩,fun h => notMem_erase _ _ (hsub h),hzero⟩
    · rintro ⟨⟨hsub,h2⟩,hxp,hzero⟩
      exact ⟨⟨fun u hu => mem_erase.mpr ⟨fun heq => hxp (heq ▸ hu),hsub hu⟩,h2⟩,hzero⟩
  calc
    _ = ∑ x : Fin n, ∑ p ∈ P, if x ∈ missingAfterDeletion E p then 1 else 0 := by
      simp_rw [family_eq,card_eq_sum_ones,sum_filter]
    _ = ∑ p ∈ P, (missingAfterDeletion E p).card := by
      rw [sum_comm]
      simp
    _ ≤ ∑ p ∈ P, ((if (shadowTriples E p).card = 0 then n - 2 else 0) +
        (if (shadowTriples E p).card = 1 then 1 else 0)) :=
      sum_le_sum fun p hp => missingAfterDeletion_bound p (mem_powersetCard.mp hp).2
    _ = _ := by
      simp [pairsOfTripleDegree,P,sum_add_distrib,← sum_filter,Nat.mul_comm]

/-- Lemma 2.6(1). The zero- and one-degree terms count unordered pairs in `S`
lying in zero and one three-element edges, respectively. -/
theorem minorMinimal_shadow_count (hm : MinorMinimal E 3) (hw : AtLeast E 3)
    (S : Finset (Fin n)) :
    (n - 1) * S.card - 3 * n ≤
      (n - 2) * (pairsOfTripleDegree E S 0).card + (pairsOfTripleDegree E S 1).card := by
  classical
  have hlocal (x : Fin n) := sites_le_three_add_missing (hm.2 x).1
    (fun e he => hw e (mem_filter.mp he).1) (S.erase x)
  have hsum := sum_le_sum (s := (univ : Finset (Fin n))) (fun x _ => hlocal x)
  have hrestore (x : Fin n) : (S.erase x).card + (if x ∈ S then 1 else 0) = S.card := by
    by_cases hx : x ∈ S
    · have := card_pos.mpr ⟨x,hx⟩
      simp [hx,card_erase_of_mem hx]; omega
    · simp [hx]
  have herr := sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun x _ => hrestore x)
  simp only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, card_univ, Fintype.card_fin] at hsum herr
  have hones : (∑ x : Fin n, if x ∈ S then 1 else 0) = S.card := by
    simp
  rw [hones] at herr
  have hmissing := count_missing_deletions (E := E) S
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel, Nat.succ_mul] at *
    omega

/-- Lemma 2.6(2), the five-site exclusion at order eight and above. -/
theorem minorMinimal_shadow_K5_free (hm : MinorMinimal E 3) (hw : AtLeast E 3)
    (hn : 8 ≤ n) {S : Finset (Fin n)} (hs : S.card = 5) : ¬ ShadowClique E S := by
  classical
  intro hc
  have hd : pairsOfTripleDegree E S 0 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hpair,hzero⟩ := mem_filter.mp hp
    have hpos := card_pos.mpr (hc p hpair)
    omega
  have hp : (pairsOfTripleDegree E S 1).card ≤ 10 := calc
    _ ≤ (S.powersetCard 2).card := card_le_card (filter_subset _ _)
    _ = 10 := by rw [card_powersetCard,hs]; decide
  have h := minorMinimal_shadow_count hm hw S
  rw [hd,hs] at h
  simp only [card_empty,mul_zero,zero_add] at h
  omega


end Ding
