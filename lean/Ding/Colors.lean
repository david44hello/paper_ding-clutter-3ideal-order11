/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Ding.Definitions
public import Mathlib.Data.Fintype.Card
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section
namespace Ding
open Finset

/-- The mate equations force eleven distinct four-sets. -/
theorem CubicLehman11.mate_count {A : Fam 11} {B : Finset (Fin 11) → Finset (Fin 11)}
    (h : CubicLehman11 A B) : (A.image B).card = 11 := by
  refine Eq.trans (card_image_of_injOn ?_) h.row_count
  intro a ha b hb he
  by_contra hne
  have hd : (a ∩ B a).card = 2 := by simpa using h.hits a ha a ha
  have ho : (a ∩ B b).card = 1 := by simpa [hne] using h.hits a ha b hb
  rw [he] at hd
  omega

namespace FourColorGraph11
variable (G : FourColorGraph11)

theorem ordinary_count (h : G.Shape) : G.colorsᶜ.card = 7 := by
  simp [Finset.card_compl, h.colors_card]

private theorem row_inter (h : G.Shape) {p} (hp : p ∈ G.edges) :
    edgeRow p ∩ G.colors = {p.1} := by
  obtain ⟨hc, ho, -⟩ := h.edge_shape p hp
  ext v
  simp only [edgeRow, mem_inter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨he, hv⟩
    exact he.resolve_right (fun he' => (mem_compl.mp (ho he')) hv)
  · rintro rfl
    exact ⟨Or.inl rfl, hc⟩

private theorem row_sdiff (h : G.Shape) {p} (hp : p ∈ G.edges) :
    edgeRow p \ G.colors = p.2 := by
  obtain ⟨hc, ho, -⟩ := h.edge_shape p hp
  ext v
  simp only [edgeRow, mem_sdiff, mem_insert]
  constructor
  · rintro ⟨he, hv⟩
    exact he.resolve_left (fun he' => hv (he' ▸ hc))
  · exact fun hv => ⟨Or.inr hv, mem_compl.mp (ho hv)⟩

private theorem special_inter (h : G.Shape) :
    G.specialRow ∩ G.colors = G.distinguished := by
  ext v
  simp only [specialRow, mem_inter, mem_insert]
  constructor
  · rintro ⟨rfl | hv, hc⟩
    · exact (h.special_out hc).elim
    · exact hv
  · exact fun hv => ⟨Or.inr hv, h.distinguished_sub hv⟩

/-- In the reconstructed family the four colors already give the prescribed fixed mate. -/
theorem fixedMate (h : G.Shape) :
    G.colors.card = 4 ∧ G.specialRow ∈ G.rows ∧
      ∀ r ∈ G.rows, (r ∩ G.colors).card = if r = G.specialRow then 2 else 1 := by
  refine ⟨h.colors_card, mem_insert_self _ _, ?_⟩
  intro r hr
  by_cases he : r = G.specialRow
  · simp [he, G.special_inter h, h.distinguished_card]
  · obtain ⟨p, hp, rfl⟩ := mem_image.mp ((mem_insert.mp hr).resolve_left he)
    simp [he, G.row_inter h hp]

private theorem rows_injective (h : G.Shape) :
    Set.InjOn edgeRow (G.edges : Set _) := by
  intro p hp q hq he
  apply Prod.ext
  · have hc := congrArg (fun r => r ∩ G.colors) he
    simpa [G.row_inter h hp, G.row_inter h hq] using hc
  · have ho := congrArg (fun r => r \ G.colors) he
    simpa [G.row_sdiff h hp, G.row_sdiff h hq] using ho

private theorem special_fresh (h : G.Shape) : G.specialRow ∉ G.edges.image edgeRow := by
  rintro hr
  obtain ⟨p, hp, he⟩ := mem_image.mp hr
  have hc := congrArg (fun r => (r ∩ G.colors).card) he
  simp [G.row_inter h hp, G.special_inter h, h.distinguished_card] at hc

private theorem rows_card (h : G.Shape) : G.rows.card = G.edges.card + 1 := by
  rw [rows, card_insert_of_notMem (G.special_fresh h), card_image_of_injOn (G.rows_injective h)]

private theorem incidence (h : G.Shape) (v : Fin 11) :
    (G.rows.filter (v ∈ ·)).card =
      (G.edges.filter (fun p => v ∈ edgeRow p)).card + (if v ∈ G.specialRow then 1 else 0) := by
  classical
  have hf : G.specialRow ∉ (G.edges.image edgeRow).filter (v ∈ ·) :=
    fun hm => G.special_fresh h (mem_filter.mp hm).1
  have hc : ((G.edges.image edgeRow).filter (v ∈ ·)).card =
      (G.edges.filter (fun p => v ∈ edgeRow p)).card := by
    rw [filter_image]
    exact card_image_of_injOn (fun p hp q hq he =>
      G.rows_injective h (mem_filter.mp hp).1 (mem_filter.mp hq).1 he)
  by_cases hv : v ∈ G.specialRow <;> simp [rows, filter_insert, hv, hf, hc]

private theorem color_incidence (h : G.Shape) {v} (hv : v ∈ G.colors) :
    (G.rows.filter (v ∈ ·)).card =
      G.multiplicity v + (if v ∈ G.distinguished then 1 else 0) := by
  have he : G.edges.filter (fun p => v ∈ edgeRow p) = G.edges.filter (fun p => p.1 = v) := by
    apply filter_congr
    intro p hp
    have hn : v ∉ p.2 := fun hh => (mem_compl.mp ((h.edge_shape p hp).2.1 hh)) hv
    simp [edgeRow, hn, eq_comm]
  have hn : v ≠ G.special := fun eq => h.special_out (eq ▸ hv)
  rw [G.incidence h, he]
  simp [multiplicity, specialRow, hn]

private theorem ordinary_incidence (h : G.Shape) {v} (hv : v ∉ G.colors) :
    (G.rows.filter (v ∈ ·)).card = G.degree v + (if v = G.special then 1 else 0) := by
  have he : G.edges.filter (fun p => v ∈ edgeRow p) = G.edges.filter (fun p => v ∈ p.2) := by
    apply filter_congr
    intro p hp
    have hn : v ≠ p.1 := fun eq => hv (eq ▸ (h.edge_shape p hp).1)
    simp [edgeRow, hn]
  have hn : v ∉ G.distinguished := fun hh => hv (h.distinguished_sub hh)
  rw [G.incidence h, he]
  simp [degree, specialRow, hn]

/-- Reverse reconstruction gives eleven distinct triples, cubic on all eleven sites. -/
theorem cubicRows (h : G.Valid) : CubicRows11 G.rows := by
  refine ⟨by rw [G.rows_card h.toShape, h.edge_count], ?_, ?_⟩
  · intro r hr
    rcases mem_insert.mp hr with rfl | hm
    · have hn : G.special ∉ G.distinguished := fun hh => h.special_out (h.distinguished_sub hh)
      simp [specialRow, hn, h.distinguished_card]
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp hm
      obtain ⟨hc, ho, hcard⟩ := h.edge_shape p hp
      have hn : p.1 ∉ p.2 := fun hh => mem_compl.mp (ho hh) hc
      simp [edgeRow, hn, hcard]
  · intro v
    by_cases hv : v ∈ G.colors
    · rw [G.color_incidence h.toShape hv, h.color_count v hv]
      split <;> decide
    · rw [G.ordinary_incidence h.toShape hv, h.ordinary_degree v hv]
      split <;> decide

theorem reconstruct {B : Finset (Fin 11) → Finset (Fin 11)}
    (h : G.Valid) (hm : LehmanMates11 G.rows B) : CubicLehman11 G.rows B :=
  ⟨G.cubicRows h, hm⟩

end FourColorGraph11

/-- Theorem 7.2(2), forward direction, around the mate of any chosen row. -/
theorem fourColor_decomposition {A : Fam 11} {B : Finset (Fin 11) → Finset (Fin 11)}
    (h : CubicLehman11 A B) {a : Finset (Fin 11)} (ha : a ∈ A) :
    ∃ G : FourColorGraph11, G.Valid ∧ G.colors = B a ∧ G.specialRow = a ∧ G.rows = A := by
  classical
  have hd : (a ∩ B a).card = 2 := by simpa using h.hits a ha a ha
  have hxcard : (a \ B a).card = 1 := by
    have := card_sdiff_add_card_inter a (B a)
    have := h.row_size a ha
    omega
  obtain ⟨x, hx⟩ := card_eq_one.mp hxcard
  have hxmem : x ∈ a \ B a := hx ▸ mem_singleton_self _
  have hspecial : insert x (a ∩ B a) = a := by
    ext v
    have hh : v ∈ a \ B a ↔ v = x := by rw [hx, mem_singleton]
    simp only [mem_sdiff] at hh
    simp only [mem_insert, mem_inter]
    tauto
  -- The ordinary rows have exactly one possible color.
  let c (r : Finset (Fin 11)) : Fin 11 :=
    if hh : ∃ v : Fin 11, r ∩ B a = {v} then Classical.choose hh else 0
  have hc {r : Finset (Fin 11)} (hr : r ∈ A.erase a) : r ∩ B a = {c r} := by
    obtain ⟨hne, hm⟩ := mem_erase.mp hr
    have hh := card_eq_one.mp (by simpa [hne] using h.hits r hm a ha : (r ∩ B a).card = 1)
    simpa only [c, dite_eq_left hh] using Classical.choose_spec hh
  let encode (r : Finset (Fin 11)) := (c r, r \ B a)
  have hdecode {r : Finset (Fin 11)} (hr : r ∈ A.erase a) :
      FourColorGraph11.edgeRow (encode r) = r := by
    ext v
    have hh : v ∈ r ∩ B a ↔ v = c r := by rw [hc hr, mem_singleton]
    simp only [mem_inter] at hh
    simp only [FourColorGraph11.edgeRow, encode, mem_insert, mem_sdiff]
    tauto
  let G : FourColorGraph11 := ⟨B a, x, a ∩ B a, (A.erase a).image encode⟩
  have hs : G.Shape := by
    refine ⟨h.mate_size a ha, (mem_sdiff.mp hxmem).2, inter_subset_right, hd, ?_⟩
    intro p hp
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hp
    have hm : c r ∈ r ∩ B a := hc hr ▸ mem_singleton_self _
    refine ⟨(mem_inter.mp hm).2, fun v hv => mem_compl.mpr (mem_sdiff.mp hv).2, ?_⟩
    change (r \ B a).card = 2
    have := card_sdiff_add_card_inter r (B a)
    have := h.row_size r (mem_erase.mp hr).2
    have hh : (r ∩ B a).card = 1 := by simp [hc hr]
    omega
  have hrows : G.rows = A := by
    change insert (insert x (a ∩ B a)) (((A.erase a).image encode).image _) = A
    rw [hspecial, image_image]
    have hi : (A.erase a).image (FourColorGraph11.edgeRow ∘ encode) = A.erase a := by
      calc
        _ = (A.erase a).image id := image_congr (fun r hr => hdecode hr)
        _ = _ := image_id
    rw [hi, insert_erase ha]
  refine ⟨G, ⟨hs, ?_, ?_, ?_⟩, rfl, hspecial, hrows⟩
  · have hh := G.rows_card hs
    rw [hrows, h.row_count] at hh
    omega
  · intro v hv
    have hh := G.color_incidence hs hv
    rw [hrows, h.degree] at hh
    by_cases hm : v ∈ G.distinguished <;> simp only [hm, ite_true, ite_false] at hh ⊢ <;> omega
  · intro v hv
    have hh := G.ordinary_incidence hs hv
    rw [hrows, h.degree] at hh
    by_cases hm : v = G.special
    · rw [ite_eq_left hm] at hh ⊢
      omega
    · rw [ite_eq_right hm] at hh ⊢
      omega

/-- Exact reconstruction around a specified mate, conditional only on the proposed
mate sizes and the matrix-product equations. -/
theorem cubicLehman11_iff_fourColor {A : Fam 11} {B : Finset (Fin 11) → Finset (Fin 11)}
    (hm : LehmanMates11 A B) {a : Finset (Fin 11)} (ha : a ∈ A) :
    CubicLehman11 A B ↔ ∃ G : FourColorGraph11,
      G.Valid ∧ G.colors = B a ∧ G.specialRow = a ∧ G.rows = A := by
  refine ⟨fun h => fourColor_decomposition h ha, ?_⟩
  rintro ⟨G, hg, _, _, rfl⟩
  exact G.reconstruct hg hm

/-- The cyclic core actually has distinct colors on a parallel pair. Labels are zero-based. -/
theorem cyclic_fourColor_parallel :
    ∃ G : FourColorGraph11, G.Valid ∧
      G.rows = univ.image (fun i : Fin 11 => ({i, i+1, i+2} : Finset (Fin 11))) ∧
      (0, {1, 2}) ∈ G.edges ∧ (3, {1, 2}) ∈ G.edges := by
  let G : FourColorGraph11 := ⟨{0, 3, 6, 9}, 10, {0, 9},
    {(0, {1, 2}), (3, {1, 2}), (3, {2, 4}), (3, {4, 5}), (6, {4, 5}),
     (6, {5, 7}), (6, {7, 8}), (9, {7, 8}), (9, {8, 10}), (0, {10, 1})}⟩
  refine ⟨G, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> decide +kernel

/-- A transversal must supply at least one incidence to each of eleven rows,
and any one site supplies only three. -/
theorem CubicRows11.transversal_floor {A : Fam 11} (h : CubicRows11 A)
    (T : Finset (Fin 11)) (ht : Trans A T) : 4 ≤ T.card := by
  have hc : A.card * 1 ≤ T.card * 3 := by
    apply card_mul_le_card_mul (fun (r : Finset (Fin 11)) (v : Fin 11) => v ∈ r)
    · intro r hr
      obtain ⟨v, hvr, hvt⟩ := ht r hr
      exact card_pos.mpr ⟨v, mem_filter.mpr ⟨hvt, hvr⟩⟩
    · intro v _
      exact (h.degree v).le
  rw [h.row_count] at hc
  omega

/-- If an edge meets every four-transversal of A and all transversals have size at least
four, every such edge of size at least seven contains a row of A. -/
theorem large_edge_contains_row {A : Fam 11} {e : Finset (Fin 11)}
    (hmin : ∀ T, Trans A T → 4 ≤ T.card)
    (hhit : ∀ T, Trans A T → T.card = 4 → (e ∩ T).Nonempty)
    (hsize : 7 ≤ e.card) : ∃ r ∈ A, r ⊆ e := by
  classical
  by_contra! hnone
  have ht : Trans A eᶜ := by
    intro r hr
    by_contra! hh
    apply hnone r hr
    intro v hv
    by_contra hn
    exact hh v hv (mem_compl.mpr hn)
  have hl := hmin _ ht
  have hc : eᶜ.card = 4 := by
    have := e.card_add_card_compl
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨v, hv⟩ := hhit _ ht hc
  exact mem_compl.mp (mem_inter.mp hv).2 (mem_inter.mp hv).1

/-- The size clause of Theorem 7.2(1), for the family of triples of any width-at-least-three
clutter on eleven vertices satisfying the transversal assumptions. -/
theorem cubic_extra_edge_size {N A : Fam 11} {e : Finset (Fin 11)}
    (hcl : IsClutter N) (hwidth : AtLeast N 3)
    (htriples : A = N.filter (fun r => r.card = 3))
    (hmin : ∀ T, Trans A T → 4 ≤ T.card)
    (he : e ∈ N) (hextra : e ∉ A)
    (hhit : ∀ T, Trans A T → T.card = 4 → (e ∩ T).Nonempty) :
    4 ≤ e.card ∧ e.card ≤ 6 := by
  have hsmall := hwidth e he
  have hthree : e.card ≠ 3 := fun hh => hextra (htriples ▸ mem_filter.mpr ⟨he, hh⟩)
  refine ⟨by omega, ?_⟩
  by_contra! hlarge
  obtain ⟨r, hr, hrs⟩ := large_edge_contains_row hmin hhit hlarge
  have hrN := (mem_filter.mp (htriples ▸ hr)).1
  exact hextra (hcl r hrN e he hrs ▸ hr)

/-- Specialization of the generic size bound to an arbitrary cubic core. -/
theorem CubicRows11.extra_edge_size {N A : Fam 11} (h : CubicRows11 A)
    (hcl : IsClutter N) (hwidth : AtLeast N 3)
    (htriples : A = N.filter (fun r => r.card = 3)) {e : Finset (Fin 11)}
    (he : e ∈ N) (hextra : e ∉ A)
    (hhit : ∀ T, Trans A T → T.card = 4 → (e ∩ T).Nonempty) :
    4 ≤ e.card ∧ e.card ≤ 6 :=
  cubic_extra_edge_size hcl hwidth htriples h.transversal_floor he hextra hhit


end Ding
