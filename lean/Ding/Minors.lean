/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Ding.Weights
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace Ding
open Finset
variable {n r : ℕ} {E : Fam n} {v : Fin n} {B : Finset (Fin n)} {y : Fin n → ℕ}

/-- Every edge contains an inclusion-minimal edge of the original family. -/
theorem exists_minimized_subset {e : Finset (Fin n)} (he : e ∈ E) :
    ∃ f ∈ minimize E, f ⊆ e := by
  induction e using Finset.strongInduction with
  | H e ih =>
    by_cases hm : ∀ f ∈ E, ¬ f ⊂ e
    · exact ⟨e, mem_filter.mpr ⟨he, hm⟩, Subset.rfl⟩
    · push Not at hm
      obtain ⟨f, hf, hfe⟩ := hm
      obtain ⟨g, hg, hgf⟩ := ih f hfe hf
      exact ⟨g, hg, hgf.trans hfe.le⟩

theorem cover_minimize_iff : Cover (minimize E) r y ↔ Cover E r y := by
  constructor
  · intro h e he
    obtain ⟨f, hf, hfe⟩ := exists_minimized_subset he
    exact (h f hf).trans (Finset.sum_le_sum_of_subset hfe)
  · intro h e he
    exact h e (mem_filter.mp he).1

theorem trans_minimize_iff : Trans (minimize E) B ↔ Trans E B := by
  constructor
  · intro h e he
    obtain ⟨f, hf, hfe⟩ := exists_minimized_subset he
    obtain ⟨u, hu, huB⟩ := h f hf
    exact ⟨u, hfe hu, huB⟩
  · intro h e he
    exact h e (mem_filter.mp he).1

theorem rIdeal_minimize_iff : RIdeal (minimize E) r ↔ RIdeal E r := by
  simp only [RIdeal, cover_minimize_iff, trans_minimize_iff]

theorem trans_con_imp (h : Trans (contraction E v) B) : Trans E B := by
  intro e he
  obtain ⟨u, hu, huB⟩ := h (e.erase v) (mem_image_of_mem _ he)
  exact ⟨u, (mem_erase.mp hu).2, huB⟩

theorem cover_restrict (h : Cover E r y) (hv : y v = 0) : Cover (contraction E v) r y := by
  intro f hf
  obtain ⟨e, he, rfl⟩ := mem_image.mp hf
  by_cases hve : v ∈ e
  · simpa [← e.sum_erase_add y hve, hv] using h e he
  · simpa [erase_eq_of_notMem hve] using h e he

theorem deletion_rIdeal (h : RIdeal E r) (v : Fin n) : RIdeal (deletion E v) r := by
  intro w y hy
  let w' (u : Fin n) := if u = v then 0 else w u
  let y' (u : Fin n) := if u = v then r else y u
  have hcov : Cover E r y' := by
    intro e he
    by_cases hv : v ∈ e
    · simpa [y'] using Finset.single_le_sum (f := y') (fun _ _ => Nat.zero_le _) hv
    · exact (hy e (mem_filter.mpr ⟨he, hv⟩)).trans_eq (sum_congr rfl fun u hu => by
        have huv : u ≠ v := fun eq => hv (eq ▸ hu)
        simp [y', huv])
  obtain ⟨B, hB, hcost⟩ := h w' y' hcov
  refine ⟨B.erase v, ?_, ?_⟩
  · intro e he
    obtain ⟨u, hu, huB⟩ := hB e (mem_filter.mp he).1
    have huv : u ≠ v := fun eq => (mem_filter.mp he).2 (eq ▸ hu)
    exact ⟨u, hu, mem_erase.mpr ⟨huv, huB⟩⟩
  · have hleft : (∑ u ∈ B.erase v, w u) ≤ ∑ u ∈ B, w' u := calc
        _ = ∑ u ∈ B.erase v, w' u := sum_congr rfl fun u hu => by simp [w', (mem_erase.mp hu).1]
        _ ≤ _ := sum_le_sum_of_subset (erase_subset _ _)
    refine (Nat.mul_le_mul_left r hleft).trans (hcost.trans (sum_le_sum fun u _ => ?_))
    by_cases huv : u = v <;> simp [w', y', huv]

/-- Charging more than the entire cover cost at `v` forces the witness to avoid it. -/
theorem contraction_witness_avoids (h : RIdeal E r) (hr : 0 < r)
    (w y : Fin n → ℕ) (hc : Cover (contraction E v) r y) :
    ∃ B, v ∉ B ∧ Trans (contraction E v) B ∧
      r * (∑ u ∈ B, w u) ≤ ∑ u, w u * y u := by
  let cost := ∑ u, w u * y u
  let w' (u : Fin n) := if u = v then cost + 1 else w u
  let y' (u : Fin n) := if u = v then 0 else y u
  have hcov : Cover E r y' := by
    intro e he
    calc
      r ≤ ∑ u ∈ e.erase v, y u := hc _ (mem_image_of_mem _ he)
      _ = ∑ u ∈ e.erase v, y' u := sum_congr rfl fun u hu => by simp [y', (mem_erase.mp hu).1]
      _ ≤ _ := sum_le_sum_of_subset (erase_subset _ _)
  obtain ⟨B, hB, hbound⟩ := h w' y' hcov
  have hcost : r * (∑ u ∈ B, w' u) ≤ cost := by
    refine hbound.trans (sum_le_sum fun u _ => ?_)
    by_cases huv : u = v <;> simp [w', y', huv]
  have hav : v ∉ B := by
    intro hv
    have hcharge : cost + 1 ≤ ∑ u ∈ B, w' u := by
      simpa [w'] using single_le_sum (f := w') (fun _ _ => Nat.zero_le _) hv
    have htotal := Nat.le_mul_of_pos_left (∑ u ∈ B, w' u) hr
    omega
  refine ⟨B, hav, ?_, ?_⟩
  · intro f hf
    obtain ⟨e, he, rfl⟩ := mem_image.mp hf
    obtain ⟨u, hu, huB⟩ := hB e he
    exact ⟨u, mem_erase.mpr ⟨fun eq => hav (eq ▸ huB), hu⟩, huB⟩
  · have heq : (∑ u ∈ B, w u) = ∑ u ∈ B, w' u := sum_congr rfl fun u hu => by
      have huv : u ≠ v := fun eq => hav (eq ▸ hu)
      simp [w', huv]
    simpa only [heq] using hcost

theorem contraction_rIdeal (h : RIdeal E r) (hr : 0 < r) (v : Fin n) :
    RIdeal (contraction E v) r := by
  intro w y hy
  obtain ⟨B, _, hB, hcost⟩ := contraction_witness_avoids h hr w y hy
  exact ⟨B, hB, hcost⟩

inductive MinorOp (n : ℕ)
  | delete (v : Fin n)
  | contract (v : Fin n)

def MinorOp.vertex : MinorOp n → Fin n
  | .delete v | .contract v => v

/-- Contraction keeps only the inclusion-minimal remaining rows, as in the paper. -/
def MinorOp.apply (E : Fam n) : MinorOp n → Fam n
  | .delete v => deletion E v
  | .contract v => minimize (contraction E v)

/-- Perform an ordered sequence of deletions and clutter contractions. -/
def runMinor (E : Fam n) : List (MinorOp n) → Fam n
  | [] => E
  | a :: tail => runMinor (a.apply E) tail

theorem rIdeal_minor_closed (h : RIdeal E r) (hr : 0 < r) (ops : List (MinorOp n)) :
    RIdeal (runMinor E ops) r := by
  induction ops generalizing E with
  | nil => exact h
  | cons a tail ih =>
    apply ih (E := a.apply E)
    cases a with
    | delete v => exact deletion_rIdeal h v
    | contract v => exact rIdeal_minimize_iff.mpr (contraction_rIdeal h hr v)

/-- Distinct vertices keep each operation on the current ground set. In particular,
a first operation on an isolated vertex still makes a proper minor. -/
theorem minorMinimal_iff_proper (hr : 0 < r) : MinorMinimal E r ↔
    ¬ RIdeal E r ∧ ∀ ops : List (MinorOp n), ops ≠ [] →
      (ops.map MinorOp.vertex).Nodup → RIdeal (runMinor E ops) r := by
  constructor
  · rintro ⟨hbad, hstep⟩
    refine ⟨hbad, ?_⟩
    intro ops hne _
    cases ops with
    | nil => exact (hne rfl).elim
    | cons a tail =>
      refine rIdeal_minor_closed (E := a.apply E) ?_ hr tail
      cases a with
      | delete v => exact (hstep v).1
      | contract v => exact rIdeal_minimize_iff.mpr (hstep v).2
  · rintro ⟨hbad, hall⟩
    refine ⟨hbad, fun v => ⟨?_, ?_⟩⟩
    · exact hall [.delete v] (by simp) (by simp)
    · exact rIdeal_minimize_iff.mp (hall [.contract v] (by simp) (by simp))

end Ding
