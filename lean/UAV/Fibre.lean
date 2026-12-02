import UAV.Imports
import Mathlib.MeasureTheory.Measure.Real

/-!
# The one-dimensional kernels of Theorems 4.4 and 7.4

In both expansions the area of the moved set is computed fibre by fibre along the normal
direction of the contact set.  These lemmas are the fibre computations: Step `E_1` of the
proof of Theorem 4.4 (one-sided) and Step 3 of the proof of Theorem 7.4 (two-sided).
The reduction of the area to these fibres (collars, Fubini, the estimates near the
junction points) is not formalised.
-/

open Set MeasureTheory

namespace UAV

/-- Fibre of the one-sided expansion (proof of Theorem 4.4, set `E_1`): on the normal
segment `(0,δ)` over a contact point the moved point is in the footprint iff
`ψ(s) ≤ 0`, with `ψ(s) = s - a + O(e)`.  The length of that set is `a₊` up to `e`. -/
theorem fibre_one_sided {a e δ : ℝ} (he : 0 ≤ e) (hδ : |a| + e < δ) (ψ : ℝ → ℝ)
    (hψ : ∀ s ∈ Ioo 0 δ, |ψ s - (s - a)| ≤ e) :
    |volume.real {s | s ∈ Ioo 0 δ ∧ ψ s ≤ 0} - max a 0| ≤ e := by
  have ha := le_abs_self a
  have ha' := neg_abs_le a
  have hsub1 : Ioc 0 (a - e) ⊆ {s | s ∈ Ioo 0 δ ∧ ψ s ≤ 0} := by
    rintro s ⟨hs0, hse⟩
    have hs : s ∈ Ioo 0 δ := ⟨hs0, by linarith⟩
    refine ⟨hs, ?_⟩
    have := hψ s hs
    have := le_abs_self (ψ s - (s - a))
    linarith
  have hsub2 : {s | s ∈ Ioo 0 δ ∧ ψ s ≤ 0} ⊆ Ioc 0 (a + e) := by
    rintro s ⟨hs, hψs⟩
    refine ⟨hs.1, ?_⟩
    have := hψ s hs
    have := neg_abs_le (ψ s - (s - a))
    linarith
  have lo : volume.real (Ioc 0 (a - e)) ≤ volume.real {s | s ∈ Ioo 0 δ ∧ ψ s ≤ 0} :=
    measureReal_mono hsub1 (ne_top_of_le_ne_top measure_Ioc_lt_top.ne (measure_mono hsub2))
  have hi : volume.real {s | s ∈ Ioo 0 δ ∧ ψ s ≤ 0} ≤ volume.real (Ioc 0 (a + e)) :=
    measureReal_mono hsub2 measure_Ioc_lt_top.ne
  rw [Real.volume_real_Ioc, sub_zero] at lo hi
  rw [abs_le]
  constructor
  · have : max a 0 - e ≤ max (a - e) 0 := by
      rcases le_total a 0 with h | h
      · rw [max_eq_right h]; exact le_trans (by linarith) (le_max_right _ _)
      · rw [max_eq_left h]; exact le_max_left _ _
    linarith
  · have : max (a + e) 0 ≤ max a 0 + e := by
      apply max_le
      · linarith [le_max_left a 0]
      · linarith [le_max_right a 0]
    linarith

/-- Fibre of the two-sided expansion (Step 3 of the proof of Theorem 7.4): on the normal
segment `(-δ,δ)` a point belongs to the symmetric difference iff exactly one of `s ≤ 0`
(old set) and `ψ(s) ≤ 0` (moved set) holds, with `ψ(s) = s - a + O(e)`.  Its length is
`|a|` up to `2e`. -/
theorem fibre_two_sided {a e δ : ℝ} (he : 0 ≤ e) (hδ : |a| + e < δ) (ψ : ℝ → ℝ)
    (hψ : ∀ s ∈ Ioo (-δ) δ, |ψ s - (s - a)| ≤ e) :
    |volume.real {s | s ∈ Ioo (-δ) δ ∧ ((s ≤ 0) ↔ ¬ ψ s ≤ 0)} - abs a| ≤ 2 * e := by
  set D := {s | s ∈ Ioo (-δ) δ ∧ ((s ≤ 0) ↔ ¬ ψ s ≤ 0)} with hD
  have ha := le_abs_self a
  have ha' := neg_abs_le a
  have hup : D ⊆ Ioc (a - e) 0 ∪ Ioc 0 (a + e) := by
    rintro s ⟨hs, hiff⟩
    have h1 := hψ s hs
    have h2 := le_abs_self (ψ s - (s - a))
    have h3 := neg_abs_le (ψ s - (s - a))
    rcases le_or_gt s 0 with h | h
    · left; have := hiff.mp h; push_neg at this; exact ⟨by linarith, h⟩
    · right
      have : ψ s ≤ 0 := by
        by_contra hc; exact absurd (hiff.mpr hc) (not_le.mpr h)
      exact ⟨h, by linarith⟩
  have hlo1 : Ioc 0 (a - e) ⊆ D := by
    rintro s ⟨h0, h1⟩
    have hs : s ∈ Ioo (-δ) δ := ⟨by linarith, by linarith⟩
    refine ⟨hs, ?_⟩
    have := hψ s hs
    have := le_abs_self (ψ s - (s - a))
    constructor
    · intro hc; linarith
    · intro hc; exact absurd (by linarith) hc
  have hlo2 : Ioc (a + e) 0 ⊆ D := by
    rintro s ⟨h0, h1⟩
    have hs : s ∈ Ioo (-δ) δ := ⟨by linarith, by linarith⟩
    refine ⟨hs, ?_⟩
    have := hψ s hs
    have := neg_abs_le (ψ s - (s - a))
    constructor
    · intro _; push_neg; linarith
    · intro _; exact h1
  have hfin : volume D ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_union_lt_top measure_Ioc_lt_top measure_Ioc_lt_top).ne
      (measure_mono hup)
  have hdisj : Disjoint (Ioc 0 (a - e)) (Ioc (a + e) 0) := by
    rw [Set.disjoint_left]; rintro s ⟨h0, _⟩ ⟨_, h1⟩; linarith
  have lo : volume.real (Ioc 0 (a - e)) + volume.real (Ioc (a + e) 0) ≤ volume.real D := by
    rw [← measureReal_union hdisj measurableSet_Ioc measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne]
    exact measureReal_mono (union_subset hlo1 hlo2) hfin
  have hi : volume.real D ≤ volume.real (Ioc (a - e) 0) + volume.real (Ioc 0 (a + e)) :=
    le_trans (measureReal_mono hup
      (measure_union_lt_top measure_Ioc_lt_top measure_Ioc_lt_top).ne) (measureReal_union_le _ _)
  simp only [Real.volume_real_Ioc] at lo hi
  rw [abs_le]
  constructor
  · rcases le_total a 0 with h | h
    · rw [abs_of_nonpos h]
      have := le_max_left (0 - (a + e)) 0
      have := le_max_right (a - e - 0) 0
      linarith
    · rw [abs_of_nonneg h]
      have := le_max_left (a - e - 0) 0
      have := le_max_right (0 - (a + e)) 0
      linarith
  · rcases le_total a 0 with h | h
    · rw [abs_of_nonpos h]
      have : max (0 - (a - e)) 0 ≤ -a + e := max_le (by linarith) (by linarith)
      have : max (a + e - 0) 0 ≤ e := max_le (by linarith) he
      linarith
    · rw [abs_of_nonneg h]
      have : max (0 - (a - e)) 0 ≤ e := max_le (by linarith) he
      have : max (a + e - 0) 0 ≤ a + e := max_le (by linarith) (by linarith)
      linarith

end UAV
