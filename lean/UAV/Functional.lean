import UAV.Sharp
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Proposition 3.2(a),(b) and Corollary 5.3(a).  `J_Y(z) = ∫_Y w · χ_z`, where
`χ_z y = χ_K (S_z y) ∈ [0,1]`. -/

open MeasureTheory Set

namespace UAV

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Proposition 3.2(a), first part. -/
theorem freeJ_nonneg {Y : Set α} {w χ : α → ℝ} (hw : ∀ y, 0 ≤ w y) (hχ : ∀ y, 0 ≤ χ y) :
    0 ≤ ∫ y in Y, w y * χ y ∂μ :=
  integral_nonneg fun y => mul_nonneg (hw y) (hχ y)

/-- Proposition 3.2(a), second part: at the true pose the observed ground is free. -/
theorem freeJ_true {Y : Set α} {w χ : α → ℝ} (hχ : ∀ y ∈ Y, χ y = 0) (hY : MeasurableSet Y) :
    ∫ y in Y, w y * χ y ∂μ = 0 := by
  rw [setIntegral_congr_fun hY (g := fun _ => (0 : ℝ)) fun y hy => by simp [hχ y hy]]
  simp

/-- Proposition 3.2(b). -/
theorem freeJ_mono_set {Y Y' : Set α} {w χ : α → ℝ} (hw : ∀ y, 0 ≤ w y) (hχ : ∀ y, 0 ≤ χ y)
    (hint : IntegrableOn (fun y => w y * χ y) Y μ) (hsub : Y' ⊆ Y) :
    ∫ y in Y', w y * χ y ∂μ ≤ ∫ y in Y, w y * χ y ∂μ :=
  setIntegral_mono_set hint (Filter.Eventually.of_forall fun y => mul_nonneg (hw y) (hχ y))
    (Filter.Eventually.of_forall hsub)

/-- Corollary 5.3(a), perturbation step: changing the returns from `Y` to `Y'` changes the
functional by at most `∫_{Y' ∆ Y} w`. -/
theorem freeJ_symmDiff {Y Y' : Set α} {w χ : α → ℝ} (hY : MeasurableSet Y) (hY' : MeasurableSet Y')
    (hw : ∀ y, 0 ≤ w y) (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∀ y, χ y ≤ 1)
    (hwi : Integrable w μ) (hfm : AEStronglyMeasurable (fun y => w y * χ y) μ) :
    |∫ y in Y', w y * χ y ∂μ - ∫ y in Y, w y * χ y ∂μ| ≤ ∫ y in symmDiff Y' Y, w y ∂μ := by
  have hfi : Integrable (fun y => w y * χ y) μ :=
    hwi.mono hfm (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw y) (hχ0 y)),
        abs_of_nonneg (hw y)]
      exact mul_le_of_le_one_right (hw y) (hχ1 y))
  rw [← integral_indicator hY', ← integral_indicator hY, ← integral_indicator (hY'.symmDiff hY),
    ← integral_sub (hfi.indicator hY') (hfi.indicator hY)]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => abs_nonneg _) (hwi.indicator (hY'.symmDiff hY))
    (Filter.Eventually.of_forall fun y => ?_))
  have h1 := hw y; have h2 := hχ0 y; have h3 := hχ1 y
  have h4 : w y * χ y ≤ w y := mul_le_of_le_one_right h1 h3
  have h5 : 0 ≤ w y * χ y := mul_nonneg h1 h2
  by_cases a : y ∈ Y' <;> by_cases b : y ∈ Y <;>
    simp [Set.indicator, a, b, Set.mem_symmDiff, abs_of_nonneg h5, h1, h4]

/-- Corollary 5.3(a): with a `c`-sharp minimum and returns `Y'` in place of `Y`, any minimiser
of the perturbed functional is within `2 ∫_{Y' ∆ Y} w / c` of the true pose. -/
theorem errors_returns {X : Type*} [PseudoMetricSpace X] {B : Set X} {zs zt : X}
    {J J' : X → ℝ} {c η : ℝ} (hc : 0 < c) (hzs : zs ∈ B) (hJ0 : J zs = 0)
    (hsharp : ∀ z ∈ B, c * dist z zs ≤ J z) (hη : ∀ z ∈ B, |J' z - J z| ≤ η)
    (hzt : zt ∈ B) (hmin : ∀ z ∈ B, J' zt ≤ J' z) :
    dist zt zs ≤ 2 * η / c := by
  have := stability (τ := 0) hc hzs hJ0 hsharp hη hzt (fun z hz => by simpa using hmin z hz)
  simpa using this

/-- Theorem 7.6, integrated step: misfits built on two return sets `Y₁`, `Y₂` against the
same prediction `u` differ by at most `∫_{Y₁ ∆ Y₂} w`. -/
theorem misfit_symmDiff {Y₁ Y₂ : Set α} (h₁ : MeasurableSet Y₁) (h₂ : MeasurableSet Y₂)
    {w u : α → ℝ} (hw : ∀ y, 0 ≤ w y) (hwi : Integrable w μ)
    (hi₁ : Integrable (fun y => w y * |Y₁.indicator (fun _ => (1 : ℝ)) y - u y|) μ)
    (hi₂ : Integrable (fun y => w y * |Y₂.indicator (fun _ => (1 : ℝ)) y - u y|) μ) :
    |∫ y, w y * |Y₁.indicator (fun _ => (1 : ℝ)) y - u y| ∂μ
        - ∫ y, w y * |Y₂.indicator (fun _ => (1 : ℝ)) y - u y| ∂μ|
      ≤ ∫ y in symmDiff Y₁ Y₂, w y ∂μ := by
  rw [← integral_sub hi₁ hi₂, ← integral_indicator (h₁.symmDiff h₂)]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => abs_nonneg _) (hwi.indicator (h₁.symmDiff h₂))
    (Filter.Eventually.of_forall fun y => ?_))
  have key := abs_abs_sub_abs_le_abs_sub (Y₁.indicator (fun _ => (1 : ℝ)) y - u y)
    (Y₂.indicator (fun _ => (1 : ℝ)) y - u y)
  show |w y * _ - w y * _| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw y),
    show Y₁.indicator (fun _ => (1 : ℝ)) y - u y - (Y₂.indicator (fun _ => (1 : ℝ)) y - u y)
      = Y₁.indicator (fun _ => (1 : ℝ)) y - Y₂.indicator (fun _ => (1 : ℝ)) y by ring] at *
  have hm := mul_le_mul_of_nonneg_left key (hw y)
  refine hm.trans (le_of_eq ?_)
  by_cases a : y ∈ Y₁ <;> by_cases b : y ∈ Y₂ <;> simp [Set.indicator, Set.mem_symmDiff, a, b]

end UAV
