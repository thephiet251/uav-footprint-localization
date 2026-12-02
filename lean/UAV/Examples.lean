import UAV.Imports
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Examples 6.2 (plaza) and 6.3 (canyon). -/

open Set intervalIntegral

namespace UAV

/-- Example 6.2: `∫_{-a}^a |b - s γ| ds ≥ max (2a|b|, a²|γ|)`. -/
theorem plaza_bound {a : ℝ} (ha : 0 < a) (b γ : ℝ) :
    max (2 * a * |b|) (a ^ 2 * |γ|) ≤ ∫ s in (-a)..a, |b - s * γ| := by
  have hc : ∀ c : ℝ, Continuous fun s : ℝ => |b + c * s * γ| := fun c => by fun_prop
  have hint : ∀ c u v : ℝ, IntervalIntegrable (fun s : ℝ => |b + c * s * γ|) MeasureTheory.volume u v :=
    fun c u v => (hc c).intervalIntegrable u v
  have e1 : (fun s : ℝ => |b - s * γ|) = fun s => |b + (-1) * s * γ| := by
    funext s; ring_nf
  apply max_le
  · -- the integral of the affine function itself is `2ab`
    have hlin : (∫ s in (-a)..a, (b - s * γ)) = 2 * a * b := by
      have hs : (∫ s in (-a)..a, (b - s * γ)) = (∫ _s in (-a)..a, b) - ∫ s in (-a)..a, s * γ :=
        integral_sub intervalIntegrable_const
          ((by fun_prop : Continuous fun s : ℝ => s * γ).intervalIntegrable _ _)
      rw [hs, integral_const, integral_mul_const, integral_id, smul_eq_mul]
      ring
    have := abs_integral_le_integral_abs (f := fun s : ℝ => b - s * γ) (μ := MeasureTheory.volume)
      (by linarith : -a ≤ a)
    rw [hlin, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * a)] at this
    exact this
  · -- fold `[-a,0]` onto `[0,a]`
    have hsplit := integral_add_adjacent_intervals (hint (-1) (-a) 0) (hint (-1) 0 a)
    have hneg : (∫ s in (-a)..0, |b + (-1) * s * γ|) = ∫ s in (0 : ℝ)..a, |b + 1 * s * γ| := by
      have := integral_comp_neg (a := -a) (b := 0) (fun s : ℝ => |b + 1 * s * γ|)
      simp only [neg_zero, neg_neg] at this
      rw [← this]; congr 1; funext s; ring_nf
    rw [e1, ← hsplit, hneg, ← integral_add (hint 1 0 a) (hint (-1) 0 a)]
    have hpt : ∀ s ∈ Icc (0 : ℝ) a, 2 * s * |γ| ≤ |b + 1 * s * γ| + |b + (-1) * s * γ| := by
      intro s hs
      rcases le_total 0 γ with hg | hg
      · rw [abs_of_nonneg hg]
        have h1 := le_abs_self (b + 1 * s * γ)
        have h2 := neg_abs_le (b + (-1) * s * γ)
        linarith
      · rw [abs_of_nonpos hg]
        have h1 := neg_abs_le (b + 1 * s * γ)
        have h2 := le_abs_self (b + (-1) * s * γ)
        linarith
    have hmono := integral_mono_on (f := fun s : ℝ => 2 * s * |γ|)
      (g := fun s : ℝ => |b + 1 * s * γ| + |b + (-1) * s * γ|) ha.le
      ((by fun_prop : Continuous fun s : ℝ => 2 * s * |γ|).intervalIntegrable 0 a)
      ((hint 1 0 a).add (hint (-1) 0 a)) hpt
    have hval : (∫ s in (0 : ℝ)..a, 2 * s * |γ|) = a ^ 2 * |γ| := by
      have : (fun s : ℝ => 2 * s * |γ|) = fun s => s * (2 * |γ|) := by funext s; ring
      rw [this, integral_mul_const, integral_id]; ring
    linarith

/-- Example 6.2, consequence: summing the two pairs of walls,
`σ ≥ h⁻² max (2a|δp|, 2a²|δφ|)` with `|δp| ≤ |δp₁| + |δp₂|`. -/
theorem plaza_sigma {a h : ℝ} (ha : 0 < a) (hh : 0 < h) (p₁ p₂ φ : ℝ) :
    max (2 * a * (|p₁| + |p₂|)) (2 * a ^ 2 * |φ|) / h ^ 2 ≤
      ((∫ s in (-a)..a, |p₁ - s * φ|) + ∫ s in (-a)..a, |p₂ - s * φ|) / h ^ 2 := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 := plaza_bound ha p₁ φ
  have h2 := plaza_bound ha p₂ φ
  apply max_le
  · have := le_max_left (2 * a * |p₁|) (a ^ 2 * |φ|)
    have := le_max_left (2 * a * |p₂|) (a ^ 2 * |φ|)
    linarith
  · have := le_max_right (2 * a * |p₁|) (a ^ 2 * |φ|)
    have := le_max_right (2 * a * |p₂|) (a ^ 2 * |φ|)
    linarith

/-- Example 6.3 (canyon), first claim: the normals `(0, 1)` and `(0, -1)` do not positively
span `ℝ²`: no nonnegative combination equals `(1, 0)`. -/
theorem canyon_not_span (c₁ c₂ : ℝ) :
    (c₁ • ((0 : ℝ), (1 : ℝ)) + c₂ • ((0 : ℝ), (-1 : ℝ))) ≠ ((1 : ℝ), (0 : ℝ)) := by
  intro h
  have := congrArg Prod.fst h
  simp at this

/-- Example 6.3, second claim: translation along the street keeps the street, so
observed ground in the street never enters a footprint disjoint from it. -/
theorem canyon_translate {b t : ℝ} {K : Set (ℝ × ℝ)}
    (hK : ∀ x ∈ K, b ≤ |x.2|) {x : ℝ × ℝ} (hx : |x.2| < b) :
    x + (t, 0) ∉ K := by
  intro hm
  have := hK _ hm
  simp only [Prod.snd_add, add_zero] at this
  linarith

end UAV
