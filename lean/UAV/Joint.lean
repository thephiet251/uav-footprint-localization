import UAV.PolygonSharp
import UAV.Sharp

/-! Corollary 7.5: sharpness of the two-sided misfit reduces to a rank condition, and the
bias bound for unmapped occluders that follows it. -/

open Set Finset

namespace UAV

theorem integral_abs_affine_eq_zero_iff {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1))
    (hpos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < w u) (α β : ℝ) :
    (∫ u in (0 : ℝ)..1, w u * |(1 - u) * α + u * β|) = 0 ↔ α = 0 ∧ β = 0 := by
  set f := fun u => w u * |(1 - u) * α + u * β| with hf
  have hfc : ContinuousOn f (Icc 0 1) := hw.mul (Continuous.continuousOn (by fun_prop))
  have hnn : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ f u := fun u hu =>
    mul_nonneg (hpos u hu).le (abs_nonneg _)
  constructor
  · intro h0
    by_contra hc
    have : ∃ c ∈ Icc (0 : ℝ) 1, 0 < f c := by
      rcases not_and_or.mp hc with ha | hb
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, mul_pos (hpos 0 ⟨le_rfl, zero_le_one⟩) (by simpa using ha)⟩
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, mul_pos (hpos 1 ⟨zero_le_one, le_rfl⟩) (by simpa using hb)⟩
    have := intervalIntegral.integral_pos zero_lt_one hfc
      (fun x hx => hnn x ⟨hx.1.le, hx.2⟩) this
    linarith
  · rintro ⟨rfl, rfl⟩
    simp [hf]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Corollary 7.5: with leading term `∑_k ∫_0^1 w_k |(1-u) A_k ξ + u B_k ξ|`, where `A_k`,
`B_k` are the values of `ν_E · W_{ζ,η}` at the endpoints of the `k`-th segment of `Σ`
(`ξ = (ζ, η)`), the term is positive off the origin iff the endpoint map is injective,
i.e. has full rank `3 + m`. -/
theorem joint_sharp_iff {ι : Type*} (s : Finset ι) (w : ι → ℝ → ℝ) (A B : ι → V →ₗ[ℝ] ℝ)
    (hw : ∀ k ∈ s, ContinuousOn (w k) (Icc 0 1)) (hpos : ∀ k ∈ s, ∀ u ∈ Icc (0 : ℝ) 1, 0 < w k u) :
    (∀ ξ : V, ξ ≠ 0 → 0 < ∑ k ∈ s, ∫ u in (0 : ℝ)..1, w k u * |(1 - u) * A k ξ + u * B k ξ|) ↔
      ∀ ξ : V, (∀ k ∈ s, A k ξ = 0 ∧ B k ξ = 0) → ξ = 0 := by
  have hterm : ∀ k ∈ s, ∀ ξ : V,
      0 ≤ ∫ u in (0 : ℝ)..1, w k u * |(1 - u) * A k ξ + u * B k ξ| :=
    fun k hk ξ => intervalIntegral.integral_nonneg zero_le_one fun u hu =>
      mul_nonneg (hpos k hk u hu).le (abs_nonneg _)
  have hzero : ∀ ξ : V,
      (∑ k ∈ s, ∫ u in (0 : ℝ)..1, w k u * |(1 - u) * A k ξ + u * B k ξ|) = 0 ↔
        ∀ k ∈ s, A k ξ = 0 ∧ B k ξ = 0 := fun ξ => by
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun k hk => hterm k hk ξ)]
    exact forall₂_congr fun k hk => integral_abs_affine_eq_zero_iff (hw k hk) (hpos k hk) _ _
  constructor
  · intro h ξ hξ
    by_contra hne
    have := h ξ hne
    rw [(hzero ξ).mpr hξ] at this
    exact lt_irrefl _ this
  · intro h ξ hne
    rcases (Finset.sum_nonneg fun k hk => hterm k hk ξ).lt_or_eq with hl | he
    · exact hl
    · exact absurd (h ξ ((hzero ξ).mp he.symm)) hne

/-- The pointwise inequality behind the bias bound after Corollary 7.5: for indicator values
`a = 1_Y`, `b = 1_{Y^id}` with `Y ⊆ Y^id`, and any `u`, `||a - u| - |b - u|| ≤ b - a`. -/
theorem bias_pointwise {a b u : ℝ} (hab : a ≤ b) : |(|a - u| - |b - u|)| ≤ b - a := by
  have := abs_abs_sub_abs_le_abs_sub (a - u) (b - u)
  have h : |a - u - (b - u)| = b - a := by
    rw [show a - u - (b - u) = -(b - a) by ring, abs_neg, abs_of_nonneg (by linarith)]
  linarith

/-- Theorem 7.6, pointwise step: `||a - u| - |b - u|| ≤ |a - b|`, applied with `a = 1_{Ỹ}`,
`b = 1_{Y^id}`, so that the misfits differ by at most `∫_{Ỹ ∆ Y^id} w`. -/
theorem misfit_pointwise (a b u : ℝ) : |(|a - u| - |b - u|)| ≤ |a - b| := by
  have := abs_abs_sub_abs_le_abs_sub (a - u) (b - u)
  rwa [show a - u - (b - u) = a - b by ring] at this

/-- Theorem 7.6: with a `c`-sharp minimum of the ideal misfit and a perturbed misfit within
`ε` of it, every `τ`-minimiser is within `(2ε + τ)/c` (any pseudometric on pose × heights). -/
theorem joint_stability {X : Type*} [PseudoMetricSpace X] {B : Set X} {zs zt : X}
    {Φ Φ' : X → ℝ} {c ε τ : ℝ} (hc : 0 < c) (hzs : zs ∈ B) (hΦ0 : Φ zs = 0)
    (hsharp : ∀ z ∈ B, c * dist z zs ≤ Φ z) (hε : ∀ z ∈ B, |Φ' z - Φ z| ≤ ε)
    (hzt : zt ∈ B) (hmin : ∀ z ∈ B, Φ' zt ≤ Φ' z + τ) :
    dist zt zs ≤ (2 * ε + τ) / c :=
  stability hc hzs hΦ0 hsharp hε hzt hmin

end UAV
