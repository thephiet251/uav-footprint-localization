import UAV.Imports

/-!
# Section 5: sharp minima and stability

Formal counterparts of Theorem 5.1, Theorem 5.2 and Proposition 5.4.
The first-order expansion of Theorem 4.4 enters as a hypothesis (`Expansion`), so these
results hold for any functional with such an expansion.
-/

open Set Metric

namespace UAV

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `J ζ = σ ζ + o(‖ζ‖)` as `ζ → 0`, written out with `ε` and `r`. -/
def Expansion (J σ : V → ℝ) : Prop :=
  ∀ ε > 0, ∃ r > 0, ∀ ζ : V, ‖ζ‖ ≤ r → |J ζ - σ ζ| ≤ ε * ‖ζ‖

/-- Positive homogeneity. -/
def PosHom (σ : V → ℝ) : Prop :=
  ∀ (c : ℝ) (ζ : V), 0 ≤ c → σ (c • ζ) = c * σ ζ

lemma PosHom.map_zero {σ : V → ℝ} (h : PosHom σ) : σ 0 = 0 := by
  simpa using h 0 0 le_rfl

lemma Expansion.map_zero {J σ : V → ℝ} (hexp : Expansion J σ) (hσ : PosHom σ) : J 0 = 0 := by
  obtain ⟨r, hr0, hr⟩ := hexp 1 one_pos
  have := hr 0 (by simp [hr0.le])
  simp only [norm_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at this
  rw [this, hσ.map_zero]

lemma PosHom.eq_norm_mul {σ : V → ℝ} (h : PosHom σ) (ζ : V) (hζ : ζ ≠ 0) :
    σ ζ = ‖ζ‖ * σ (‖ζ‖⁻¹ • ζ) := by
  have hn : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  rw [← h _ _ hn.le, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]

variable [FiniteDimensional ℝ V]

/-- Every constant below the values of `σ` on the unit sphere is a local sharpness
constant (the last sentence of Theorem 5.1). -/
theorem sharp_of_gt {J σ : V → ℝ} (hσc : Continuous σ) (hσ : PosHom σ)
    (hexp : Expansion J σ) {c : ℝ} (hc : ∀ u : V, ‖u‖ = 1 → c < σ u) :
    ∃ r > 0, ∀ ζ : V, ‖ζ‖ ≤ r → c * ‖ζ‖ ≤ J ζ := by
  by_cases hS : (sphere (0 : V) 1).Nonempty
  · obtain ⟨u₀, hu₀, hmin⟩ :=
      (isCompact_sphere (0 : V) 1).exists_isMinOn hS hσc.continuousOn
    have hgap : 0 < σ u₀ - c := by
      have := hc u₀ (by simpa using hu₀); linarith
    obtain ⟨r, hr, hJ⟩ := hexp (σ u₀ - c) hgap
    refine ⟨r, hr, fun ζ hζ => ?_⟩
    rcases eq_or_ne ζ 0 with rfl | hζ0
    · simp [hexp.map_zero hσ]
    · have hn : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
      have hu : ‖ζ‖⁻¹ • ζ ∈ sphere (0 : V) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hn.ne']
      have hlow : σ u₀ ≤ σ (‖ζ‖⁻¹ • ζ) := hmin hu
      have h1 := hJ ζ hζ
      rw [hσ.eq_norm_mul ζ hζ0] at h1
      have := neg_abs_le (J ζ - ‖ζ‖ * σ (‖ζ‖⁻¹ • ζ))
      nlinarith
  · refine ⟨1, one_pos, fun ζ _ => ?_⟩
    rcases eq_or_ne ζ 0 with rfl | hζ0
    · simp [hexp.map_zero hσ]
    · exact absurd ⟨‖ζ‖⁻¹ • ζ, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hζ0)]⟩ hS

/-- Theorem 5.1, (i) ⇔ (ii): the true pose is a local sharp minimum iff the leading term
`σ` of the expansion is positive in every nonzero direction. -/
theorem sharp_iff {J σ : V → ℝ} (hσc : Continuous σ) (hσ : PosHom σ)
    (hexp : Expansion J σ) :
    (∃ c > 0, ∃ r > 0, ∀ ζ : V, ‖ζ‖ ≤ r → c * ‖ζ‖ ≤ J ζ) ↔ ∀ ζ : V, ζ ≠ 0 → 0 < σ ζ := by
  constructor
  · rintro ⟨c, hc, r, hr, hJ⟩ ζ₀ hζ₀
    by_contra hneg
    push_neg at hneg
    obtain ⟨r', hr', hJ'⟩ := hexp (c / 2) (by positivity)
    have hn : 0 < ‖ζ₀‖ := norm_pos_iff.mpr hζ₀
    set t := min r r' / ‖ζ₀‖ with ht
    have ht0 : 0 < t := div_pos (lt_min hr hr') hn
    have hnorm : ‖t • ζ₀‖ = min r r' := by
      rw [norm_smul, Real.norm_of_nonneg ht0.le, ht, div_mul_cancel₀ _ hn.ne']
    have h1 := hJ (t • ζ₀) (by rw [hnorm]; exact min_le_left _ _)
    have h2 := hJ' (t • ζ₀) (by rw [hnorm]; exact min_le_right _ _)
    rw [hσ t ζ₀ ht0.le, hnorm] at h2
    rw [hnorm] at h1
    have hm : 0 < min r r' := lt_min hr hr'
    have := le_abs_self (J (t • ζ₀) - t * σ ζ₀)
    nlinarith
  · intro hpos
    by_cases hS : (sphere (0 : V) 1).Nonempty
    · obtain ⟨u₀, hu₀, hmin⟩ :=
        (isCompact_sphere (0 : V) 1).exists_isMinOn hS hσc.continuousOn
      have hu₀0 : u₀ ≠ 0 := by
        intro h; simp [h] at hu₀
      have hc0 : 0 < σ u₀ := hpos u₀ hu₀0
      obtain ⟨r, hr, hJ⟩ := sharp_of_gt hσc hσ hexp (c := σ u₀ / 2)
        (fun u hu => lt_of_lt_of_le (by linarith) (hmin (by simpa using hu)))
      exact ⟨σ u₀ / 2, by positivity, r, hr, hJ⟩
    · obtain ⟨r, hr, hJ⟩ := sharp_of_gt hσc hσ hexp (c := 1)
        (fun u hu => absurd ⟨u, by simpa using hu⟩ hS)
      exact ⟨1, one_pos, r, hr, hJ⟩

/-- Proposition 5.4: a perturbation `g` whose first-order term `g'` keeps `σ + g'` positive
leaves the true pose a strict local minimiser. -/
theorem strict_min_of_perturbation {J g σ g' : V → ℝ} (hσc : Continuous σ) (hgc : Continuous g')
    (hσ : PosHom σ) (hg : PosHom g') (hexpJ : Expansion J σ)
    (hexpg : Expansion (fun ζ => g ζ - g 0) g') (hpos : ∀ ζ : V, ζ ≠ 0 → 0 < σ ζ + g' ζ) :
    ∃ r > 0, ∀ ζ : V, ζ ≠ 0 → ‖ζ‖ ≤ r → J 0 + g 0 < J ζ + g ζ := by
  have hφ : PosHom (fun ζ => σ ζ + g' ζ) := fun c ζ hc => by
    simp only [hσ c ζ hc, hg c ζ hc]; ring
  have hexp : Expansion (fun ζ => J ζ + g ζ - g 0) (fun ζ => σ ζ + g' ζ) := by
    intro ε hε
    obtain ⟨r₁, hr₁, h₁⟩ := hexpJ (ε / 2) (by positivity)
    obtain ⟨r₂, hr₂, h₂⟩ := hexpg (ε / 2) (by positivity)
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun ζ hζ => ?_⟩
    have a := h₁ ζ (hζ.trans (min_le_left _ _))
    have b := h₂ ζ (hζ.trans (min_le_right _ _))
    calc |J ζ + g ζ - g 0 - (σ ζ + g' ζ)| = |(J ζ - σ ζ) + (g ζ - g 0 - g' ζ)| := by ring_nf
      _ ≤ |J ζ - σ ζ| + |g ζ - g 0 - g' ζ| := abs_add_le _ _
      _ ≤ ε / 2 * ‖ζ‖ + ε / 2 * ‖ζ‖ := add_le_add a b
      _ = ε * ‖ζ‖ := by ring
  obtain ⟨c, hc, r, hr, hF⟩ :=
    (sharp_iff (hσc.add hgc) hφ hexp).mpr hpos
  refine ⟨r, hr, fun ζ hζ hζr => ?_⟩
  have := hF ζ hζr
  have hn : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  have hJ0 := hexpJ.map_zero hσ
  have : 0 < c * ‖ζ‖ := mul_pos hc hn
  linarith

/-- Proposition 5.4, Lipschitz variant. -/
theorem strict_min_of_lipschitz {J g : V → ℝ} {c L r : ℝ} (hLc : L < c)
    (hJ0 : J 0 = 0) (hJ : ∀ ζ : V, ‖ζ‖ ≤ r → c * ‖ζ‖ ≤ J ζ)
    (hg : ∀ ζ : V, ‖ζ‖ ≤ r → |g ζ - g 0| ≤ L * ‖ζ‖) :
    ∀ ζ : V, ζ ≠ 0 → ‖ζ‖ ≤ r → J 0 + g 0 < J ζ + g ζ := by
  intro ζ hζ hr
  have hn : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  have h1 := hJ ζ hr
  have h2 := neg_abs_le (g ζ - g 0)
  have h3 := hg ζ hr
  nlinarith

end UAV

namespace UAV

/-- Theorem 5.2 (stability): sharpness turns a uniform perturbation of size `η` and a
`τ`-approximate minimiser into a localisation error at most `(2η + τ)/c`. -/
theorem stability {X : Type*} [PseudoMetricSpace X] {B : Set X} {zs zt : X}
    {J Jt : X → ℝ} {c η τ : ℝ} (hc : 0 < c) (hzs : zs ∈ B) (hJ0 : J zs = 0)
    (hsharp : ∀ z ∈ B, c * dist z zs ≤ J z) (hη : ∀ z ∈ B, |Jt z - J z| ≤ η)
    (hzt : zt ∈ B) (hmin : ∀ z ∈ B, Jt zt ≤ Jt z + τ) :
    dist zt zs ≤ (2 * η + τ) / c := by
  rw [le_div_iff₀ hc]
  have h1 := hsharp zt hzt
  have h2 := hη zt hzt
  have h3 := hη zs hzs
  have h4 := hmin zs hzs
  have := neg_abs_le (Jt zt - J zt)
  have := le_abs_self (Jt zs - J zs)
  nlinarith

end UAV
