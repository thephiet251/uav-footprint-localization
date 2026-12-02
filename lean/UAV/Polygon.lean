import UAV.Imports

/-! Kernels of Section 6 (polygonal footprints). -/

open Finset

namespace UAV

/-- Corollary 6.1, affine step: along an edge the normal speed `-ν·V_ζ` is affine in the
arclength parameter, so it is nonnegative on the whole edge iff it is so at both ends. -/
theorem affine_nonneg_iff (α β : ℝ) :
    (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (1 - u) * α + u * β) ↔ 0 ≤ α ∧ 0 ≤ β := by
  constructor
  · intro h
    have h0 := h 0 ⟨le_refl _, zero_le_one⟩
    have h1 := h 1 ⟨zero_le_one, le_refl _⟩
    simp at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨ha, hb⟩ u ⟨hu0, hu1⟩
    have : 0 ≤ 1 - u := by linarith
    positivity

/-- Corollary 6.1, easy Farkas direction: if the vectors `v i` positively span `E`, a linear
functional that is nonnegative on all of them vanishes.  (In the paper `f = ⟨·, ζ⟩`-type
functionals built from the vertex data; the conclusion is that the dual cone is `{0}`.) -/
theorem eq_zero_of_posSpan {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} (s : Finset ι) (v : ι → E)
    (hspan : ∀ x : E, ∃ c : ι → ℝ, (∀ i ∈ s, 0 ≤ c i) ∧ x = ∑ i ∈ s, c i • v i)
    (f : E →ₗ[ℝ] ℝ) (hf : ∀ i ∈ s, 0 ≤ f (v i)) : f = 0 := by
  have hnn : ∀ x, 0 ≤ f x := by
    intro x
    obtain ⟨c, hc, rfl⟩ := hspan x
    rw [map_sum]
    exact sum_nonneg fun i hi => by rw [map_smul, smul_eq_mul]; exact mul_nonneg (hc i hi) (hf i hi)
  ext x
  have h1 := hnn x
  have h2 := hnn (-x)
  rw [map_neg] at h2
  simp only [LinearMap.zero_apply]
  linarith

end UAV
