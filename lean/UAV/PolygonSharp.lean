import UAV.Farkas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Corollary 6.1 assembled: for polygonal contact sets the leading term is
`σ(ζ) = ∑_k ∫_0^1 w_k(u) ((1-u) ⟪g_k^-, ζ⟫ + u ⟪g_k^+, ζ⟫)_- du` with continuous positive
weights (arclength times `ŵ`), and the pose is sharp iff the `g_k^±` positively span. -/

open Set Finset

namespace UAV

/-- The weighted negative part of an affine function on `[0,1]` has zero integral iff the
function is nonnegative at both ends. -/
theorem integral_negPart_affine_eq_zero_iff {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1))
    (hpos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < w u) (α β : ℝ) :
    (∫ u in (0 : ℝ)..1, w u * max (-((1 - u) * α + u * β)) 0) = 0 ↔ 0 ≤ α ∧ 0 ≤ β := by
  set f := fun u => w u * max (-((1 - u) * α + u * β)) 0 with hf
  have hfc : ContinuousOn f (Icc 0 1) :=
    hw.mul (Continuous.continuousOn (by fun_prop))
  have hnn : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ f u := fun u hu =>
    mul_nonneg (hpos u hu).le (le_max_right _ _)
  constructor
  · intro h0
    by_contra hc
    have : ∃ c ∈ Icc (0 : ℝ) 1, 0 < f c := by
      rcases not_and_or.mp hc with ha | hb
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, mul_pos (hpos 0 ⟨le_rfl, zero_le_one⟩) ?_⟩
        push_neg at ha; simp; linarith
      · refine ⟨1, ⟨zero_le_one, le_rfl⟩, mul_pos (hpos 1 ⟨zero_le_one, le_rfl⟩) ?_⟩
        push_neg at hb; simp; linarith
    have := intervalIntegral.integral_pos zero_lt_one hfc
      (fun x hx => hnn x ⟨hx.1.le, hx.2⟩) this
    linarith
  · rintro hab
    have hz : ∀ u ∈ uIcc (0 : ℝ) 1, f u = 0 := by
      intro u hu
      rw [Set.uIcc_of_le zero_le_one] at hu
      have := (affine_nonneg_iff α β).mpr hab u hu
      simp only [hf, max_eq_right (by linarith : -((1 - u) * α + u * β) ≤ 0), mul_zero]
    rw [intervalIntegral.integral_congr hz]; simp

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The leading term of Corollary 6.1. -/
noncomputable def sigmaPoly {ι : Type*} (s : Finset ι) (w : ι → ℝ → ℝ) (gm gp : ι → V)
    (ζ : V) : ℝ :=
  ∑ k ∈ s, ∫ u in (0 : ℝ)..1,
    w k u * max (-((1 - u) * inner ℝ (gm k) ζ + u * inner ℝ (gp k) ζ)) 0

/-- Corollary 6.1: `σ > 0` off the origin iff the endpoint vectors positively span. -/
theorem sharp_iff_posSpan {ι : Type*} (s : Finset ι) (w : ι → ℝ → ℝ) (gm gp : ι → V)
    (hw : ∀ k ∈ s, ContinuousOn (w k) (Icc 0 1)) (hpos : ∀ k ∈ s, ∀ u ∈ Icc (0 : ℝ) 1, 0 < w k u) :
    (∀ ζ : V, ζ ≠ 0 → 0 < sigmaPoly s w gm gp ζ) ↔
      ∀ x : V, ∃ c : ι ⊕ ι → ℝ, (∀ i ∈ s.disjSum s, 0 ≤ c i) ∧
        x = ∑ i ∈ s.disjSum s, c i • Sum.elim gm gp i := by
  -- each summand is nonnegative
  have hterm_nn : ∀ k ∈ s, ∀ ζ : V, 0 ≤ ∫ u in (0 : ℝ)..1,
      w k u * max (-((1 - u) * inner ℝ (gm k) ζ + u * inner ℝ (gp k) ζ)) 0 :=
    fun k hk ζ => intervalIntegral.integral_nonneg zero_le_one fun u hu =>
      mul_nonneg (hpos k hk u hu).le (le_max_right _ _)
  -- σ ζ = 0 iff all endpoint inner products are nonnegative
  have hzero : ∀ ζ : V, sigmaPoly s w gm gp ζ = 0 ↔
      ∀ k ∈ s, 0 ≤ inner ℝ (gm k) ζ ∧ 0 ≤ inner ℝ (gp k) ζ := by
    intro ζ
    rw [sigmaPoly, Finset.sum_eq_zero_iff_of_nonneg (fun k hk => hterm_nn k hk ζ)]
    exact forall₂_congr fun k hk => integral_negPart_affine_eq_zero_iff (hw k hk) (hpos k hk) _ _
  have hσnn : ∀ ζ, 0 ≤ sigmaPoly s w gm gp ζ := fun ζ =>
    Finset.sum_nonneg fun k hk => hterm_nn k hk ζ
  rw [posSpan_iff]
  constructor
  · intro hsh f hf
    set y := (InnerProductSpace.toDual ℝ V).symm f
    have hfy : ∀ x, f x = inner ℝ y x := fun x => by
      rw [InnerProductSpace.toDual_symm_apply]
    by_contra hf0
    have hy : y ≠ 0 := by
      intro h; apply hf0; ext x; rw [hfy, h, inner_zero_left]; rfl
    have := hsh y hy
    have h0 : sigmaPoly s w gm gp y = 0 := by
      rw [hzero]
      intro k hk
      have h1 := hf (Sum.inl k) (Finset.inl_mem_disjSum.mpr hk)
      have h2 := hf (Sum.inr k) (Finset.inr_mem_disjSum.mpr hk)
      simp only [Sum.elim_inl, Sum.elim_inr, hfy] at h1 h2
      exact ⟨by rwa [real_inner_comm], by rwa [real_inner_comm]⟩
    linarith
  · intro hd ζ hζ
    rcases (hσnn ζ).lt_or_eq with h | h
    · exact h
    · exfalso
      have hall := (hzero ζ).mp h.symm
      have := hd (innerSL ℝ ζ) (by
        intro i hi
        rcases i with k | k
        · have hk := Finset.inl_mem_disjSum.mp hi
          simp only [Sum.elim_inl, innerSL_apply_apply]
          rw [real_inner_comm]; exact (hall k hk).1
        · have hk := Finset.inr_mem_disjSum.mp hi
          simp only [Sum.elim_inr, innerSL_apply_apply]
          rw [real_inner_comm]; exact (hall k hk).2)
      apply hζ
      have h2 := congrArg (fun f : V →L[ℝ] ℝ => f ζ) this
      simp only [innerSL_apply_apply, zero_apply] at h2
      exact inner_self_eq_zero.mp h2

end UAV
