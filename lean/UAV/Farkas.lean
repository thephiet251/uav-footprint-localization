import UAV.Polygon
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.Convex.Cone.Closure
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-! Hard direction of Farkas' lemma used in Corollary 6.1, without closedness of
finitely generated cones: in finite dimension a pointed cone that is not the whole space
has a nonzero nonnegative functional. -/

open Set

namespace UAV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_dual_ne_zero (C : PointedCone ℝ E) (hC : (C : Set E) ≠ univ) :
    ∃ f : E →L[ℝ] ℝ, f ≠ 0 ∧ ∀ x ∈ C, 0 ≤ f x := by
  by_cases hcl : closure (C : Set E) = univ
  · exfalso
    apply hC
    have hconv : Convex ℝ (C : Set E) := C.convex
    have hint : (interior (C : Set E)).Nonempty := by
      rw [hconv.interior_nonempty_iff_affineSpan_eq_top]
      by_contra hA
      have hsub : closure (C : Set E) ⊆ affineSpan ℝ (C : Set E) :=
        closure_minimal (subset_affineSpan ℝ _)
          (AffineSubspace.closed_of_finiteDimensional _)
      rw [hcl] at hsub
      apply hA
      rw [eq_top_iff]
      intro x _
      exact hsub (mem_univ x)
    have := hconv.interior_closure_eq_interior_of_nonempty_interior hint
    rw [hcl, interior_univ] at this
    exact eq_univ_of_univ_subset (this.symm ▸ interior_subset)
  · obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ ∉ closure (C : Set E) := by
      by_contra h; push_neg at h; exact hcl (eq_univ_of_forall h)
    let K : ProperCone ℝ E :=
      { toSubmodule := C.closure
        isClosed' := by
          change IsClosed (C.closure : Set E); rw [PointedCone.coe_closure]
          exact isClosed_closure }
    have hK : (K : Set E) = closure (C : Set E) := PointedCone.coe_closure C
    obtain ⟨f, hf, hfx⟩ := K.hyperplane_separation_point (x₀ := x₀) (by
      rw [← SetLike.mem_coe, hK]; exact hx₀)
    refine ⟨f, fun h => by rw [h] at hfx; simp at hfx, fun x hx => hf x ?_⟩
    rw [← SetLike.mem_coe, hK]; exact subset_closure hx

/-- Farkas' lemma in the form of Corollary 6.1: finitely many vectors positively span `E`
iff no nonzero functional is nonnegative on all of them. -/
theorem posSpan_iff {ι : Type*} (s : Finset ι) (v : ι → E) :
    (∀ x : E, ∃ c : ι → ℝ, (∀ i ∈ s, 0 ≤ c i) ∧ x = ∑ i ∈ s, c i • v i) ↔
      ∀ f : E →L[ℝ] ℝ, (∀ i ∈ s, 0 ≤ f (v i)) → f = 0 := by
  constructor
  · intro hspan f hf
    have := eq_zero_of_posSpan s v hspan (f : E →ₗ[ℝ] ℝ) hf
    ext x; exact LinearMap.congr_fun this x
  · intro hdual x
    let C : PointedCone ℝ E := Submodule.span {c : ℝ // 0 ≤ c} (v '' s)
    have hCu : (C : Set E) = univ := by
      by_contra hne
      obtain ⟨f, hf0, hf⟩ := exists_dual_ne_zero C hne
      exact hf0 (hdual f fun i hi => hf _ (Submodule.subset_span ⟨i, hi, rfl⟩))
    have hx : x ∈ C := by rw [← SetLike.mem_coe, hCu]; trivial
    obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination _).mp hx
    have hl' : l.support ⊆ s := by
      rw [Finsupp.mem_supported] at hl; exact_mod_cast hl
    refine ⟨fun i => (l i : ℝ), fun i _ => (l i).2, ?_⟩
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset l hl' _ (by simp)]
    rfl

end UAV
