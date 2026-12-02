import UAV.Shadow

/-! Lemma 2.3, first equality `I_p = ⋃_j π_p(P_j)`: the shadow of a prism is the central
projection from the UAV of its horizontal slices, and higher slices have larger images. -/

open Set

namespace UAV

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Central projection (2.?) from `(p,h)` onto the ground of the point `(q,z)`. -/
noncomputable def proj (h : ℝ) (p q : E) (z : ℝ) : E := p + (h / (h - z)) • (q - p)

/-- Lemma 2.3, first equality, for one prism `K × [0,H]`: a ground point is in the
footprint or obstructed iff it is the central projection of a point of the prism. -/
theorem invisible_iff_proj (K : Set E) {H h : ℝ} (hH : 0 ≤ H) (hh : H < h) (p x : E) :
    (x ∈ K ∨ Obstructs K H h p x) ↔ ∃ q ∈ K, ∃ z ∈ Icc 0 H, x = proj h p q z := by
  have h0 : 0 < h := lt_of_le_of_lt hH hh
  constructor
  · rintro (hx | ⟨τ, ⟨hτ0, hτ1⟩, hq, hτH⟩)
    · exact ⟨x, hx, 0, ⟨le_rfl, hH⟩, by simp [proj, div_self h0.ne']⟩
    · refine ⟨p + τ • (x - p), hq, h * (1 - τ), ⟨by nlinarith, hτH⟩, ?_⟩
      have hden : h - h * (1 - τ) = h * τ := by ring
      simp only [proj, hden, add_sub_cancel_left, smul_smul]
      rw [show h / (h * τ) * τ = 1 by field_simp, one_smul, add_sub_cancel]
  · rintro ⟨q, hq, z, ⟨hz0, hzH⟩, rfl⟩
    have hzh : z < h := lt_of_le_of_lt hzH hh
    have hhz : 0 < h - z := sub_pos.mpr hzh
    rcases hz0.lt_or_eq with hz | rfl
    · right
      refine ⟨(h - z) / h, ⟨div_pos hhz h0, (div_lt_one h0).mpr (by linarith)⟩, ?_, ?_⟩
      · simp only [proj, add_sub_cancel_left, smul_smul]
        rw [show (h - z) / h * (h / (h - z)) = 1 by field_simp, one_smul, add_sub_cancel]
        exact hq
      · rw [show h * (1 - (h - z) / h) = z by field_simp; ring]; exact hzH
    · left
      simpa [proj, div_self h0.ne'] using hq

/-- The projection ratio `h/(h-z)` increases with the height `z` of the slice, from `1` on
the ground to `λ = h/(h-H)` on the roof. -/
theorem proj_ratio_strictMonoOn {h : ℝ} (hh : 0 < h) :
    StrictMonoOn (fun z : ℝ => h / (h - z)) (Ico 0 h) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  have h1 : 0 < h - z₁ := sub_pos.mpr hz₁.2
  have h2 : 0 < h - z₂ := sub_pos.mpr hz₂.2
  exact div_lt_div_of_pos_left hh h2 (by linarith)

theorem proj_ratio_zero {h : ℝ} (hh : 0 < h) : h / (h - 0) = 1 := by
  rw [sub_zero, div_self hh.ne']

/-- Higher slices have larger images, farther from `p`: the image of the slice at height `z`
is the homothetic copy of ratio `h/(h-z)`, so distances from `p` scale by that ratio. -/
theorem norm_proj_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h z : ℝ} (hh : 0 < h) (hz : z < h) (p q : F) :
    ‖proj h p q z - p‖ = h / (h - z) * ‖q - p‖ := by
  have : 0 < h - z := sub_pos.mpr hz
  simp only [proj, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  rw [abs_of_nonneg (div_nonneg hh.le this.le)]

end UAV
