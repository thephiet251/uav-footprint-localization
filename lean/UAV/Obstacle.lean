import UAV.Shadow

/-!
# Section 7.1–7.2: the visibility obstacle function and the faces of a shadow polygon

Formal counterparts of Lemma 7.1 (pointwise core and monotonicity) and of the face
computation in the proof of Lemma 7.3.
-/

open Set
open scoped Pointwise

namespace UAV

/-! ### Lemma 7.3: faces of `⋃_{t ∈ [1,λ]} t • L` -/

section Faces

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (u : E →ₗ[ℝ] ℝ) {L : Set E} {M lam : ℝ}

/-- The set `⋃_{t ∈ [1,λ]} t • L`, equal to `conv (L ∪ λ L)` for convex `L`. -/
def shadowSet (L : Set E) (lam : ℝ) : Set E := ⋃ t ∈ Icc (1 : ℝ) lam, t • L

/-- The face of `L` in the direction `u`, when `M` is the maximum of `u` on `L`. -/
def face (L : Set E) (M : ℝ) : Set E := {l | l ∈ L ∧ u l = M}

lemma mem_shadowSet {x : E} :
    x ∈ shadowSet L lam ↔ ∃ t ∈ Icc (1 : ℝ) lam, ∃ l ∈ L, t • l = x := by
  simp [shadowSet, mem_smul_set]

/-- Case `h_L(u) > 0` (back edges): the maximum of `u` on the shadow set is `λ M`, and the
face is `λ • F_L(u)`. -/
theorem face_of_pos (hM : ∀ l ∈ L, u l ≤ M) (hM0 : 0 < M) (hlam : 1 ≤ lam) :
    (∀ x ∈ shadowSet L lam, u x ≤ lam * M) ∧
      {x | x ∈ shadowSet L lam ∧ u x = lam * M} = lam • face u L M := by
  constructor
  · intro x hx
    obtain ⟨t, ⟨ht1, htl⟩, l, hl, rfl⟩ := (mem_shadowSet).mp hx
    rw [map_smul, smul_eq_mul]
    have := hM l hl
    nlinarith
  · ext x
    simp only [mem_setOf_eq, mem_smul_set, face]
    constructor
    · rintro ⟨hx, hux⟩
      obtain ⟨t, ⟨ht1, htl⟩, l, hl, rfl⟩ := (mem_shadowSet).mp hx
      rw [map_smul, smul_eq_mul] at hux
      have hl' := hM l hl
      have ht : t = lam := by nlinarith
      subst ht
      have : u l = M := by
        have hlam0 : 0 < t := by linarith
        nlinarith
      exact ⟨l, ⟨hl, this⟩, rfl⟩
    · rintro ⟨l, ⟨hl, hul⟩, rfl⟩
      exact ⟨(mem_shadowSet).mpr ⟨lam, ⟨hlam, le_rfl⟩, l, hl, rfl⟩,
        by rw [map_smul, smul_eq_mul, hul]⟩

/-- Case `h_L(u) < 0` (facing edges): the maximum is `M` and the face is `F_L(u)`. -/
theorem face_of_neg (hM : ∀ l ∈ L, u l ≤ M) (hM0 : M < 0) (hlam : 1 ≤ lam) :
    (∀ x ∈ shadowSet L lam, u x ≤ M) ∧
      {x | x ∈ shadowSet L lam ∧ u x = M} = face u L M := by
  constructor
  · intro x hx
    obtain ⟨t, ⟨ht1, htl⟩, l, hl, rfl⟩ := (mem_shadowSet).mp hx
    rw [map_smul, smul_eq_mul]
    have := hM l hl
    nlinarith
  · ext x
    simp only [mem_setOf_eq, face]
    constructor
    · rintro ⟨hx, hux⟩
      obtain ⟨t, ⟨ht1, htl⟩, l, hl, rfl⟩ := (mem_shadowSet).mp hx
      rw [map_smul, smul_eq_mul] at hux
      have hl' := hM l hl
      have hul : u l = M := by nlinarith
      have ht : t = 1 := by
        have : (t - 1) * u l = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h
        · linarith
        · linarith
      subst ht
      exact ⟨by simpa using hl, by simpa using hul⟩
    · rintro ⟨hl, hul⟩
      exact ⟨(mem_shadowSet).mpr ⟨1, ⟨le_rfl, hlam⟩, x, hl, one_smul _ _⟩, hul⟩

/-- Case `h_L(u) = 0` (silhouette directions): the maximum is `0` and the face is
`⋃_{t ∈ [1,λ]} t • F_L(u)`, the lateral segment when `F_L(u)` is a vertex. -/
theorem face_of_zero (hM : ∀ l ∈ L, u l ≤ 0) :
    (∀ x ∈ shadowSet L lam, u x ≤ 0) ∧
      {x | x ∈ shadowSet L lam ∧ u x = 0} = shadowSet (face u L 0) lam := by
  constructor
  · intro x hx
    obtain ⟨t, ⟨ht1, htl⟩, l, hl, rfl⟩ := (mem_shadowSet).mp hx
    rw [map_smul, smul_eq_mul]
    have := hM l hl
    nlinarith
  · ext x
    simp only [mem_setOf_eq]
    constructor
    · rintro ⟨hx, hux⟩
      obtain ⟨t, ht, l, hl, rfl⟩ := (mem_shadowSet).mp hx
      rw [map_smul, smul_eq_mul] at hux
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hul : u l = 0 := by
        rcases mul_eq_zero.mp hux with h | h
        · exact absurd h ht0
        · exact h
      exact (mem_shadowSet).mpr ⟨t, ht, l, ⟨hl, hul⟩, rfl⟩
    · intro hx
      obtain ⟨t, ht, l, ⟨hl, hul⟩, rfl⟩ := (mem_shadowSet).mp hx
      exact ⟨(mem_shadowSet).mpr ⟨t, ht, l, hl, rfl⟩, by rw [map_smul, hul, smul_zero]⟩

end Faces

/-! ### Lemma 7.1 -/

section Obstacle

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The obstacle function `g_p(q) = h ‖q - p‖ / (h - H q)`. -/
noncomputable def obst (H : F → ℝ) (h : ℝ) (p q : F) : ℝ := h * ‖q - p‖ / (h - H q)

/-- The ray from `(p,h)` to `(x,0)` is unobstructed by the height field `H`. -/
def Visible (H : F → ℝ) (h : ℝ) (p x : F) : Prop :=
  ∀ τ ∈ Ioo (0 : ℝ) 1, H (p + τ • (x - p)) < h * (1 - τ)

/-- Core of Lemma 7.1: at the parameter `τ`, obstruction is equivalent to the obstacle
function at `q_τ` reaching `‖x - p‖`. -/
theorem obstructed_iff_obst {H : F → ℝ} {h : ℝ} {p x : F} (hx : x ≠ p)
    {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) (hHq : H (p + τ • (x - p)) < h) :
    h * (1 - τ) ≤ H (p + τ • (x - p)) ↔ ‖x - p‖ ≤ obst H h p (p + τ • (x - p)) := by
  have hn : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hd : 0 < h - H (p + τ • (x - p)) := sub_pos.mpr hHq
  have hq : ‖p + τ • (x - p) - p‖ = τ * ‖x - p‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1.le]
  rw [obst, hq, le_div_iff₀ hd]
  constructor
  · intro h1; nlinarith
  · intro h1
    have : (h - H (p + τ • (x - p))) ≤ h * τ := by
      by_contra hc; push_neg at hc; nlinarith
    linarith

/-- Lemma 7.1, equivalence: with `H` vanishing off `K`, `H < h`, and `x ∉ K`, the point `x`
is visible iff the obstacle function stays below `‖x - p‖` on `[p, x] ∩ K`. -/
theorem visible_iff_obst {H : F → ℝ} {K : Set F} {h : ℝ} {p x : F} (hh : 0 < h)
    (hH0 : ∀ q, q ∉ K → H q = 0) (hHh : ∀ q, H q < h) (hxK : x ∉ K) (hx : x ≠ p) :
    Visible H h p x ↔
      ∀ τ ∈ Icc (0 : ℝ) 1, p + τ • (x - p) ∈ K → obst H h p (p + τ • (x - p)) < ‖x - p‖ := by
  constructor
  · intro hv τ hτ hqK
    rcases eq_or_lt_of_le hτ.1 with h0 | h0
    · subst h0
      simp only [zero_smul, add_zero, obst, sub_self, norm_zero, mul_zero, zero_div]
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    rcases eq_or_lt_of_le hτ.2 with h1 | h1
    · subst h1; exact absurd (by simpa using hqK) hxK
    have := hv τ ⟨h0, h1⟩
    by_contra hc; push_neg at hc
    have := (obstructed_iff_obst hx ⟨h0, h1⟩ (hHh _)).mpr hc
    linarith
  · intro hob τ hτ
    by_contra hc; push_neg at hc
    have hpos : 0 < H (p + τ • (x - p)) := by
      have : 0 < h * (1 - τ) := mul_pos hh (by linarith [hτ.2])
      linarith
    have hK : p + τ • (x - p) ∈ K := by
      by_contra hn; rw [hH0 _ hn] at hpos; exact lt_irrefl _ hpos
    have := (obstructed_iff_obst hx hτ (hHh _)).mp hc
    linarith [hob τ ⟨hτ.1.le, hτ.2.le⟩ hK]

/-- Lemma 7.1, monotonicity in the heights. -/
theorem Visible.mono_height {H H' : F → ℝ} {h : ℝ} {p x : F} (hle : ∀ q, H q ≤ H' q)
    (hv : Visible H' h p x) : Visible H h p x :=
  fun τ hτ => lt_of_le_of_lt (hle _) (hv τ hτ)

/-- Lemma 7.1, monotonicity in the altitude. -/
theorem Visible.mono_altitude {H : F → ℝ} {h h' : ℝ} {p x : F} (hle : h ≤ h')
    (hv : Visible H h p x) : Visible H h' p x := by
  intro τ hτ
  have := hv τ hτ
  have : h * (1 - τ) ≤ h' * (1 - τ) := mul_le_mul_of_nonneg_right hle (by linarith [hτ.2])
  linarith

end Obstacle

end UAV
