import UAV.Imports

/-!
# Section 2–3: shadows of prisms, walls, and altitude blindness

Formal counterparts of Lemma 2.3, Lemma 2.4 and Proposition 3.3 of the paper.
Points of the ground plane live in an arbitrary real vector space `E`; normals are
encoded by linear functionals, so no inner product is needed.
-/

open Set
open scoped Pointwise

namespace UAV

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The homothety of centre `p` and ratio `t`. -/
def hom (p : E) (t : ℝ) (x : E) : E := p + t • (x - p)

/-! ### Lemma 2.3 -/

/-- The segment from `(p,h)` to `(x,0)` is obstructed by the prism `K × [0,H]`:
some point with parameter `τ ∈ (0,1)` lies above `K` at height at most `H`
(a segment that touches the prism counts as obstructed). -/
def Obstructs (K : Set E) (H h : ℝ) (p x : E) : Prop :=
  ∃ τ ∈ Ioo (0 : ℝ) 1, p + τ • (x - p) ∈ K ∧ h * (1 - τ) ≤ H

/-- Lemma 2.3, first equality, for one prism: a ground point is in the footprint or
obstructed iff it lies in `hom p t K` for some `t ∈ [1, λ]`, `λ = h/(h-H)`. -/
theorem invisible_iff (K : Set E) {H h : ℝ} (hH : 0 < H) (hh : H < h) (p x : E) :
    (x ∈ K ∨ Obstructs K H h p x) ↔
      ∃ t ∈ Icc (1 : ℝ) (h / (h - H)), ∃ q ∈ K, x = hom p t q := by
  have hpos : 0 < h - H := sub_pos.mpr hh
  have h0 : 0 < h := lt_trans hH hh
  constructor
  · rintro (hx | ⟨τ, ⟨hτ0, hτ1⟩, hq, hτH⟩)
    · refine ⟨1, ⟨le_rfl, ?_⟩, x, hx, ?_⟩
      · rw [le_div_iff₀ hpos]; linarith
      · simp [hom]
    · refine ⟨1 / τ, ⟨?_, ?_⟩, p + τ • (x - p), hq, ?_⟩
      · rw [le_div_iff₀ hτ0]; linarith
      · rw [div_le_div_iff₀ hτ0 hpos]; nlinarith
      · simp only [hom, add_sub_cancel_left, smul_smul]
        rw [one_div, inv_mul_cancel₀ hτ0.ne', one_smul]; abel
  · rintro ⟨t, ⟨ht1, htl⟩, q, hq, rfl⟩
    rcases eq_or_lt_of_le ht1 with h1 | h1
    · left; subst h1; simpa [hom] using hq
    · right
      have ht0 : 0 < t := by linarith
      refine ⟨1 / t, ⟨by positivity, ?_⟩, ?_, ?_⟩
      · rw [div_lt_one ht0]; exact h1
      · simp only [hom, add_sub_cancel_left, smul_smul]
        rw [one_div, inv_mul_cancel₀ ht0.ne', one_smul]; simpa using hq
      · rw [le_div_iff₀ hpos] at htl
        rw [mul_one_sub, mul_one_div, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ ht0]
        nlinarith

/-- Lemma 2.3, second equality (in coordinates centred at `p`): for a convex set `L`
and `λ ≥ 1`, `⋃_{t ∈ [1,λ]} t • L = conv (L ∪ λ • L)`. -/
theorem iUnion_smul_eq_convexHull {L : Set E} (hL : Convex ℝ L) {lam : ℝ} (hlam : 1 ≤ lam) :
    (⋃ t ∈ Icc (1 : ℝ) lam, t • L) = convexHull ℝ (L ∪ lam • L) := by
  apply Subset.antisymm
  · intro x hx
    simp only [mem_iUnion, mem_smul_set] at hx
    obtain ⟨t, ⟨ht1, htl⟩, l, hl, rfl⟩ := hx
    rcases eq_or_lt_of_le hlam with he | hlt
    · have : t = 1 := le_antisymm (he ▸ htl) ht1
      subst this
      exact subset_convexHull ℝ _ (Or.inl (by simpa using hl))
    · have hd : 0 < lam - 1 := sub_pos.mpr hlt
      have hseg : t • l ∈ segment ℝ l (lam • l) := by
        refine ⟨(lam - t) / (lam - 1), (t - 1) / (lam - 1), div_nonneg (by linarith) hd.le,
          div_nonneg (by linarith) hd.le, by field_simp; ring, ?_⟩
        rw [smul_smul, ← add_smul]; congr 1; field_simp; ring
      exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (Or.inl hl))
        (subset_convexHull ℝ _ (Or.inr (smul_mem_smul_set hl))) hseg
  · apply convexHull_min
    · rintro x (hx | hx)
      · exact mem_iUnion₂.mpr ⟨1, ⟨le_rfl, hlam⟩, by simpa using hx⟩
      · exact mem_iUnion₂.mpr ⟨lam, ⟨hlam, le_rfl⟩, hx⟩
    · intro x hx y hy a b ha hb hab
      simp only [mem_iUnion, mem_smul_set] at hx hy ⊢
      obtain ⟨t₁, ⟨h11, h1l⟩, l₁, hl₁, rfl⟩ := hx
      obtain ⟨t₂, ⟨h21, h2l⟩, l₂, hl₂, rfl⟩ := hy
      set T := a * t₁ + b * t₂ with hT
      have hT1 : 1 ≤ T := by nlinarith
      have hTl : T ≤ lam := by nlinarith
      have hT0 : 0 < T := by linarith
      refine ⟨T, ⟨hT1, hTl⟩, (a * t₁ / T) • l₁ + (b * t₂ / T) • l₂,
        hL hl₁ hl₂ (by positivity) (by positivity)
          (by rw [← add_div, ← hT, div_self hT0.ne']), ?_⟩
      rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      congr 1 <;> congr 1 <;> field_simp

/-! ### Lemma 2.4 -/

/-- Lemma 2.4(a), facing edge.  `ν` is the outward normal functional of the supporting
half-plane `{y | ν (y - ξ) ≤ 0} ⊇ K`, `n` a vector with `ν n = 1`, and
`d = ν (p - ξ) > s > 0`.  Then `ξ + s n` is in no `hom p t K`, `t ≥ 1`. -/
theorem facing_not_shadow {K : Set E} (ν : E →ₗ[ℝ] ℝ) {ξ n p : E}
    (hK : ∀ y ∈ K, ν (y - ξ) ≤ 0) (hn : ν n = 1) {s : ℝ} (hs : 0 < s)
    (hd : s < ν (p - ξ)) {t : ℝ} (ht : 1 ≤ t) :
    ∀ q ∈ K, ξ + s • n ≠ hom p t q := by
  intro q hq heq
  have ht0 : 0 < t := by linarith
  -- q = p + (1/t)(x - p)
  have hqx : q = p + (1 / t) • (ξ + s • n - p) := by
    rw [heq, hom, add_sub_cancel_left, smul_smul, one_div, inv_mul_cancel₀ ht0.ne', one_smul,
      add_sub_cancel]
  have key : ν (q - ξ) = s + (1 - 1 / t) * (ν (p - ξ) - s) := by
    rw [hqx]
    simp only [map_sub, map_add, map_smul, hn, smul_eq_mul]
    ring
  have hpos : 0 ≤ 1 - 1 / t := by
    rw [sub_nonneg, div_le_one ht0]; exact ht
  have : 0 < ν (q - ξ) := by rw [key]; nlinarith
  linarith [hK q hq]

/-! ### Proposition 3.3 -/

/-- Proposition 3.3 (altitude blindness), pointwise form.  If the observed ground point
`x` lies in no shadow `hom p t (K j)`, `t ∈ [1, λ_j]`, `λ_j = h*/(h* - H_j)`, then for every
altitude `h ∈ [h* - H_min, h*]` the point `hom p (h/h*) x` used by that altitude lies in no
footprint. -/
theorem altitude_blind {ι : Type*} (K : ι → Set E) (Hs : ι → ℝ) {hstar Hmin h : ℝ}
    (hmin : ∀ j, Hmin ≤ Hs j) (hlt : ∀ j, Hs j < hstar) {p x : E}
    (hx : ∀ j, ∀ t ∈ Icc (1 : ℝ) (hstar / (hstar - Hs j)), ∀ q ∈ K j, x ≠ hom p t q)
    (hh : hstar - Hmin ≤ h) (hh' : h ≤ hstar) :
    ∀ j, hom p (h / hstar) x ∉ K j := by
  intro j hq
  have hj := hlt j
  have hpos : 0 < hstar - Hs j := sub_pos.mpr hj
  have h0 : 0 < h := by linarith [hmin j]
  have hs0 : 0 < hstar := by linarith
  apply hx j (hstar / h) ⟨?_, ?_⟩ _ hq
  · simp only [hom, add_sub_cancel_left, smul_smul]
    rw [div_mul_div_cancel₀ h0.ne', div_self hs0.ne', one_smul]; abel
  · rw [le_div_iff₀ h0]; linarith
  · exact div_le_div_of_nonneg_left hs0.le hpos (by linarith [hmin j])

end UAV

namespace UAV

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Lemma 2.4(b), back edge.  `b = -ν (p - ξ) > 0`; the points of the edge line within
`ρ` of `ξ` belong to `K` (that is, `ξ` is at distance at least `ρ` from the endpoints).
If `s > 0` is small, namely `s ≤ b (λ - 1)` and `s (‖n‖ + ‖x - p‖ / b) ≤ ρ` for
`x = ξ + s n`, then `x` lies in `hom p t K` for some `t ∈ (1, λ]`. -/
theorem back_in_shadow {K : Set F} (ν : F →ₗ[ℝ] ℝ) {ξ n p : F} {b lam ρ s : ℝ}
    (hb : ν (p - ξ) = -b) (hb0 : 0 < b) (hn : ν n = 1)
    (hedge : ∀ y, ν (y - ξ) = 0 → ‖y - ξ‖ ≤ ρ → y ∈ K)
    (hs : 0 < s) (hsl : s ≤ b * (lam - 1))
    (hsρ : s * (‖n‖ + ‖ξ + s • n - p‖ / b) ≤ ρ) :
    ∃ t ∈ Ioc (1 : ℝ) lam, ∃ q ∈ K, ξ + s • n = hom p t q := by
  set x := ξ + s • n with hxdef
  have hbs : 0 < b + s := by linarith
  set q := p + (b / (b + s)) • (x - p) with hqdef
  have hνx : ν (x - p) = s + b := by
    have : x - p = s • n - (p - ξ) := by rw [hxdef]; abel
    rw [this, map_sub, map_smul, hn, hb, smul_eq_mul]; ring
  have hqξ : q - ξ = s • n - (s / (b + s)) • (x - p) := by
    have h1 : (b / (b + s)) = 1 - s / (b + s) := by field_simp; ring
    rw [hqdef, h1, sub_smul, one_smul, hxdef]; abel
  refine ⟨1 + s / b, ⟨by linarith [div_pos hs hb0], ?_⟩, q, hedge q ?_ ?_, ?_⟩
  · have : s / b ≤ lam - 1 := by rw [div_le_iff₀ hb0]; linarith
    linarith
  · rw [hqξ, map_sub, map_smul, map_smul, hn, hνx, smul_eq_mul, smul_eq_mul]
    field_simp; ring
  · rw [hqξ]
    calc ‖s • n - (s / (b + s)) • (x - p)‖ ≤ ‖s • n‖ + ‖(s / (b + s)) • (x - p)‖ :=
          norm_sub_le _ _
      _ = s * ‖n‖ + s / (b + s) * ‖x - p‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.le,
            Real.norm_of_nonneg (div_pos hs hbs).le]
      _ ≤ s * ‖n‖ + s / b * ‖x - p‖ := by
          gcongr; linarith
      _ = s * (‖n‖ + ‖x - p‖ / b) := by ring
      _ ≤ ρ := hsρ
  · rw [hom, hqdef, add_sub_cancel_left, smul_smul]
    have : (1 + s / b) * (b / (b + s)) = 1 := by field_simp
    rw [this, one_smul]; abel

end UAV
