import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Section 8: certified branch and bound for discrete noisy scans

The plane is `ℂ`; the rotation `R_φ` is multiplication by `exp (φ * I)`.
A pose is a pair `(p, φ) : ℂ × ℝ`.
-/

open Classical Metric Set
noncomputable section
namespace UAV.Bnb

/-- depth of `x` in `K`: distance to the complement -/
def depth (K : Set ℂ) (x : ℂ) : ℝ := infDist x Kᶜ

theorem depth_nonneg (K : Set ℂ) (x : ℂ) : 0 ≤ depth K x := infDist_nonneg

/-- the depth is 1-Lipschitz -/
theorem depth_le_add (K : Set ℂ) (x x' : ℂ) : depth K x ≤ depth K x' + ‖x - x'‖ := by
  have h := infDist_le_infDist_add_dist (s := Kᶜ) (x := x) (y := x')
  rwa [dist_eq_norm] at h

/-- the depth vanishes exactly outside the interior -/
theorem depth_eq_zero_iff {K : Set ℂ} (hK : (Kᶜ).Nonempty) (x : ℂ) :
    depth K x = 0 ↔ x ∉ interior K := by
  unfold depth
  rw [← mem_closure_iff_infDist_zero hK, closure_compl, mem_compl_iff]

theorem sqrt_one_add_sq_lipschitz (a b : ℝ) :
    √(1 + a ^ 2) ≤ √(1 + b ^ 2) + |a - b| := by
  have hb : (0:ℝ) ≤ 1 + b ^ 2 := by positivity
  have h1 := Real.sqrt_nonneg (1 + b ^ 2)
  have h2 := Real.sq_sqrt hb
  have h3 : |b| ≤ √(1 + b ^ 2) := Real.abs_le_sqrt (by linarith)
  have h4 : b * (a - b) ≤ √(1 + b ^ 2) * |a - b| :=
    calc b * (a - b) ≤ |b * (a - b)| := le_abs_self _
      _ = |b| * |a - b| := abs_mul _ _
      _ ≤ _ := by gcongr
  have h5 : |a - b| ^ 2 = (a - b) ^ 2 := sq_abs _
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith

theorem abs_sqrt_sub_le (y y' : ℂ) {ε : ℝ} (h : ‖y' - y‖ ≤ ε) :
    |√(1 + ‖y'‖ ^ 2) - √(1 + ‖y‖ ^ 2)| ≤ ε := by
  have h1 := sqrt_one_add_sq_lipschitz ‖y'‖ ‖y‖
  have h2 := sqrt_one_add_sq_lipschitz ‖y‖ ‖y'‖
  have h3 : |‖y'‖ - ‖y‖| ≤ ‖y' - y‖ := abs_norm_sub_norm_le _ _
  rw [abs_sub_comm ‖y‖ ‖y'‖] at h2
  rw [abs_le]; constructor <;> linarith

theorem one_le_sqrt (y : ℂ) : 1 ≤ √(1 + ‖y‖ ^ 2) := by
  rw [Real.one_le_sqrt]; nlinarith [sq_nonneg ‖y‖]

/-- Lemma 8.1.  `h, hm` true and measured altitude, `y, y'` recorded and true bearing,
`(q, η)` first point met by the ray, `ρ, ρm` true and measured range.  The hypothesis `roof`
is the only place where the scene enters: over the interior of a footprint the ray meets a
roof or something above it. -/
theorem margin {K : Set ℂ} (hK : (Kᶜ).Nonempty) {p R y y' q : ℂ}
    {h hm η ρ ρm τ δρ δh ε H : ℝ} (hR : ‖R‖ = 1)
    (hη0 : 0 ≤ η) (hηh : η < h)
    (hq : q = p + ((h - η : ℝ) : ℂ) * (R * y'))
    (hρ : ρ = (h - η) * √(1 + ‖y'‖ ^ 2)) (hnoise : |ρm - ρ| ≤ δρ)
    (halt : |hm - h| ≤ δh) (hbear : ‖y' - y‖ ≤ ε)
    (haccept : |ρm - hm * √(1 + ‖y‖ ^ 2)| ≤ τ)
    (roof : q ∈ interior K → H ≤ η)
    (hH : τ + δρ + δh + (hm + δh) * ε < H) :
    depth K (p + (hm : ℂ) * (R * y)) ≤
      (τ + δρ + (hm + δh) * ε) * (‖y‖ / √(1 + ‖y‖ ^ 2)) + (hm + δh) * ε := by
  set s := √(1 + ‖y‖ ^ 2) with hs
  set s' := √(1 + ‖y'‖ ^ 2) with hs'
  have hs1 : 1 ≤ s := one_le_sqrt y
  have hε : 0 ≤ ε := (norm_nonneg _).trans hbear
  have hss : |s' - s| ≤ ε := abs_sqrt_sub_le y y' hbear
  have hbar : h ≤ hm + δh := by have := (abs_le.mp halt).1; linarith
  have hhη : 0 ≤ h - η := by linarith
  set B := τ + δρ + (hm + δh) * ε with hB
  -- bound of |u| s
  have h3 : |(h - η) * (s' - s)| ≤ (hm + δh) * ε := by
    rw [abs_mul, abs_of_nonneg hhη]
    exact mul_le_mul (by linarith) hss (abs_nonneg _) (by linarith)
  have hus : |hm - h + η| * s ≤ B := by
    have e : (hm - h + η) * s = -(ρm - hm * s) + (ρm - ρ) + (h - η) * (s' - s) := by
      rw [hρ]; ring
    have : |(hm - h + η) * s| ≤ τ + δρ + (hm + δh) * ε := by
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ hnoise)) h3)
      rwa [abs_neg]
    rwa [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ s)] at this
  -- the first point met has depth zero
  have hq0 : depth K q = 0 := by
    rw [depth_eq_zero_iff hK]
    intro hin
    have hηH := roof hin
    have hu : B < hm - h + η := by
      have := (abs_le.mp halt).1
      have : τ + δρ + (hm + δh) * ε < H - δh := by linarith
      rw [hB]; linarith
    have hu' : hm - h + η ≤ |hm - h + η| := le_abs_self _
    have : |hm - h + η| ≤ |hm - h + η| * s := le_mul_of_one_le_right (abs_nonneg _) hs1
    linarith
  have hu : |hm - h + η| * ‖y‖ ≤ B * (‖y‖ / s) := by
    have : |hm - h + η| ≤ B / s := by rwa [le_div_iff₀ (by linarith)]
    calc |hm - h + η| * ‖y‖ ≤ B / s * ‖y‖ := by gcongr
      _ = _ := by ring
  have hd : (p + (hm : ℂ) * (R * y)) - q =
      ((hm - h + η : ℝ) : ℂ) * (R * y) + ((h - η : ℝ) : ℂ) * (R * (y - y')) := by
    rw [hq]; push_cast; ring
  have hn : ‖(p + (hm : ℂ) * (R * y)) - q‖ ≤ |hm - h + η| * ‖y‖ + (hm + δh) * ε := by
    rw [hd]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, hR, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg hhη, norm_sub_rev y y']
    have : (h - η) * ‖y' - y‖ ≤ (hm + δh) * ε :=
      mul_le_mul (by linarith) hbear (norm_nonneg _) (by linarith)
    linarith
  have := depth_le_add K (p + (hm : ℂ) * (R * y)) q
  rw [hq0] at this
  linarith

/-- the altitude read off a scan: `hm` is the largest value of `ρm / s`, it is attained,
and one ray (`g`) reaches the ground -/
theorem altitude {ι : Type*} {y y' : ι → ℂ} {η ρm : ι → ℝ} {h hm δρ ε : ℝ} (hh : 0 < h)
    (hη0 : ∀ i, 0 ≤ η i) (hbear : ∀ i, ‖y' i - y i‖ ≤ ε)
    (hnoise : ∀ i, |ρm i - (h - η i) * √(1 + ‖y' i‖ ^ 2)| ≤ δρ)
    (hmax : ∀ i, ρm i / √(1 + ‖y i‖ ^ 2) ≤ hm) (hatt : ∃ i, hm = ρm i / √(1 + ‖y i‖ ^ 2))
    (hground : ∃ i, η i = 0) : |hm - h| ≤ δρ + h * ε := by
  have key : ∀ i, |√(1 + ‖y' i‖ ^ 2) - √(1 + ‖y i‖ ^ 2)| ≤ ε := fun i =>
    abs_sqrt_sub_le (y i) (y' i) (hbear i)
  rw [abs_le]; constructor
  · obtain ⟨g, hg⟩ := hground
    have h1 := one_le_sqrt (y g)
    have h2 := (abs_le.mp (hnoise g)).1
    have h3 := (abs_le.mp (key g)).1
    have h0 := hmax g
    have hδ : 0 ≤ δρ := (abs_nonneg _).trans (hnoise g)
    have hε : 0 ≤ ε := (norm_nonneg _).trans (hbear g)
    rw [hg, sub_zero] at h2
    rw [div_le_iff₀ (by linarith)] at h0
    set s := √(1 + ‖y g‖ ^ 2)
    set s' := √(1 + ‖y' g‖ ^ 2)
    have h4 : h * (s - ε) ≤ h * s' := by gcongr; linarith
    have h5 : 0 ≤ (δρ + h * ε) * (s - 1) := by
      have : 0 ≤ s - 1 := by linarith
      positivity
    by_contra hc
    push Not at hc
    have h6 : (hm - h) * s < -(δρ + h * ε) * s := by
      apply mul_lt_mul_of_pos_right hc; linarith
    nlinarith
  · obtain ⟨i, hi⟩ := hatt
    have h1 := one_le_sqrt (y i)
    have h2 := (abs_le.mp (hnoise i)).2
    have h3 := (abs_le.mp (key i)).2
    have hδ : 0 ≤ δρ := (abs_nonneg _).trans (hnoise i)
    have hε : 0 ≤ ε := (norm_nonneg _).trans (hbear i)
    set s := √(1 + ‖y i‖ ^ 2)
    set s' := √(1 + ‖y' i‖ ^ 2)
    have hs' : 0 ≤ s' := Real.sqrt_nonneg _
    have h4 : (h - η i) * s' ≤ h * (s + ε) :=
      mul_le_mul (by linarith [hη0 i]) (by linarith) hs' hh.le
    have h5 : 0 ≤ (δρ + h * ε) * (s - 1) := by
      have : 0 ≤ s - 1 := by linarith
      positivity
    have : hm ≤ h + (δρ + h * ε) := by
      rw [hi, div_le_iff₀ (by linarith)]; nlinarith
    linarith

/-- no ground return is lost when `τ` is large enough -/
theorem ground_accepted {y y' : ℂ} {h hm ρm δρ δh ε τ RD : ℝ} (hh : 0 ≤ h)
    (hnoise : |ρm - h * √(1 + ‖y'‖ ^ 2)| ≤ δρ) (halt : |hm - h| ≤ δh)
    (hbear : ‖y' - y‖ ≤ ε) (hy : ‖y‖ ≤ RD)
    (hτ : δρ + δh * √(1 + RD ^ 2) + (hm + δh) * ε ≤ τ) :
    |ρm - hm * √(1 + ‖y‖ ^ 2)| ≤ τ := by
  have hss := abs_sqrt_sub_le y y' hbear
  have hδ : 0 ≤ δh := (abs_nonneg _).trans halt
  have hbar : h ≤ hm + δh := by have := (abs_le.mp halt).1; linarith
  have hs : √(1 + ‖y‖ ^ 2) ≤ √(1 + RD ^ 2) := by
    apply Real.sqrt_le_sqrt; gcongr
  have e : ρm - hm * √(1 + ‖y‖ ^ 2) = (ρm - h * √(1 + ‖y'‖ ^ 2)) +
      h * (√(1 + ‖y'‖ ^ 2) - √(1 + ‖y‖ ^ 2)) + -(hm - h) * √(1 + ‖y‖ ^ 2) := by ring
  rw [e]
  have h1 : |h * (√(1 + ‖y'‖ ^ 2) - √(1 + ‖y‖ ^ 2))| ≤ (hm + δh) * ε := by
    rw [abs_mul, abs_of_nonneg hh]
    exact mul_le_mul hbar hss (abs_nonneg _) (by linarith)
  have h2 : |-(hm - h) * √(1 + ‖y‖ ^ 2)| ≤ δh * √(1 + RD ^ 2) := by
    rw [abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul halt hs (Real.sqrt_nonneg _) hδ
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hnoise h1)) h2).trans ?_)
  linarith

/-- errors of the map -/
theorem depth_map_error {K K' : Set ℂ} (hK : (Kᶜ).Nonempty) {e : ℝ}
    (h : ∀ x, e < depth K' x → x ∈ K) (x : ℂ) : depth K' x ≤ depth K x + e := by
  have : depth K' x - e ≤ depth K x := by
    unfold depth
    rw [le_infDist hK]
    intro w hw
    have h1 : depth K' w ≤ e := by
      by_contra hc
      exact hw (h w (not_le.mp hc))
    have h2 := depth_le_add K' x w
    rw [dist_eq_norm]
    change depth K' x - e ≤ _
    linarith
  linarith

/-! ### Cells and the algorithm -/

abbrev Pose := ℂ × ℝ

/-- the ground point assigned to the bearing `y` by the pose `z` -/
def gp (hm : ℝ) (z : Pose) (y : ℂ) : ℂ := z.1 + (hm : ℂ) * (Complex.exp (Complex.I * z.2) * y)

def Cell (c : Pose) (a b : ℝ) : Set Pose :=
  {z | |z.1.re - c.1.re| ≤ a ∧ |z.1.im - c.1.im| ≤ a ∧ |z.2 - c.2| ≤ b}

def disp (hm a b : ℝ) (y : ℂ) : ℝ := √2 * a + 2 * hm * ‖y‖ * Real.sin (b / 2)

theorem norm_le_sqrt_two {w : ℂ} {a : ℝ} (h1 : |w.re| ≤ a) (h2 : |w.im| ≤ a) :
    ‖w‖ ≤ √2 * a := by
  have ha : 0 ≤ a := (abs_nonneg _).trans h1
  rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_le_left (by positivity), mul_pow,
    Real.sq_sqrt (by norm_num)]
  have := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
  have := sq_le_sq' (abs_le.mp h2).1 (abs_le.mp h2).2
  linarith

theorem norm_exp_sub_exp {α β b : ℝ} (hb : b ≤ Real.pi) (h : |α - β| ≤ b) :
    ‖Complex.exp (Complex.I * α) - Complex.exp (Complex.I * β)‖ ≤ 2 * Real.sin (b / 2) := by
  have e : Complex.exp (Complex.I * α) - Complex.exp (Complex.I * β) =
      Complex.exp (Complex.I * β) * (Complex.exp (Complex.I * ((α - β : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  have h1 : ‖Complex.exp (Complex.I * β)‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I β
  rw [e, norm_mul, h1, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_two]
  have h0 : 0 ≤ |α - β| := abs_nonneg _
  have : |Real.sin ((α - β) / 2)| = Real.sin (|α - β| / 2) := by
    rcases abs_cases (α - β) with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h2, abs_of_nonneg]
      apply Real.sin_nonneg_of_nonneg_of_le_pi <;> linarith [Real.pi_pos]
    · rw [h2, neg_div, Real.sin_neg, abs_of_nonpos]
      apply Real.sin_nonpos_of_nonpos_of_neg_pi_le <;> linarith [Real.pi_pos]
  rw [this]
  have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := |α - β| / 2) (y := b / 2)
    (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  linarith

/-- displacement of a ground point inside a cell -/
theorem norm_gp_sub {hm a b : ℝ} (hh : 0 ≤ hm) (hb : b ≤ Real.pi) {c z : Pose}
    (hz : z ∈ Cell c a b) (y : ℂ) : ‖gp hm z y - gp hm c y‖ ≤ disp hm a b y := by
  obtain ⟨h1, h2, h3⟩ := hz
  have e : gp hm z y - gp hm c y = (z.1 - c.1) +
      (hm : ℂ) * ((Complex.exp (Complex.I * z.2) - Complex.exp (Complex.I * c.2)) * y) := by
    unfold gp; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have hA : ‖z.1 - c.1‖ ≤ √2 * a := norm_le_sqrt_two (by simpa using h1) (by simpa using h2)
  have hB := norm_exp_sub_exp hb h3
  have hC : ‖(hm : ℂ) * ((Complex.exp (Complex.I * z.2) - Complex.exp (Complex.I * c.2)) * y)‖ ≤
      hm * (2 * Real.sin (b / 2) * ‖y‖) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh]
    gcongr
  unfold disp
  linarith

variable {ι : Type*}

/-- weight of the returns that the pose `z` places deeper than `m` -/
def J (K : Set ℂ) (hm : ℝ) (Y : Finset ι) (y : ι → ℂ) (ω : ι → ℝ) (m : ι → ℝ) (z : Pose) : ℝ :=
  ∑ i ∈ Y.filter (fun i => m i < depth K (gp hm z (y i))), ω i

/-- Lemma 8.2, both inequalities -/
theorem cell_bound {K : Set ℂ} {hm : ℝ} {Y : Finset ι} {y : ι → ℂ} {ω : ι → ℝ}
    (hω : ∀ i, 0 ≤ ω i) (hh : 0 ≤ hm) {a b : ℝ} (hb : b ≤ Real.pi) (m : ι → ℝ)
    {c z : Pose} (hz : z ∈ Cell c a b) :
    J K hm Y y ω (fun i => m i + disp hm a b (y i)) c ≤ J K hm Y y ω m z ∧
    J K hm Y y ω (fun i => m i + disp hm a b (y i)) z ≤ J K hm Y y ω m c := by
  constructor <;>
  · unfold J
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, ?_⟩
      have h1 := norm_gp_sub hh hb hz (y i)
      have h2 := depth_le_add K (gp hm z (y i)) (gp hm c (y i))
      have h3 := depth_le_add K (gp hm c (y i)) (gp hm z (y i))
      rw [norm_sub_rev] at h3
      have := hi.2
      linarith
    · intro i _ _; exact hω i

/-- `c'` is one of the eight children of `c`; `a, b` are the half-widths of the child -/
def Child (c c' : Pose) (a b : ℝ) : Prop :=
  ∃ s₁ s₂ s₃ : ℝ, (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧ (s₃ = 1 ∨ s₃ = -1) ∧
    c' = (⟨c.1.re + s₁ * a, c.1.im + s₂ * a⟩, c.2 + s₃ * b)

theorem half {t c a : ℝ} (h : |t - c| ≤ 2 * a) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ |t - (c + s * a)| ≤ a := by
  rw [abs_le] at h
  rcases le_total c t with h' | h'
  · exact ⟨1, Or.inl rfl, by rw [abs_le]; constructor <;> linarith⟩
  · exact ⟨-1, Or.inr rfl, by rw [abs_le]; constructor <;> linarith⟩

/-- the children cover the cell -/
theorem children_cover {c z : Pose} {a b : ℝ} (hz : z ∈ Cell c (2 * a) (2 * b)) :
    ∃ c', Child c c' a b ∧ z ∈ Cell c' a b := by
  obtain ⟨h1, h2, h3⟩ := hz
  obtain ⟨s₁, hs₁, k1⟩ := half h1
  obtain ⟨s₂, hs₂, k2⟩ := half h2
  obtain ⟨s₃, hs₃, k3⟩ := half h3
  exact ⟨_, ⟨s₁, s₂, s₃, hs₁, hs₂, hs₃, rfl⟩, k1, k2, k3⟩

/-- a child is contained in its parent -/
theorem child_subset {c c' : Pose} {a b : ℝ} (h : Child c c' a b) :
    Cell c' a b ⊆ Cell c (2 * a) (2 * b) := by
  obtain ⟨s₁, s₂, s₃, hs₁, hs₂, hs₃, rfl⟩ := h
  rintro z ⟨h1, h2, h3⟩
  simp only at h1 h2 h3
  rw [abs_le] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le]
  · rcases hs₁ with rfl | rfl <;> constructor <;> linarith
  · rcases hs₂ with rfl | rfl <;> constructor <;> linarith
  · rcases hs₃ with rfl | rfl <;> constructor <;> linarith

section Algorithm
variable (K : Set ℂ) (hm : ℝ) (Y : Finset ι) (y : ι → ℂ) (ω d : ι → ℝ) (κ : ℝ)
  (C₀ : Set Pose) (a₀ b₀ : ℝ)

/-- the test of Algorithm 1 at level `k` -/
def Test (k : ℕ) (c : Pose) : Prop :=
  J K hm Y y ω (fun i => d i + disp hm (a₀ / 2 ^ k) (b₀ / 2 ^ k) (y i)) c ≤ κ

/-- the kept centres of level `k` -/
def kept : ℕ → Set Pose
  | 0 => {c | c ∈ C₀ ∧ Test K hm Y y ω d κ a₀ b₀ 0 c}
  | k + 1 => {c | (∃ c' ∈ kept k, Child c' c (a₀ / 2 ^ (k + 1)) (b₀ / 2 ^ (k + 1))) ∧
      Test K hm Y y ω d κ a₀ b₀ (k + 1) c}

/-- the enclosure `U_k` -/
def U (k : ℕ) : Set Pose :=
  ⋃ c ∈ kept K hm Y y ω d κ C₀ a₀ b₀ k, Cell c (a₀ / 2 ^ k) (b₀ / 2 ^ k)

/-- the searched region `Z` -/
def Z : Set Pose := ⋃ c ∈ C₀, Cell c a₀ b₀

variable {K hm Y y ω d κ C₀ a₀ b₀}

theorem two_mul_half (a : ℝ) (k : ℕ) : 2 * (a / 2 ^ (k + 1)) = a / 2 ^ k := by
  rw [pow_succ]; field_simp

theorem kept_test {k : ℕ} {c : Pose} (h : c ∈ kept K hm Y y ω d κ C₀ a₀ b₀ k) :
    Test K hm Y y ω d κ a₀ b₀ k c := by
  cases k with
  | zero => exact h.2
  | succ k => exact h.2

theorem half_width_le (hb0 : 0 ≤ b₀) (hb : b₀ ≤ Real.pi) (k : ℕ) : b₀ / 2 ^ k ≤ Real.pi :=
  (div_le_self hb0 (one_le_pow₀ (by norm_num))).trans hb

/-- the enclosures decrease -/
theorem U_succ_subset (k : ℕ) :
    U K hm Y y ω d κ C₀ a₀ b₀ (k + 1) ⊆ U K hm Y y ω d κ C₀ a₀ b₀ k := by
  intro z hz
  simp only [U, mem_iUnion, exists_prop] at hz ⊢
  obtain ⟨c, ⟨⟨c', hc', hch⟩, _⟩, hzc⟩ := hz
  refine ⟨c', hc', ?_⟩
  have := child_subset hch hzc
  rwa [two_mul_half, two_mul_half] at this

/-- every pose of `Z` with `J_d ≤ κ` lies in every enclosure -/
theorem mem_U_of_J_le (hω : ∀ i, 0 ≤ ω i) (hh : 0 ≤ hm) (hb0 : 0 ≤ b₀) (hb : b₀ ≤ Real.pi)
    {z : Pose} (hz : z ∈ Z C₀ a₀ b₀) (hJ : J K hm Y y ω d z ≤ κ) (k : ℕ) :
    z ∈ U K hm Y y ω d κ C₀ a₀ b₀ k := by
  have test : ∀ k c, z ∈ Cell c (a₀ / 2 ^ k) (b₀ / 2 ^ k) → Test K hm Y y ω d κ a₀ b₀ k c :=
    fun k c h => ((cell_bound hω hh (half_width_le hb0 hb k) d h).1).trans hJ
  induction k with
  | zero =>
    simp only [Z, U, mem_iUnion, exists_prop] at hz ⊢
    obtain ⟨c, hc, hzc⟩ := hz
    have hzc' : z ∈ Cell c (a₀ / 2 ^ 0) (b₀ / 2 ^ 0) := by simpa using hzc
    exact ⟨c, ⟨hc, test 0 c hzc'⟩, hzc'⟩
  | succ k ih =>
    simp only [U, mem_iUnion, exists_prop] at ih ⊢
    obtain ⟨c, hc, hzc⟩ := ih
    rw [← two_mul_half a₀ k, ← two_mul_half b₀ k] at hzc
    obtain ⟨c', hch, hzc'⟩ := children_cover hzc
    exact ⟨c', ⟨⟨c, hc, hch⟩, test (k + 1) c' hzc'⟩, hzc'⟩

/-- Proposition 8.3(a): the true pose is never discarded -/
theorem certificate (hω : ∀ i, 0 ≤ ω i) (hh : 0 ≤ hm) (hb0 : 0 ≤ b₀) (hb : b₀ ≤ Real.pi)
    {zs : Pose} (hz : zs ∈ Z C₀ a₀ b₀) (hκ : J K hm Y y ω d zs ≤ κ) :
    ∀ k, zs ∈ U K hm Y y ω d κ C₀ a₀ b₀ k :=
  mem_U_of_J_le hω hh hb0 hb hz hκ

theorem disp_tendsto (hm a b : ℝ) (w : ℂ) :
    Filter.Tendsto (fun k : ℕ => disp hm (a / 2 ^ k) (b / 2 ^ k) w) Filter.atTop (nhds 0) := by
  have h2 : Filter.Tendsto (fun k : ℕ => ((1:ℝ) / 2) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have e : ∀ (a : ℝ) (k : ℕ), a / 2 ^ k = a * (1 / 2) ^ k := by
    intro a k; rw [one_div, inv_pow]; rfl
  have hc : Continuous (fun t : ℝ => disp hm (a * t) (b * t) w) := by
    unfold disp; fun_prop
  have := (hc.tendsto 0).comp h2
  simp only [Function.comp_def] at this
  simp only [e]
  convert this using 2
  simp [disp]

/-- Proposition 8.3(b): the intersection of the enclosures is `{z ∈ Z | J_d z ≤ κ}` -/
theorem iInter_U (hω : ∀ i, 0 ≤ ω i) (hh : 0 ≤ hm) (hb0 : 0 ≤ b₀) (hb : b₀ ≤ Real.pi) :
    (⋂ k, U K hm Y y ω d κ C₀ a₀ b₀ k) = {z | z ∈ Z C₀ a₀ b₀ ∧ J K hm Y y ω d z ≤ κ} := by
  ext z
  rw [mem_iInter]
  constructor
  · intro hz
    constructor
    · have h0 := hz 0
      simp only [U, Z, mem_iUnion, exists_prop] at h0 ⊢
      obtain ⟨c, hc, hzc⟩ := h0
      exact ⟨c, hc.1, by simpa using hzc⟩
    · -- all the returns deeper than `d` are still counted with margin `d + 2 δ_k`, `k` large
      have ev : ∀ i ∈ Y, ∀ᶠ k : ℕ in Filter.atTop, d i < depth K (gp hm z (y i)) →
          d i + disp hm (a₀ / 2 ^ k) (b₀ / 2 ^ k) (y i) +
            disp hm (a₀ / 2 ^ k) (b₀ / 2 ^ k) (y i) < depth K (gp hm z (y i)) := by
        intro i _
        by_cases hi : d i < depth K (gp hm z (y i))
        · have ht := disp_tendsto hm a₀ b₀ (y i)
          have := ht.eventually (gt_mem_nhds
            (show (0:ℝ) < (depth K (gp hm z (y i)) - d i) / 2 by linarith))
          filter_upwards [this] with k hk _
          linarith
        · exact Filter.Eventually.of_forall fun k h => absurd h hi
      obtain ⟨k, hk⟩ := ((Finset.eventually_all Y).mpr ev).exists
      have hzk := hz k
      simp only [U, mem_iUnion, exists_prop] at hzk
      obtain ⟨c, hc, hzc⟩ := hzk
      have h2 := (cell_bound (K := K) (Y := Y) (y := y) hω hh (half_width_le hb0 hb k)
        (fun i => d i + disp hm (a₀ / 2 ^ k) (b₀ / 2 ^ k) (y i)) hzc).2
      refine le_trans ?_ (h2.trans (kept_test hc))
      unfold J
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨hi.1, hk i hi.1 hi.2⟩
      · intro i _ _; exact hω i
  · rintro ⟨hz, hJ⟩ k
    exact mem_U_of_J_le hω hh hb0 hb hz hJ k

/-- Proposition 8.3(c) -/
theorem enclosure_bound {F : Pose → ℝ} {N : Pose → ℝ} {c γ : ℝ} {B : Set Pose} {k : ℕ}
    (hsharp : ∀ z ∈ B, c * N z ≤ F z)
    (hγ : ∀ z ∈ B, F z - J K hm Y y ω (fun i => d i + disp hm (a₀ / 2 ^ k) (b₀ / 2 ^ k) (y i)) z ≤ γ)
    (ha0 : 0 ≤ a₀) (hb0 : 0 ≤ b₀) (hU : U K hm Y y ω d κ C₀ a₀ b₀ k ⊆ B)
    {zc : Pose} (hc : zc ∈ kept K hm Y y ω d κ C₀ a₀ b₀ k) : c * N zc ≤ κ + γ := by
  have hB : zc ∈ B := by
    apply hU
    simp only [U, mem_iUnion, exists_prop]
    refine ⟨zc, hc, ?_, ?_, ?_⟩ <;> simp <;> positivity
  have h1 := hsharp zc hB
  have h2 := hγ zc hB
  have h3 : _ ≤ κ := kept_test hc
  linarith

end Algorithm
end UAV.Bnb
end
