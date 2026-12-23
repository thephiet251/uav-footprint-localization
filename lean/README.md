# Lean 4 check of "A Free-Space Variational Principle for UAV Localization ..."

Mathlib is pinned in `lakefile.toml` (commit 4181b62d). Build: `lake exe cache get` (optional) then `lake build`.
74 theorems, no `sorry`; every theorem depends only on propext, Classical.choice, Quot.sound.

| Paper | Lean | File |
|---|---|---|
| Lemma 2.3 (all three equalities) | invisible_iff_proj, invisible_iff, iUnion_smul_eq_convexHull | Projection, Shadow |
| Sec 2.2, central projection (higher slices give larger images) | proj_ratio_strictMonoOn, proj_ratio_zero, norm_proj_sub | Projection |
| Lemma 2.4(a),(b) | facing_not_shadow, back_in_shadow | Shadow |
| Prop 3.2(a),(b) | freeJ_nonneg, freeJ_true, freeJ_mono_set | Functional |
| Prop 3.3(b) | altitude_blind | Shadow |
| Thm 4.3, fibre step E_1 | fibre_one_sided | Fibre |
| Thm 5.1 | sharp_iff, sharp_of_gt | Sharp |
| Thm 5.2 | stability | Sharp |
| Cor 5.3(a) | freeJ_symmDiff, errors_returns | Functional |
| Prop 5.4 | strict_min_of_perturbation, strict_min_of_lipschitz | Sharp |
| Cor 6.1 (full, incl. Farkas) | affine_nonneg_iff, integral_negPart_affine_eq_zero_iff, exists_dual_ne_zero, posSpan_iff, sharp_iff_posSpan | Polygon, Farkas, PolygonSharp |
| Ex 6.2 | plaza_bound, plaza_sigma | Examples |
| Ex 6.3 | canyon_not_span, canyon_translate | Examples |
| Lemma 7.1 | obstructed_iff_obst, visible_iff_obst, Visible.mono_* | Obstacle |
| Lemma 7.3 | face_of_pos, face_of_neg, face_of_zero | Obstacle |
| Thm 7.4, Step 3 fibre | fibre_two_sided | Fibre |
| Cor 7.5 | integral_abs_affine_eq_zero_iff, joint_sharp_iff | Joint |
| Thm 7.6 (joint stability) | misfit_pointwise, misfit_symmDiff, joint_stability | Joint, Functional |
| Sec 8, depth function | depth_le_add, depth_eq_zero_iff | BranchBound |
| Lemma 8.1 | margin | BranchBound |
| Sec 8.1, measured altitude, ground returns kept, map errors | altitude, ground_accepted, depth_map_error | BranchBound |
| Lemma 8.2 (both inequalities) | norm_gp_sub, cell_bound | BranchBound |
| Prop 8.3(a) | certificate | BranchBound |
| Prop 8.3(b), the enclosures decrease and their intersection | U_succ_subset, iInter_U | BranchBound |
| Prop 8.3(c) | enclosure_bound | BranchBound |

Cor 6.1 is verified from the polygonal form of σ (sum over segments of weighted
negative parts of affine functions); the passage from the line integral over Γ to that
form is a change of variables along each segment.

Not formalised: Prop 3.2(c), Prop 3.3(a),(c), Prop 4.2, reduction of Thms 4.3 and 7.4 to fibres
(collars, Fubini, junction estimates), Cor 5.3(b) beyond the stability step,
Cor 5.3(c) (BV mollifier), Ex 5.5, Cor 6.4, Remarks 5.6 and 7.7,
Hausdorff convergence in Prop 8.3(b), and the estimate of γ_k and the cost after Prop 8.3.

## Fidelity notes (how the Lean statements relate to the paper)

- Thm 5.1: Lean proves (i)⇔(ii) for any continuous positively homogeneous σ; (ii)⇔(iii)
  is proved only in the polygonal case (Cor 6.1, `sharp_iff_posSpan`).
- Lemma 7.1: the equivalence is proved with "for all q in [p,x]∩K" instead of a maximum,
  so the attainment of the maximum (upper semicontinuity of H) is not formalised.
- Lemma 7.3: the face computation of the shadow polygon is formalised; the classification
  of its edges (facing, lateral through silhouette vertices, back images) is not.
- Thms 4.3, 7.4, Cor 6.1, Cor 7.5: the leading terms are taken in the stated form (fibre
  estimates and the polygonal sums); the reduction of the area integrals to these forms
  is not formalised.
- Cor 5.3(a): the bound is proved with ∫_{Ỹ∆Y} w; the final step ≤ ‖w‖∞ |Ỹ∆Y| is omitted.
- Extra hypotheses in Lean that the paper leaves implicit: e ≥ 0 in the fibre lemmas,
  h > 0 in `norm_proj_sub`.
- Lemma 8.1: the first point (q, η) met by a ray is given by its formula, and the geometric
  fact used in the proof (if q is interior to a footprint, then η is at least the height of
  the building) is a hypothesis, `roof`; `H` stands for the smallest height.
- Section 8: the plane is ℂ, the rotation is multiplication by exp(iφ), the scan is a finite
  index set, and the weights are assumed nonnegative (positive in the paper). The kept cells
  are defined recursively, as in Algorithm 1; floating-point arithmetic is not modelled.
