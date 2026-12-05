import TwoAxisHelicoid.PaperTheActualHorizontalCorrectionAtInfinityHasAnExactSingleValuedLogarithmicLiftWhoseExponentialRecoversPreciselyTheCorrectedHorizontalProjection
import TwoAxisHelicoid.PaperPositiveSeparationOfTwoPhysicalHeightGraphsSurvivesAlignmentAtTheSameTrueCorrectedHorizontalCoordinateWithConstructedUniqueLocalInverse
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem the_principal_logarithm_is_two_lipschitz_on_the_closed_complex_disk_of_radius_one_half_about_one
    {u v:ℂ}(hu:u∈closedBall (1:ℂ) (1/2))(hv:v∈closedBall (1:ℂ) (1/2)):‖Complex.log u-Complex.log v‖≤2*‖u-v‖:=by
  have bounds(z:ℂ)(hz:z∈closedBall (1:ℂ) (1/2)):z∈Complex.slitPlane ∧ 1/2≤‖z‖:=by
    have h:‖z-1‖≤1/2:=by simpa only [mem_closedBall,dist_eq_norm] using hz
    have s:=Complex.abs_re_le_norm (z-1)
    rw [Complex.sub_re,Complex.one_re] at s
    have d:=neg_abs_le (z.re-1)
    have re:1/2≤z.re:=by linarith
    exact ⟨Or.inl (by linarith),re.trans (Complex.re_le_norm _)⟩
  apply (convex_closedBall (1:ℂ) (1/2:ℝ)).norm_image_sub_le_of_norm_deriv_le _ _ hv hu
  · intro z hz
    exact (Complex.hasDerivAt_log (bounds z hz).1).differentiableAt
  · intro z hz
    rw [(Complex.hasDerivAt_log (bounds z hz).1).deriv,norm_inv]
    exact (inv_le_comm₀ (by linarith [(bounds z hz).2]) (by norm_num)).2 (by simpa using (bounds z hz).2)
/-- At two physical logarithmic coordinates with identical projection the displacement of the normalized logarithmic shifts is controlled by their actual horizontal correction difference, divided by their common true radius. The global normalization cancels exactly. -/
theorem two_points_over_the_same_true_projected_base_have_normalized_logarithmic_shift_difference_at_most_twice_their_true_horizontal_difference_over_radius
    (U:ℂ→ℂ)(b:ℂ){R:ℝ}(rp:0<R)(z z':ℂ)
    (same:materialHorizontalLogProjection R z=materialHorizontalLogProjection R z')
    (s₁:‖b-U z‖≤‖materialHorizontalLogProjection R z‖/16)(s₂:‖b-U z'‖≤‖materialHorizontalLogProjection R z'‖/16):
    ‖materialNormalizedLogHorizontalShift U b R z'-materialNormalizedLogHorizontalShift U b R z‖≤
      2*‖U z'-U z‖/‖materialHorizontalLogProjection R z‖:=by
  let q:=materialHorizontalLogProjection R z
  have qp:0<‖q‖:=norm_pos_iff.mpr (mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr rp.ne'))
  have inball(v:ℂ)(bound:‖b-v‖≤‖q‖/16):1+(b-v)/q∈closedBall (1:ℂ) (1/2):=by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_div,div_le_iff₀ qp]
    linarith
  change ‖-Complex.log (1+(b-U z')/materialHorizontalLogProjection R z')-(-Complex.log (1+(b-U z)/q))‖≤_
  rw [←same] at s₂ ⊢
  have v:=the_principal_logarithm_is_two_lipschitz_on_the_closed_complex_disk_of_radius_one_half_about_one (inball (U z') s₂) (inball (U z) s₁)
  have eq:(1+(b-U z')/q)-(1+(b-U z)/q)= -(U z'-U z)/q:=by ring
  rw [eq,norm_div,norm_neg] at v
  rw [neg_sub_neg,norm_sub_rev]
  exact v.trans_eq (by ring)
/-- For two already constructed true normalized inverse points separated by a deck period in the target, compare them directly in the log sheet. Their discrepancy from that exact deck period is bounded by the genuine one-turn displacement of the physical projection coordinates. -/
theorem the_true_normalized_matching_points_above_two_targets_one_turn_apart_differ_from_the_exact_physical_turn_by_at_most_four_times_the_horizontal_error_over_radius
    (U:ℂ→ℂ)(b:ℂ){R:ℝ}(rp:0<R)(z z' w τ:ℂ)
    (same:materialHorizontalLogProjection R (z+τ)=materialHorizontalLogProjection R z)
    (s₁:‖b-U z‖≤‖materialHorizontalLogProjection R z‖/16)(s₂:‖b-U (z+τ)‖≤‖materialHorizontalLogProjection R (z+τ)‖/16)
    (one:z-materialNormalizedLogHorizontalShift U b R z=w)(two:z'-materialNormalizedLogHorizontalShift U b R z'=w+τ)
    (near:‖materialNormalizedLogHorizontalShift U b R z'-materialNormalizedLogHorizontalShift U b R (z+τ)‖≤‖z'-(z+τ)‖/2):
    ‖z'-(z+τ)‖≤4*‖U (z+τ)-U z‖/‖materialHorizontalLogProjection R z‖:=by
  let S:=materialNormalizedLogHorizontalShift U b R
  have close:=two_points_over_the_same_true_projected_base_have_normalized_logarithmic_shift_difference_at_most_twice_their_true_horizontal_difference_over_radius U b rp z (z+τ) same.symm s₁ s₂
  have eq:z'-(z+τ)=S z'-S z:=by linear_combination (norm:=abel) two-one
  have bd:=norm_sub_le_norm_sub_add_norm_sub (S z') (S (z+τ)) (S z)
  change ‖S z'-S (z+τ)‖≤_ at near
  change ‖S (z+τ)-S z‖≤_ at close
  rw [←eq] at bd
  rw [div_eq_mul_inv] at close ⊢
  nlinarith only [bd,close,near]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_true_normalized_matching_points_above_two_targets_one_turn_apart_differ_from_the_exact_physical_turn_by_at_most_four_times_the_horizontal_error_over_radius
