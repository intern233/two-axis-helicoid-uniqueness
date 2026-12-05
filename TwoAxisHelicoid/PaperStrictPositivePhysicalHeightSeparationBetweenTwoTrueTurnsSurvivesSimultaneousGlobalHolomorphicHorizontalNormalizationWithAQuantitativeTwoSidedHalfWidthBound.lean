import TwoAxisHelicoid.PaperTwoOneTurnCorrectedLogarithmicLiftsAtTheSameTrueHorizontalProjectionDifferFromThePhysicalTurnByAtMostFourTimesTheHorizontalCoordinateErrorDividedByTheTrueRadius
import TwoAxisHelicoid.PaperTheActualOneTurnHorizontalConjugateDisplacementOnTheExternalMaterialGraphIsBoundedByTheProductOfItsInitialSlopeAndItsActualSeparationSlope
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- When the two actual base points are aligned in the same normalized horizontal coordinate, their physical height difference remains between one half and three halves the original positive separation. The only size threshold involves the proven horizontal correction bound, the true height Lipschitz bound, and the actual geometric separation. -/
theorem the_actual_positive_one_turn_height_separation_survives_global_horizontal_holomorphic_coordinate_matching_with_a_two_sided_half_width_error
    (U:ℂ→ℂ)(b:ℂ)(h:ℂ→ℝ){R:ℝ}(rp:0<R)(z z' w τ:ℂ){A D L:ℝ}
    (same:materialHorizontalLogProjection R (z+τ)=materialHorizontalLogProjection R z)
    (s₁:‖b-U z‖≤‖materialHorizontalLogProjection R z‖/16)(s₂:‖b-U (z+τ)‖≤‖materialHorizontalLogProjection R (z+τ)‖/16)
    (one:z-materialNormalizedLogHorizontalShift U b R z=w)(two:z'-materialNormalizedLogHorizontalShift U b R z'=w+τ)
    (near:‖materialNormalizedLogHorizontalShift U b R z'-materialNormalizedLogHorizontalShift U b R (z+τ)‖≤‖z'-(z+τ)‖/2)
    (radial:‖U (z+τ)-U z‖≤8*A*D*‖materialHorizontalLogProjection R z‖)
    (hl:0≤L)(height:|h z'-h (z+τ)|≤L*‖z'-(z+τ)‖)
    (budget:32*L*A*D≤(h z-h (z+τ))/2)(strict:0<h z-h (z+τ)):
    0<h z-h z' ∧ (h z-h (z+τ))/2≤h z-h z' ∧ h z-h z'≤3*(h z-h (z+τ))/2:=by
  have pp:0<‖materialHorizontalLogProjection R z‖:=norm_pos_iff.mpr (mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr rp.ne'))
  have gx:=the_true_normalized_matching_points_above_two_targets_one_turn_apart_differ_from_the_exact_physical_turn_by_at_most_four_times_the_horizontal_error_over_radius U b rp z z' w τ same s₁ s₂ one two near
  have dis:‖z'-(z+τ)‖≤32*A*D:=gx.trans ((div_le_iff₀ pp).2 (by nlinarith only [radial]))
  have bnd:=height.trans (mul_le_mul_of_nonneg_left dis hl)
  have low:=le_abs_self (h z'-h (z+τ))
  have up:=neg_abs_le (h z'-h (z+τ))
  constructor
  · linarith
  constructor <;>linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_positive_one_turn_height_separation_survives_global_horizontal_holomorphic_coordinate_matching_with_a_two_sided_half_width_error
