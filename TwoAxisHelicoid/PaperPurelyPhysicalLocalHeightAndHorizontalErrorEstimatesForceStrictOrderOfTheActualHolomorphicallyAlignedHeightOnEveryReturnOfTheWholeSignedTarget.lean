import TwoAxisHelicoid.PaperTwoOneTurnCorrectedLogarithmicLiftsAtTheSameTrueHorizontalProjectionDifferFromThePhysicalTurnByAtMostFourTimesTheHorizontalCoordinateErrorDividedByTheTrueRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- This global order test uses estimates at original physical graph points only. The normalized inverse may be any of the genuine branches already constructed from the same graph, and no geometry of a new material choice is assumed. -/
theorem physical_one_turn_height_and_horizontal_correction_estimates_on_unit_neighborhoods_force_strict_order_on_the_actual_normalized_global_lifts
    (h:ℂ→ℝ)(U:ℂ→ℂ)(b:ℂ)(G:ℂ→ℂ)(V:Set ℂ){R:ℝ}(rp:0<R)(τ:ℂ)
    (closed:∀w∈V,w+τ∈V)(per:∀z,materialHorizontalLogProjection R (z+τ)=materialHorizontalLogProjection R z)
    (one:∀w∈V,‖G w-w‖≤1/4 ∧ G w-materialNormalizedLogHorizontalShift U b R (G w)=w)
    (small:∀w∈V,∀z∈closedBall w 1,‖b-U z‖≤‖materialHorizontalLogProjection R z‖/16)
    (lip:∀w∈V,∀x∈closedBall w 1,∀y∈closedBall w 1,‖materialNormalizedLogHorizontalShift U b R x-materialNormalizedLogHorizontalShift U b R y‖≤‖x-y‖/2)
    (phys:∀w∈V,∀z∈closedBall w (1/4),(h (z+τ)<h z) ∧ ∃L:ℝ,0≤L ∧
      (∀u∈closedBall (w+τ) (1/4),|h u-h (z+τ)|≤L*‖u-(z+τ)‖) ∧
      8*L*‖U (z+τ)-U z‖≤‖materialHorizontalLogProjection R z‖*(h z-h (z+τ))):
    ∀w∈V,h (G (w+τ))<h (G w) ∧ (h (G w)-h (G w+τ))/2≤h (G w)-h (G (w+τ)):=by
  intro w hw
  have tV:=closed w hw
  let z:=G w
  let u:=G (w+τ)
  let S:=materialNormalizedLogHorizontalShift U b R
  have incl(v:ℂ):closedBall v (1/4:ℝ)⊆closedBall v 1:=closedBall_subset_closedBall (by norm_num)
  have ht:z∈closedBall w (1/4):=by rw [mem_closedBall,dist_eq_norm];exact (one w hw).1
  have hu:u∈closedBall (w+τ) (1/4):=by rw [mem_closedBall,dist_eq_norm];exact (one _ tV).1
  have ha:z+τ∈closedBall (w+τ) (1/4):=by simpa only [mem_closedBall,dist_add_right] using ht
  have slope:=lip (w+τ) tV u (incl _ hu) (z+τ) (incl _ ha)
  have close:=the_true_normalized_matching_points_above_two_targets_one_turn_apart_differ_from_the_exact_physical_turn_by_at_most_four_times_the_horizontal_error_over_radius U b rp z u w τ (per z) (small w hw z (incl _ ht)) (small _ tV _ (incl _ ha)) (one _ hw).2 (one _ tV).2 slope
  obtain ⟨order,L,hl,growth,paid⟩:=phys w hw z ht
  have Lg:=mul_le_mul_of_nonneg_left close hl
  have cost:=growth u hu
  let r:=‖materialHorizontalLogProjection R z‖
  have pos:0<r:=norm_pos_iff.mpr (mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr rp.ne'))
  have bd:L*(4*‖U (z+τ)-U z‖/r)≤(h z-h (z+τ))/2:=by
    rw [←mul_div_assoc,div_le_iff₀ pos]
    change 8*L*‖U (z+τ)-U z‖≤r*(h z-h (z+τ)) at paid
    nlinarith only [paid]
  have h₁:=cost.trans (Lg.trans bd)
  change h u<h z ∧ (h z-h (z+τ))/2≤h z-h u
  constructor <;>linarith [le_abs_self (h u-h (z+τ))]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_one_turn_height_and_horizontal_correction_estimates_on_unit_neighborhoods_force_strict_order_on_the_actual_normalized_global_lifts
