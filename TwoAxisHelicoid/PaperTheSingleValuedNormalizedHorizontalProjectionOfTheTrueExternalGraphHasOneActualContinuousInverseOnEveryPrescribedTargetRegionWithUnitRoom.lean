import TwoAxisHelicoid.PaperEveryUniformlySmallCorrectedLogarithmicProjectionHasOneActualContinuousInverseOnItsWholeTargetDomainWithEachLiftCloseToItsOwnPrescribedBasePoint
import TwoAxisHelicoid.PaperTheTrueNormalizedHorizontalLogarithmicProjectionShiftHasOperatorNormBelowOneHalfOnEveryActualQuarterSlopeAndOneSixteenthDisplacementWindow
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- The full material graph, on any target with unit room, has an actual continuous inverse in the global holomorphic horizontal normalization. It returns the exact exponential base value and is locally two-Lipschitz in the true unwrapped coordinate. -/
theorem the_material_normalized_horizontal_log_projection_has_a_unique_actual_continuous_inverse_near_each_target_point_on_the_entire_prescribed_domain
    (U p:ℂ→ℂ)(b:ℂ){R:ℝ}(rp:0<R)(V:Set ℂ)
    (hyp:∀w∈V,∀z∈closedBall w 1,‖b-U z‖≤‖materialHorizontalLogProjection R z‖/16 ∧ ‖p z‖≤1/4 ∧ DifferentiableAt ℝ U z ∧
      ∀v,fderiv ℝ U z v=horizontalGraphConjugateError (p z) (v*materialHorizontalLogProjection R z)):
    let E:=materialHorizontalLogProjection R
    let S:=materialNormalizedLogHorizontalShift U b R
    ∃G:ℂ→ℂ,ContinuousOn G V ∧ (∀w∈V,G w-S (G w)=w ∧ E (G w)-U (G w)+b=E w ∧
      ‖G w-w‖≤2*‖S w‖ ∧ ‖G w-w‖≤1/4 ∧ ∀q∈closedBall w 1,q-S q=w→q=G w) ∧
      (∀w∈V,∀u∈V,‖u-w‖≤1/2→‖G u-G w‖≤2*‖u-w‖) ∧
      ∀w∈V,∀x∈closedBall w 1,∀y∈closedBall w 1,‖S x-S y‖≤‖x-y‖/2:=by
  let E:=materialHorizontalLogProjection R
  let S:=materialNormalizedLogHorizontalShift U b R
  have all(w:ℂ)(hw:w∈V)(x:ℂ)(hx:x∈closedBall w 1):DifferentiableAt ℝ S x ∧ ‖fderiv ℝ S x‖≤1/2:=by
    obtain ⟨pos,ps,du,law⟩:=hyp w hw x hx
    exact at_any_one_sixteenth_displacement_and_quarter_slope_seed_the_normalized_horizontal_logarithmic_shift_is_differentiable_with_half_lipschitz_differential U b rp x (p x) pos ps du law
  have lip(w:ℂ)(hw:w∈V)(x:ℂ)(hx:x∈closedBall w 1)(y:ℂ)(hy:y∈closedBall w 1):‖S x-S y‖≤‖x-y‖/2:=by
    have le:=(convex_closedBall w (1:ℝ)).norm_image_sub_le_of_norm_fderiv_le (fun z hz=>(all w hw z hz).1) (fun z hz=>(all w hw z hz).2) hy hx
    linarith
  have small(w:ℂ)(hw:w∈V):‖S w‖≤1/8:=(the_logarithmic_lift_of_the_actual_normalized_horizontal_coordinate_has_exact_exponential_and_small_displacement U b rp w (hyp w hw w (mem_closedBall_self (by norm_num))).1).2.2.2.1
  obtain ⟨G,cont,loc,bilin⟩:=a_small_logarithmic_projection_perturbation_on_the_unit_neighborhoods_of_an_arbitrary_target_has_a_single_continuous_true_inverse_with_local_two_lipschitz_control S V small lip
  refine ⟨G,cont,?_,bilin,lip⟩
  intro w hw
  obtain ⟨inv,near,uniq⟩:=loc w hw
  have quarter:‖G w-w‖≤1/4:=by linarith [small w hw]
  have gw:G w∈closedBall w 1:=by rw [mem_closedBall,dist_eq_norm];linarith
  have exactEq:= (the_logarithmic_lift_of_the_actual_normalized_horizontal_coordinate_has_exact_exponential_and_small_displacement U b rp (G w) (hyp w hw _ gw).1).2.2.2.2
  change E (G w-S (G w))=E (G w)-U (G w)+b at exactEq
  rw [inv] at exactEq
  exact ⟨inv,exactEq.symm,near,quarter,uniq⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_material_normalized_horizontal_log_projection_has_a_unique_actual_continuous_inverse_near_each_target_point_on_the_entire_prescribed_domain
