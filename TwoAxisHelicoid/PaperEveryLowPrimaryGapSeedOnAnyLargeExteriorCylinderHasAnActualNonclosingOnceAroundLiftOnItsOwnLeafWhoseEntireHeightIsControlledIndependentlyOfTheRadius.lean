import TwoAxisHelicoid.PaperEveryNormalizedExteriorProjectionPathLiftsOnTheSamePositivePrimaryLeafWithOneMultiplicativeHeightBoundSimultaneouslyOnAllSufficientlyLargeCylinders
import TwoAxisHelicoid.PaperEveryClosedLiftOfTheStandardPositiveAngularTurnOnALargePrimaryCylinderSurroundingATrueNonzeroCentralPunctureMustRiseADefiniteAmount
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Low seeds on arbitrarily large cylinders have a nonclosing turn;
the uniform height factor holds on the full lifted path. -/
theorem every_sufficiently_low_nonflat_positive_primary_point_on_every_large_exterior_cylinder_has_an_actual_nonclosed_single_turn_whose_height_is_controlled_by_its_start
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){w n:E3}
    (ws:w∈D.P)(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    (P:E3→L[ℝ]ℂ)(pn:∀v,‖P v‖≤‖v‖)(split:∀v,‖v‖≤‖P v‖+|inner ℝ v n|):
    ∃B>0,∃A≥(1:ℝ),∃d>0,∀y∈D.L\D.P,B<‖P y‖ → inner ℝ y n∈Ioo (0:ℝ) d →
    ¬IsFlatBlowdownPlane D.atlas n (inner ℝ y n) →
    ∃γ:C(unitInterval,E3),γ 0=y ∧ γ 1≠y ∧ ∀t,γ t∈D.atlas.leaf y ∧
      P (γ t)=orientationRay (t.val:OrientationCircle)*P y ∧ inner ℝ (γ t) n≤A*inner ℝ y n := by
  let β:C(unitInterval,ℂ):=⟨fun t=>orientationRay (t.val:OrientationCircle),orientationRay_continuous.comp ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_subtype_val)⟩
  have base:β 0=1:=by simp [β,orientationRay,orientationCircleHomeomorph,AddCircle.homeomorphCircle_apply]
  obtain ⟨R,rp,all⟩:=every_normalized_exterior_path_lifts_on_any_sufficiently_low_positive_primary_first_merger_leaf_with_one_height_factor_independent_of_its_physical_radius D flat P pn split
  obtain ⟨A,a1,δ,dp,lift⟩:=all β base (fun u=>(orientationRay_norm _).ge)
  obtain ⟨ε,ep,rose⟩:=a_closed_lift_of_the_actual_once_traversed_angular_path_on_a_far_primary_cylinder_reaches_a_uniform_positive_height_around_a_nonzero_central_singularity
  let r:=‖w‖/2
  have pr:0<r:=half_pos (norm_pos_iff.mpr nz)
  let B:=max R (r+‖P w‖)
  let d:=min (δ*R) (ε*r/A)
  have ap:0<A:=zero_lt_one.trans_le a1
  refine ⟨B,rp.trans_le (le_max_left _ _),A,a1,d,lt_min (mul_pos dp rp) (div_pos (mul_pos ep pr) ap),?_⟩
  intro y yr far yh gap
  have large:R<‖P y‖:=(le_max_left _ _).trans_lt far
  have small:inner ℝ y n<δ*‖P y‖:=(yh.2.trans_le (min_le_left _ _)).trans (mul_lt_mul_of_pos_left large dp)
  obtain ⟨γ,sy,along⟩:=lift y yr large ⟨yh.1,small⟩
  refine ⟨γ,sy,?_,along⟩
  intro closed
  obtain ⟨t,too⟩:=rose D ws nz wh flat P pn split r pr le_rfl y yr ((le_max_right _ _).trans_lt far) yh.1 gap γ sy closed (fun t=>⟨(along t).1,(along t).2.1⟩)
  have low:= (lt_div_iff₀ ap).mp (yh.2.trans_le (min_le_right (δ*R) (ε*r/A)))
  exact (by simpa only [mul_comm A] using (along t).2.2 : inner ℝ (γ t) n≤ inner ℝ y n*A).not_gt (low.trans_le too)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_sufficiently_low_nonflat_positive_primary_point_on_every_large_exterior_cylinder_has_an_actual_nonclosed_single_turn_whose_height_is_controlled_by_its_start
