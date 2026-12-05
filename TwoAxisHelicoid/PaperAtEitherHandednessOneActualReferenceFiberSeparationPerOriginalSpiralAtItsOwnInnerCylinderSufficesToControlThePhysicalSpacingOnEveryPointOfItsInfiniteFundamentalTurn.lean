import TwoAxisHelicoid.PaperAtEitherSpiralHandednessTheActualOrderedFullTurnVerticalSeparationOfTheOriginalMinimalGraphGivesTheRequiredPositiveTrueMinimalPairAndItsAngularSpeedIsUnchangedInMagnitude
import TwoAxisHelicoid.PaperTheActualFullTurnGapAtOneSpecifiedReferenceAngleOnAnInnerCylinderPaysEveryTrueSeparationLowerBoundNeededOnTheEntireInfiniteFundamentalLogarithmicTurnAtAnyChosenPositiveRadialPower
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology ContDiff
theorem one_actual_unsigned_fiber_separation_at_one_angle_of_its_own_inner_cylinder_controls_the_physical_turn_gap_of_either_handedness_on_the_entire_buffered_basic_turn
    {β:ℝ}(bp:0<β):∃ρ C:ℝ,0<ρ ∧ 0<C ∧ ∀(s:Bool)(h:ℂ→ℝ)(V:Set ℂ)(r y:ℝ),
    let T:=2*Real.pi
    let K:={z:ℂ|r≤z.re ∧ z.im∈Icc y (y+T)}
    let q:ℂ:=⟨r,y⟩
    let gap(z:ℂ):=|h (z+T • I)-h z|
    IsOpen V → (∀z∈K,closedBall z ρ⊆V) →
    (∀z∈V,∀w∈({z,z+T • I}:Set ℂ),ContDiffAt ℝ ∞ h w ∧ coordinateMeanCurvature (logarithmicGraph h) w=0 ∧ sublinearSepGradSq h w≤Real.exp (2*w.re)/4) →
    (∀z∈V,if s then h z<h (z+T • I) else h (z+T • I)<h z) →
    0<gap q ∧ ∀z∈K,(C*gap q)*Real.exp (-β*(z.re-r))≤gap z:=by
  obtain ⟨ρ,C,rp,cp,bound⟩:=one_reference_separation_on_the_inner_cylinder_at_one_angle_controls_the_whole_ordered_true_separation_from_below_on_an_infinite_buffered_fundamental_turn_at_any_prescribed_radial_power bp
  refine ⟨ρ,C,rp,cp,?_⟩
  intro s h V r y T K q gap op tube jet order
  let g:=verticallyOrientedPhysicalLogHeight s h
  obtain ⟨pair,eq,_⟩:=the_two_actual_spiral_handednesses_both_yield_a_genuine_ordered_minimal_pair_with_gap_exactly_the_absolute_physical_turn_jump_and_the_same_absolute_angular_velocity s h V op T jet order
  have qk:q∈K:=⟨le_rfl,le_rfl,by change y≤y+2*Real.pi;linarith only [Real.pi_pos]⟩
  have inc(z:ℂ)(hz:z∈K):z∈V:=tube z hz (mem_closedBall_self rp.le)
  have eq'(z:ℂ)(hz:z∈K):g (z+T • I)-g z=gap z:=eq z (inc z hz)
  refine ⟨eq' q qk ▸ sub_pos.mpr (pair.ordered q (inc q qk)),?_⟩
  intro z hz
  rw [←eq' q qk,←eq' z hz]
  exact bound g (fun t=>g (t+T • I)) V r y pair tube z hz
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_actual_unsigned_fiber_separation_at_one_angle_of_its_own_inner_cylinder_controls_the_physical_turn_gap_of_either_handedness_on_the_entire_buffered_basic_turn
