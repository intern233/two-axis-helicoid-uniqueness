import TwoAxisHelicoid.PaperOnEverySufficientlyWideLogarithmicTubeTheRelativeSeparationOfTwoOrderedPhysicalMinimalGraphsGrowsByAtMostAnyPrescribedSmallPowerOfThePhysicalRadiusRatio
import TwoAxisHelicoid.PaperTheTrueCartesianSlopeDifferenceOfTwoSmallSlopePhysicalGraphsOnAUnitLogDiskIsBoundedLinearlyByTheirPositivePhysicalSeparationDividedByTheActualHorizontalRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex
open scoped Topology ContDiff
/-- The estimate is uniform in the length of a finite annulus and allows an
arbitrary common linear tilt of its two small-slope sheets. -/
theorem along_every_sufficiently_wide_finite_radial_strip_the_difference_of_two_actual_ordered_cartesian_slopes_decays_in_proportion_to_the_initial_sheet_separation
    : ∃ρ≥(1:ℝ),∃C>0,∀{R T:ℝ},0<R→0≤T→∀(h₁ h₂:ℂ→ℝ),
      let f:=fun z=>h₁ z/R
      let g:=fun z=>h₂ z/R
      ∀{U:Set ℂ},CMLogSeparationPair f g U →
      (∀v∈({f,g}:Set (ℂ→ℝ)),∀z∈U,ContDiffAt ℝ ∞ v z ∧ coordinateMeanCurvature (logarithmicGraph v) z=0) →
      (∀x∈Icc (0:ℝ) T,closedBall (x:ℂ) ρ⊆U) →
      ∀x∈Icc (0:ℝ) T,
       g (x:ℂ)-f (x:ℂ)≤C*(g 0-f 0)*Real.exp (x/4) ∧
       ‖materialCartesianSlopeOfLogHeight h₂ R (x:ℂ)-materialCartesianSlopeOfLogHeight h₁ R (x:ℂ)‖≤C*(g 0-f 0)*Real.exp (-(3/4)*x):=by
  obtain ⟨r,rp,growth⟩:=ordered_minimal_log_graphs_on_any_sufficiently_wide_tube_have_two_sided_relative_separation_growth_at_every_prescribed_small_exponential_rate (α:=1/4) (by norm_num)
  let H:=minimalGraphSeparationHarnackConstant^2
  let K:=2*sublinearSepSheetGradientConstant
  have hpos:0<H:=by dsimp [H];exact pow_pos (zero_lt_one.trans_le sector_harnack_constant_one_le) _
  have kpos:0<K:=by dsimp [K];exact mul_pos (by norm_num) sublinearSepSheetGradientConstant_pos
  refine ⟨max r 1,le_max_right _ _,max H (K*H),hpos.trans_le (le_max_left _ _),?_⟩
  intro R T rp₀ tp h₁ h₂ f g U pair fields room x hx
  let A:Set ℂ:=Complex.ofReal '' Icc (0:ℝ) T
  have conv:Convex ℝ A:=(convex_Icc (0:ℝ) T).linear_image Complex.ofRealCLM.toLinearMap
  have b:0∈A:=⟨0,⟨le_rfl,tp⟩,Complex.ofReal_zero⟩
  have radius(y:ℂ)(hy:y∈A):closedBall y r⊆U:=by obtain ⟨z,hz,rfl⟩:=hy;exact (closedBall_subset_closedBall (le_max_left _ _)).trans (room z hz)
  have xA:(x:ℂ)∈A:=⟨x,hx,rfl⟩
  have gr:=growth pair conv radius (x:ℂ) xA 0 b
  have gbound:g (x:ℂ)-f (x:ℂ)≤H*(g 0-f 0)*Real.exp (x/4):=by
    simpa only [H,sub_zero,Complex.norm_real,Real.norm_of_nonneg hx.1,show 1/4*x=x/4 by ring,mul_right_comm] using gr
  have x0:0<g 0-f 0:=sub_pos.mpr (pair.ordered _ (radius 0 b (mem_closedBall_self rp.le)))
  have cover:ball (x:ℂ) 1⊆U:=(ball_subset_closedBall.trans (closedBall_subset_closedBall (le_max_right _ _))).trans (room x hx)
  have slopes:=the_two_genuine_cartesian_slopes_on_an_ordered_unit_log_disk_differ_by_at_most_a_universal_constant_times_the_normalized_center_separation_divided_by_its_exponential_radius h₁ h₂ rp₀ (x:ℂ) (by
    intro v hv z hz
    have m:=cover hz
    have data:=fields v hv z m
    refine ⟨data.1,data.2,?_⟩
    change v∈({f,g}:Set (ℂ→ℝ)) at hv
    rcases Set.mem_insert_iff.mp hv with rfl|other
    · exact pair.lowSlope z m
    · rw [Set.mem_singleton_iff.mp other];exact pair.highSlope z m) (fun z hz=>pair.ordered _ (cover hz))
  refine ⟨gbound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) x0.le) (Real.exp_pos _).le),?_⟩
  apply slopes.trans
  change K*(g (x:ℂ)-f (x:ℂ))/Real.exp x≤_
  calc
    _≤K*(H*(g 0-f 0)*Real.exp (x/4))/Real.exp x:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left gbound kpos.le) (Real.exp_pos _).le
    _=K*H*(g 0-f 0)*Real.exp (-(3/4)*x):=by rw [show -(3/4)*x=x/4-x by ring,Real.exp_sub];ring
    _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) x0.le) (Real.exp_pos _).le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.along_every_sufficiently_wide_finite_radial_strip_the_difference_of_two_actual_ordered_cartesian_slopes_decays_in_proportion_to_the_initial_sheet_separation
