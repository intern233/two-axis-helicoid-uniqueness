import TwoAxisHelicoid.PaperEveryFiniteTwoSidedLogarithmicWindowOfASufficientlyShallowNonflatExteriorPrimarySeedHasAnActualOrderedMinimalHeightGraphOnItsEntireInterior
import TwoAxisHelicoid.PaperAUniversalFixedAngularWidthIsEnoughForTheSeparationOfTwoOrderedActualMinimalLogarithmicGraphsToGrowByAtMostTheFourthRootOfTheirRadiusRatioAlongAnyRadialSegment
set_option maxHeartbeats 1100000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem the_actual_height_on_each_whole_finite_logarithmic_disk_of_a_shallow_nonflat_primary_leaf_is_bounded_by_one_universal_constant_times_exp_of_one_quarter_the_log_distance_from_its_seed
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {L:ℝ}(lp:0<L):
    let P:=concentrationPlaneProjection flat.1
    ∃B>0,∃d>0,∀y∈D.L\D.P,B<‖P y‖ → ¬IsFlatBlowdownPlane D.atlas n (inner ℝ y n) →
      inner ℝ y n∈Ioo (0:ℝ) (d*‖P y‖) →
      ∃G:ℂ→E3,G 0=y ∧ ContinuousOn G (closedBall 0 L) ∧
        ∀z∈closedBall (0:ℂ) L,G z∈D.atlas.leaf y ∧ P (G z)=Complex.exp z*P y ∧
          inner ℝ (G z) n∈Ioc (0:ℝ) (minimalGraphSeparationHarnackConstant^2*Real.exp (‖z‖/4)*inner ℝ y n) := by
  intro P
  obtain ⟨W,wp,grow⟩:=a_universal_fixed_width_of_logarithmic_disks_controls_the_separation_of_two_ordered_actual_minimal_graphs_along_an_arbitrarily_long_radial_segment_by_the_fourth_root_of_its_physical_radius_ratio
  let T:=L+W+1
  have tp:0<T:=by dsimp only [T];positivity
  let K:Set ℂ:=closedBall 0 T
  have zero:(0:ℂ)∈K:=mem_closedBall_self tp.le
  have lower(z:ℂ)(zk:z∈K):-T≤z.re:=by
    have normz:‖z‖≤T:=by simpa only [K,mem_closedBall,dist_zero_right] using zk
    linarith only [(abs_le.mp (Complex.abs_re_le_norm z)).1,normz]
  obtain ⟨B,bp,d,dp,draw⟩:=every_finite_logarithmic_window_about_a_shallow_nonflat_exterior_seed_carries_its_same_physical_leaf_height_as_a_genuine_ordered_minimal_graph_on_the_whole_interior D flat normal (isCompact_closedBall _ _) zero tp.le lower
  refine ⟨B,bp,d,dp,?_⟩
  intro y yr far nf hy
  let b:=Complex.log (P y)
  obtain ⟨Y,yb,cy,props,pair⟩:=draw y yr far nf hy
  have eb:Complex.exp b=P y:=Complex.exp_log (norm_pos_iff.mp (bp.trans far))
  have narrow:closedBall (0:ℂ) L⊆K:=closedBall_subset_closedBall (by dsimp only [T];linarith)
  have shift(z:ℂ):z+b-b=z:=add_sub_cancel_right z b
  refine ⟨fun z=>Y (z+b),by simpa only [zero_add] using yb,cy.comp (continuous_id.add continuous_const).continuousOn (fun z hz=>by change z+b-b∈K;rw [shift];exact narrow hz),?_⟩
  intro z hz
  have zk:z+b-b∈K:=by rw [shift];exact narrow hz
  obtain ⟨leaf,proj,pos⟩:=props (z+b) zk
  have balls(q:ℂ)(hq:q∈closedBall b L):closedBall q W⊆(fun z=>z-b) ⁻¹' interior K:=by
    intro u hu
    have small:dist u b<T:=lt_of_le_of_lt (dist_triangle u q b) (by dsimp only [T];linarith only [mem_closedBall.mp hu,mem_closedBall.mp hq])
    apply (interior_maximal ball_subset_closedBall isOpen_ball)
    simpa only [mem_ball,dist_zero_right,←dist_eq_norm] using small
  have atz:z+b∈closedBall b L:=by simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_right,sub_zero] using hz
  have est:=grow pair (convex_closedBall b L) balls atz (mem_closedBall_self lp.le)
  have length:‖b-(z+b)‖=‖z‖:=by rw [show b-(z+b)=-z by abel,norm_neg]
  change inner ℝ (Y (z+b)) n-0 ≤ minimalGraphSeparationHarnackConstant^2*Real.exp (‖b-(z+b)‖/4)*(inner ℝ (Y b) n-0) at est
  rw [sub_zero,sub_zero,length,yb] at est
  exact ⟨leaf,by simpa only [Complex.exp_add,eb] using proj,pos,est⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_height_on_each_whole_finite_logarithmic_disk_of_a_shallow_nonflat_primary_leaf_is_bounded_by_one_universal_constant_times_exp_of_one_quarter_the_log_distance_from_its_seed
