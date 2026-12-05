import TwoAxisHelicoid.PaperInEveryUnmarkedRawEndBlowdownAnAdditionalCentralCurvatureSingularityForcesTheHeightOfItsTruePlaneToBeIsolatedAmongAllGenuineFlatHeights
import TwoAxisHelicoid.PaperEverySmallBallAboutANonzeroTrueSingularityRealizesAPhysicalOpenIntervalOfExactMaterialHeights

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- Each sufficiently small nonzero height near the collapsed topology is
realized at an actual regular point within the prescribed ball. The entire
intervening two-sided open band has no other singular height or flat plane. -/
theorem any_additional_central_singularity_of_an_unmarked_original_blowdown_fills_a_two_sided_open_flat_height_gap_with_regular_material_inside_each_of_its_spatial_balls
    (s:PaperSurface) (core:s.carrier) {a:ℕ→ℝ} (D:RawEndLimit s a) {m p:E3}
    (central:IsFlatBlowdownPlane D.atlas m 0) (ps:p∈D.P) (nz:p≠0) (ph:inner ℝ p m=0)
    (R:ℝ) (rp:0<R) :
    ∃δ>0,∀h:ℝ,0 < |h| → |h| ≤ δ →
      (¬IsFlatBlowdownPlane D.atlas m h) ∧ (∀w∈D.P,inner ℝ w m≠h) ∧
       ∃y∈D.L \ D.P,y∈ball p R ∧ inner ℝ y m=h := by
  obtain ⟨gap,gp,clear⟩ := a_nonzero_curvature_singularity_on_the_true_central_plane_of_an_unmarked_original_blowdown_forces_its_flat_height_to_be_isolated_among_all_true_flat_heights s core D central ps nz ph
  obtain ⟨r,rp',_,fill⟩:=the_physical_support_and_every_sufficiently_late_original_surface_fill_a_height_interval_in_any_ball_about_a_nonzero_singularity s D.atlas.positive D.shrinks D.outside nz (D.singular p ps) m central.1 rp
  have eq := (in_every_unmarked_original_blowdown_every_flat_height_is_a_singular_height_and_each_nonzero_flat_plane_has_exactly_one_curvature_singularity s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside core D.lClosed D.origin central).1
  refine ⟨min (gap/2) r,lt_min (half_pos gp) rp',?_⟩
  intro h hp small
  have noflat := clear h hp ((small.trans (min_le_left _ _)).trans_lt (half_lt_self gp))
  have nosing (w:E3) (ws:w∈D.P) (wh:inner ℝ w m=h) : False := by
    apply noflat
    change h∈{t : ℝ | IsFlatBlowdownPlane D.atlas m t}
    rw [eq]
    exact ⟨w,ws,wh⟩
  obtain ⟨y,ys,yr,yh⟩:=fill h (abs_le.mp (small.trans (min_le_right _ _)))
  have height : inner ℝ y m=h := by simpa only [inner_sub_left,ph,sub_zero] using yh
  exact ⟨noflat,nosing,⟨y,⟨ys,fun bad=>nosing y bad height⟩,yr,height⟩⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_additional_central_singularity_of_an_unmarked_original_blowdown_fills_a_two_sided_open_flat_height_gap_with_regular_material_inside_each_of_its_spatial_balls
