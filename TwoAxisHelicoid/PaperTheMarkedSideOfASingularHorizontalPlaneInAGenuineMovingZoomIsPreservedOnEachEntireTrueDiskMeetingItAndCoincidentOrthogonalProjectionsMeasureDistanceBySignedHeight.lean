import TwoAxisHelicoid.PaperOnEveryGenuineIntermediateZoomAtAFirstMergerWithNoPositiveSecondaryUnitSingularityEveryPositiveLeafHasNonconstantHeightAndOnlyOriginSingularAccumulation
import TwoAxisHelicoid.PaperTheEntireRegularParameterDiskOfAnyGenuineMovingOriginalZoomStaysInItsCenterLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem points_with_the_same_orthogonal_plane_projection_are_separated_by_exactly_the_difference_of_their_signed_heights
    {n:E3}(unit:‖n‖=1){v w:E3}(eq:concentrationPlaneProjection unit v=concentrationPlaneProjection unit w):
    dist v w=|inner ℝ n v-inner ℝ n w|:=by
  let a:=inner ℝ v n-inner ℝ w n
  have identical:v=w+a • n:=by
    apply plane_projection_and_height_separate_points unit
    · rw [map_add,map_smul,(concentrationPlaneProjection_properties unit).2.1,smul_zero,add_zero]
      exact eq
    · rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,unit]
      dsimp only [a]
      ring
  calc
    dist v w=‖a • n‖:=by rw [dist_eq_norm,identical,add_sub_cancel_left]
    _=|inner ℝ n v-inner ℝ n w|:=by rw [norm_smul,unit,mul_one,Real.norm_eq_abs];dsimp only [a];rw [real_inner_comm n v,real_inner_comm n w]
theorem on_every_genuine_concentrating_first_merger_zoom_each_true_disk_with_positive_center_stays_strictly_positive_on_its_entire_actual_conformal_parameter_disk
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (c:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (c i))
    let b:=fun i=>a i/t i
    let H:=fun v:E3=>inner ℝ n v
    Tendsto o (D.l:Filter ℕ) (𝓝 w) →
    Tendsto (fun i=>t i*surfaceCurvatureScale (fun v=>a i • s.position v) (c i)) (D.l:Filter ℕ) atTop →
    ∀G:CenteredOriginalLimitDisk s c b D.l,0<H (coordinateToEuclidean (G.position 0)) →
      ∀z∈ball (0:ℂ) G.radius,0<H (coordinateToEuclidean (G.position z)):=by
  intro o b H here hot G center z iz
  let S:=secondaryMaterialSingularSet s c a t D.l
  have origin:(0:E3)∈S:=by
    intro ε ep K
    filter_upwards [hot.eventually (eventually_gt_atTop K)] with i big
    exact ⟨c i,by simpa only [sub_self,smul_zero,dist_self] using ep,big⟩
  have classify:=every_actual_centered_disk_of_a_concentrating_intermediate_first_merger_zoom_is_horizontal_at_a_singular_height_or_lies_in_one_regular_gap_crossing_every_affine_direction_locally D nz wh flat normal c tp tz here hot G
  have zero:(0:ℂ)∈ball (0:ℂ) G.radius:=mem_ball_self G.positive
  rcases classify with ⟨p,_,constant⟩|⟨side,_⟩
  · rw [show H (coordinateToEuclidean (G.position z))=H p from constant z iz,←show H (coordinateToEuclidean (G.position 0))=H p from constant 0 zero]
    exact center
  · have h0:H 0=0:=inner_zero_right _
    rcases side 0 origin with left|right
    · exact False.elim (center.asymm (h0 ▸ left 0 zero))
    · exact h0 ▸ right z iz
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.points_with_the_same_orthogonal_plane_projection_are_separated_by_exactly_the_difference_of_their_signed_heights
#print axioms TwoAxisHelicoid.Paper.on_every_genuine_concentrating_first_merger_zoom_each_true_disk_with_positive_center_stays_strictly_positive_on_its_entire_actual_conformal_parameter_disk
