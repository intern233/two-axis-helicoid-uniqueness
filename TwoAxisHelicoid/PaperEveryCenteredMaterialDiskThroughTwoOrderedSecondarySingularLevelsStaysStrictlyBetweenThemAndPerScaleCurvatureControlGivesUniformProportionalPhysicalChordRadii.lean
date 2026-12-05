import TwoAxisHelicoid.PaperAnyActualLimitDiskMeetingAPuncturedGenuineHorizontalFlatLevelLiesEntirelyInThatPlaneEvenWhenItsOnlySpecifiedContactIsTheExceptionalSingularPoint
import TwoAxisHelicoid.PaperOneTrueSpatialCurvatureWindowOfTheMovingOriginalMaterialYieldsUniformCommonFilterMinimalLimitDisksWithOneRadiusAndPhysicalChordConstantsAtAllItsMarks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff

theorem every_centered_material_disk_whose_center_is_strictly_between_two_true_secondary_singular_levels_stays_strictly_between_them_on_its_entire_domain
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let H:=fun y:E3=>inner ℝ n y
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∀lo∈S,∀hi∈S,∀Q:CenteredOriginalLimitDisk s p b D.l,
      let F:=fun z=>coordinateToEuclidean (Q.position z)
      H (F 0)∈Ioo (H lo) (H hi) → ∀v∈ball (0:ℂ) Q.radius,H (F v)∈Ioo (H lo) (H hi) := by
  intro o b S H here lo low hi high Q F center
  have in0:(0:ℂ)∈ball 0 Q.radius:=mem_ball_self Q.positive
  have never(z:E3)(zs:z∈S)(at0:H (F 0)≠H z)(v:ℂ)(iv:v∈ball 0 Q.radius):H (F v)≠H z:=by
    intro hits
    exact at0 (a_true_immersed_centered_limit_disk_meeting_a_plane_covered_by_flat_germs_away_from_one_point_is_entirely_in_that_plane
      (fun i=>div_pos (D.marks.positive i) (tp i)) Q n z iv hits
      (at_every_actual_secondary_curvature_singularity_of_a_first_merger_genuine_horizontal_minimal_limit_germs_fill_its_whole_punctured_affine_plane
        D nz wh flat normal p tp tz here z zs) 0 in0)
  have ct:ContinuousOn (fun z=>H (F z)) (ball (0:ℂ) Q.radius):=continuous_const.continuousOn.inner
    (coordinateToEuclidean.continuous.comp_continuousOn Q.analytic.continuousOn)
  have con:=(convex_ball (0:ℂ) Q.radius).isPreconnected
  intro v inside
  constructor
  · by_contra! small
    obtain ⟨u,iu,eq⟩:=con.intermediate_value inside in0 ct (show H lo∈Icc (H (F v)) (H (F 0)) from ⟨small,center.1.le⟩)
    exact never lo low center.1.ne' u iu eq
  · by_contra! big
    obtain ⟨u,iu,eq⟩:=con.intermediate_value in0 inside ct (show H hi∈Icc (H (F 0)) (H (F v)) from ⟨center.2.le,big⟩)
    exact never hi high center.2.ne u iu eq

/-- Curvature control in a ball of radius twice the supplied physical
length gives lower and upper chord constants proportional to that very
length, even when it is arbitrarily large. -/
theorem a_curvature_window_at_changing_material_centers_has_one_uniform_analytic_disk_whose_physical_chord_bounds_are_proportional_to_the_prescribed_length :
    ∃δ>0,δ<1/4096 ∧ ∀(s:PaperSurface)(l:Ultrafilter ℕ)(q p:ℕ→s.carrier)(b:ℕ→ℝ){r:ℝ},0<r→
    let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
    let Z:=fun i v=>coordinateToEuclidean (Y i v)
    ∀{c:E3},Tendsto (fun i=>Z i (p i)) (l:Filter ℕ) (𝓝 c) →
    (∀ᶠ i in (l:Filter ℕ),0<b i ∧ ∀v:s.carrier,dist (Z i v) (Z i (p i))<2*r → surfaceCurvatureScale (Y i) v≤1/r) →
    ∃Q:CenteredOriginalLimitDisk s q b l,Q.radius=1/4096 ∧ coordinateToEuclidean (Q.position 0)=c ∧
      ∀u∈closedBall (0:ℂ) δ,∀v∈closedBall (0:ℂ) δ,
        r*(dist u v/4)≤dist (coordinateToEuclidean (Q.position u)) (coordinateToEuclidean (Q.position v)) ∧
        dist (coordinateToEuclidean (Q.position u)) (coordinateToEuclidean (Q.position v))≤r*(20*dist u v) := by
  obtain ⟨δ,dp,dr,all⟩:=every_regular_moving_material_mark_in_one_fixed_normalization_has_a_centered_original_limit_disk_with_the_same_physical_chord_radius_and_constants
  refine ⟨δ,dp,dr,?_⟩
  intro s l q p b r rp Y Z c cv bound
  have pos:0<r⁻¹:=inv_pos.mpr rp
  have c0:Tendsto (fun i=>Y i (p i)) (l:Filter ℕ) (𝓝 c.ofLp):=surfaceCartesianEquiv.continuous.continuousAt.tendsto.comp cv
  have H:=all s l q p b r⁻¹ pos c0
  obtain ⟨Q,eq,at0,chords,_⟩:=H (by
    filter_upwards [bound] with i ⟨bp,good⟩
    refine ⟨bp,?_⟩
    intro v inside
    let W:=centeredCurvatureDilation s.position (p i) (r⁻¹*b i)
    have rep:W v=r⁻¹ • (Y i v-Y i (p i)):=by
      dsimp only [W,Y,centeredCurvatureDilation];rw [←smul_sub,sub_sub_sub_cancel_right,smul_smul]
    change ‖coordinateToEuclidean (W v)‖≤1 at inside
    rw [rep,map_smul,map_sub,norm_smul,Real.norm_of_nonneg pos.le,←dist_eq_norm,inv_mul_eq_div] at inside
    have near:dist (Z i v) (Z i (p i))<2*r:=by linarith only [(div_le_iff₀ rp).mp inside,rp]
    have old:=good v near
    change surfaceCurvatureScale (centeredCurvatureDilation s.position (q i) (b i)) v≤1/r at old
    rw [centeredCurvatureDilation_curvature s.regular_charts s.minimal (q i) v bp,one_div] at old
    rw [centeredCurvatureDilation_curvature s.regular_charts s.minimal (p i) v (mul_pos pos bp)]
    exact (div_le_iff₀ (mul_pos pos bp)).mpr (((div_le_iff₀ bp).mp old).trans (by linarith only [mul_pos pos bp])))
  refine ⟨Q,eq,congrArg coordinateToEuclidean at0,?_⟩
  simpa only [inv_inv] using chords
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_centered_material_disk_whose_center_is_strictly_between_two_true_secondary_singular_levels_stays_strictly_between_them_on_its_entire_domain
#print axioms TwoAxisHelicoid.Paper.a_curvature_window_at_changing_material_centers_has_one_uniform_analytic_disk_whose_physical_chord_bounds_are_proportional_to_the_prescribed_length
