import TwoAxisHelicoid.PaperOneTrueSpatialCurvatureWindowOfTheMovingOriginalMaterialYieldsUniformCommonFilterMinimalLimitDisksWithOneRadiusAndPhysicalChordConstantsAtAllItsMarks
import TwoAxisHelicoid.PaperOneFlatGermOnAnEntireRegularHorizontalLevelOfATranslatedOriginalZoomForcesGenuineFlatMinimalGermsAtEverySpatialPointOfTheSamePlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- On an entire regular level, existence of one genuine planar patch
forces planar patches at every point of that affine plane. Radii,
uniform chord constants and all material charts are derived here. -/
theorem one_actual_planar_germ_fills_any_entire_regular_affine_plane_of_a_translated_original_sequence_using_only_the_true_local_curvature_bounds
    (s:PaperSurface)(q:ℕ→s.carrier)(b:ℕ→ℝ)(l:Ultrafilter ℕ)(bp:∀i,0<b i)
    {n:E3}(unit:‖n‖=1)(h:ℝ):
    let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
    (∀x:E3,inner ℝ n x=h → ∃R>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,
      dist (coordinateToEuclidean (Y i p)) x<R → surfaceCurvatureScale (Y i) p≤B) →
    ∀{x:E3}, inner ℝ n x=h → HasCenteredOriginalFlatGerm s q b l n h x →
      ∀y:E3,inner ℝ n y=h → HasCenteredOriginalFlatGerm s q b l n h y := by
  intro Y reg x hx hg
  obtain ⟨δ,dp,dr,make⟩:=one_true_spatial_window_curvature_bound_on_every_original_material_sheet_yields_one_uniform_limit_patch_radius_and_bilipschitz_chord_constants_for_all_translated_marks
  apply one_genuine_flat_germ_fills_its_entire_horizontal_level_if_original_chart_rims_are_uniform_locally s q b l bp unit h _ hx hg
  intro a ha
  obtain ⟨R,rp,B,bound⟩:=reg a ha
  obtain ⟨μ,mp,applyWindow⟩:=make (R/4) (by positivity) B
  refine ⟨R/4,by positivity,μ⁻¹*(δ/4),by positivity,?_⟩
  intro y ya germ
  obtain ⟨p,pv⟩:=any_genuine_flat_germ_of_the_translated_original_sequence_has_a_marked_physical_sequence_converging_to_its_exact_spatial_point germ
  change Tendsto (fun i=>coordinateToEuclidean (Y i (p i))) (l:Filter ℕ) (𝓝 y) at pv
  have cc:Tendsto (fun i=>Y i (p i)) (l:Filter ℕ) (𝓝 (surfaceCartesianEquiv y)):=by
    simpa only [Function.comp_def,surfaceCartesian_toEuclidean] using (surfaceCartesianEquiv.continuous.tendsto y).comp pv
  have window:∀ᶠ i in (l:Filter ℕ),0<b i ∧ ∀z:s.carrier,dist (coordinateToEuclidean (Y i z)) (coordinateToEuclidean (Y i (p i)))<R/4 → surfaceCurvatureScale (Y i) z≤B:=by
    filter_upwards [bound,Metric.tendsto_nhds.mp pv (R/4) (by positivity)] with i good near
    refine ⟨bp i,fun z hz=>good z ?_⟩
    have side:dist y a<R/4:=mem_ball.mp ya
    linarith only [dist_triangle (coordinateToEuclidean (Y i z)) (coordinateToEuclidean (Y i (p i))) a,
      dist_triangle (coordinateToEuclidean (Y i (p i))) y a,near,side,hz,rp]
  obtain ⟨Q,radius,zero,chord,_⟩:=applyWindow s l q p b cc window
  have center:coordinateToEuclidean (Q.position 0)=y:=zero ▸ surfaceEuclidean_toCartesian y
  refine ⟨Q,center,δ,dp,by rwa [radius],?_,?_⟩
  · intro u hu v hv eq
    have lo:=(chord u (ball_subset_closedBall hu) v (ball_subset_closedBall hv)).1
    rw [eq,dist_self] at lo
    by_contra ne
    exact (mul_pos (inv_pos.mpr mp) (div_pos (dist_pos.mpr ne) (by norm_num))).not_ge lo
  · intro z hz
    have lo:=(chord z (sphere_subset_closedBall hz) 0 (mem_closedBall_self dp.le)).1
    rw [mem_sphere.mp hz,center] at lo
    exact lo
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_actual_planar_germ_fills_any_entire_regular_affine_plane_of_a_translated_original_sequence_using_only_the_true_local_curvature_bounds
