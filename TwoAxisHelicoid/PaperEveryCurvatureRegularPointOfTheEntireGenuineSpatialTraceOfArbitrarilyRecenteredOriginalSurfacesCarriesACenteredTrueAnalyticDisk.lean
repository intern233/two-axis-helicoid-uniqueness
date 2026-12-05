import TwoAxisHelicoid.PaperAllGenuineNearbyMaterialTracePointsOfEveryCurvatureRegularCenteredLimitDiskHaveTrueAnalyticGraphPatchesOfOneUniformProjectedRadiusAndArbitrarilyPrescribedSmallSlope
import TwoAxisHelicoid.PaperOneTrueSpatialCurvatureWindowOfTheMovingOriginalMaterialYieldsUniformCommonFilterMinimalLimitDisksWithOneRadiusAndPhysicalChordConstantsAtAllItsMarks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology
/-- Regularity and membership in the actual trace suffice for selecting
a common-filter material disk with the given spatial point as center. -/
theorem every_curvature_regular_spatial_point_in_the_true_material_trace_of_arbitrary_original_translations_and_dilations_is_the_center_of_a_genuine_analytic_limit_disk
    (s:PaperSurface)(q:ℕ→s.carrier){b:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(bp:∀i,0<b i)(x:E3):
    let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
    let Z:=fun i v=>coordinateToEuclidean (Y i v)
    x∈materialSetTrace l (fun i=>range (Z i)) →
    (∃R>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,dist (Z i v) x<R → surfaceCurvatureScale (Y i) v≤B) →
    ∃Q:CenteredOriginalLimitDisk s q b l,coordinateToEuclidean (Q.position 0)=x := by
  classical
  intro Y Z hit ⟨R,rp,B,cap⟩
  obtain ⟨f,fl,fs⟩:=eventually_hit_metric_balls_admit_convergent_choice finer (fun i=>range (Z i)) x (by
    intro η ηp
    filter_upwards [hit (ball x η) (ball_mem_nhds x ηp)] with i ⟨p,hp,pc⟩
    exact ⟨p,hp,by simpa only [dist_comm] using mem_ball.mp pc⟩)
  let m:=fun i=>if a:f i∈range (Z i) then a.choose else q i
  have cv:Tendsto (fun i=>Z i (m i)) (l:Filter ℕ) (𝓝 x):=fl.congr' (fs.mono (fun i fi=>by dsimp [m];rw [dite_eq_left fi];exact fi.choose_spec.symm))
  obtain ⟨_,_,_,windows⟩:=one_true_spatial_window_curvature_bound_on_every_original_material_sheet_yields_one_uniform_limit_patch_radius_and_bilipschitz_chord_constants_for_all_translated_marks
  obtain ⟨_,_,get⟩:=windows (R/2) (half_pos rp) B
  have orig:Tendsto (fun i=>Y i (m i)) (l:Filter ℕ) (𝓝 x.ofLp):=surfaceCartesianEquiv.continuous.continuousAt.tendsto.comp cv
  obtain ⟨Q,_,eq,_,_⟩:=get s l q m b orig (by
    filter_upwards [cap,Metric.tendsto_nhds.mp cv (R/2) (half_pos rp)] with i bd near
    refine ⟨bp i,?_⟩
    intro z wz
    exact bd z ((dist_triangle (Z i z) (Z i (m i)) x).trans_lt (by linarith only [wz,near])))
  exact ⟨Q,congrArg coordinateToEuclidean eq⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_curvature_regular_spatial_point_in_the_true_material_trace_of_arbitrary_original_translations_and_dilations_is_the_center_of_a_genuine_analytic_limit_disk
