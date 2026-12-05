import TwoAxisHelicoid.PaperOneTrueSpatialCurvatureWindowOfTheMovingOriginalMaterialYieldsUniformCommonFilterMinimalLimitDisksWithOneRadiusAndPhysicalChordConstantsAtAllItsMarks
import TwoAxisHelicoid.PaperTheComplementOfTheGenuineCurvatureConcentrationSetOfAnyTranslatedSecondaryZoomHasUniformTrueAllMaterialCurvatureBoundsOnANeighborhoodOfEachCompactSubset
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- Window compactness and its true material center in a secondary zoom
are obtained solely from absence of genuine curvature concentration. -/
theorem at_any_point_outside_the_true_secondary_curvature_set_every_convergent_marked_sequence_yields_a_centered_original_analytic_limit_disk_with_the_same_centers
    (s:PaperSurface)(p v:ℕ→s.carrier)(l:Ultrafilter ℕ)(a t:ℕ→ℝ)(ap:∀i,0<a i)(tp:∀i,0<t i):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let Y:=fun i=>centeredCurvatureDilation s.position (p i) (b i)
    ∀{y:E3},y∉ActualSecondaryCurvatureConcentrations s a t o (l:Filter ℕ) →
    Tendsto (fun i=>coordinateToEuclidean (Y i (v i))) (l:Filter ℕ) (𝓝 y) →
    ∃Q:CenteredOriginalLimitDisk s p b l, coordinateToEuclidean (Q.position 0)=y ∧
      ∀ᶠ i in (l:Filter ℕ),Q.parameter i 0=v i := by
  intro o b Y y reg hit
  obtain ⟨U,op,sub,B,_,bounds⟩:=every_compact_subset_away_from_the_true_curvature_concentrations_of_an_arbitrary_secondary_zoom_has_a_single_open_neighborhood_with_a_uniform_original_material_curvature_bound s a t o l (isCompact_singleton (x:=y)) (fun z hz=>by rw [mem_singleton_iff.mp hz];exact reg)
  obtain ⟨R,rp,ballU⟩:=Metric.isOpen_iff.mp op y (sub (mem_singleton y))
  obtain ⟨δ,_,_,all⟩:=one_true_spatial_window_curvature_bound_on_every_original_material_sheet_yields_one_uniform_limit_patch_radius_and_bilipschitz_chord_constants_for_all_translated_marks
  obtain ⟨μ,_,make⟩:=all (R/2) (half_pos rp) B
  have cc:Tendsto (fun i=>Y i (v i)) (l:Filter ℕ) (𝓝 (surfaceCartesianEquiv y)):=by
    simpa only [Function.comp_def,surfaceCartesian_toEuclidean] using (surfaceCartesianEquiv.continuous.tendsto y).comp hit
  have bp(i:ℕ):0<b i:=div_pos (ap i) (tp i)
  have window:∀ᶠ i in (l:Filter ℕ),0<b i ∧ ∀z:s.carrier,dist (coordinateToEuclidean (Y i z)) (coordinateToEuclidean (Y i (v i)))<R/2 → surfaceCurvatureScale (Y i) z≤B:=by
    filter_upwards [bounds,Metric.tendsto_nhds.mp hit (R/2) (half_pos rp)] with i bd near
    refine ⟨bp i,?_⟩
    intro z close
    have phys:coordinateToEuclidean (Y i z)=(t i)⁻¹ • (a i • coordinateToEuclidean (s.position z)-o i):=by
      dsimp only [Y,centeredCurvatureDilation,b,o]
      rw [map_smul,map_sub,←smul_sub,smul_smul,div_eq_inv_mul]
    have zy:dist (coordinateToEuclidean (Y i z)) y<R:=(dist_triangle _ _ _).trans_lt (by linarith only [near,close])
    have bound:=bd z (ballU (mem_ball.mpr (phys ▸ zy)))
    change t i*surfaceCurvatureScale (fun w=>a i • s.position w) z≤B at bound
    rw [centeredCurvatureDilation_curvature s.regular_charts s.minimal (p i) z (bp i)]
    have scale:=positive_surface_dilation_curvature s.regular_charts s.minimal (ap i) 0 z
    simp only [sub_zero] at scale
    rw [scale] at bound
    convert bound using 1
    dsimp only [b];field_simp
  obtain ⟨Q,_,cen,_,raw⟩:=make s l p v b cc window
  exact ⟨Q,cen ▸ surfaceEuclidean_toCartesian y,raw.mono (fun i d=>d.1)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_any_point_outside_the_true_secondary_curvature_set_every_convergent_marked_sequence_yields_a_centered_original_analytic_limit_disk_with_the_same_centers
