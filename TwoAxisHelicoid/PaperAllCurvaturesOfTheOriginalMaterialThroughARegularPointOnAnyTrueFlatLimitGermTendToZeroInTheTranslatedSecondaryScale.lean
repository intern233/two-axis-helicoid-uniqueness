import TwoAxisHelicoid.PaperAtAnySpatiallyRegularMovingOriginalMaterialMarkWithPersistentCurvatureNoActualCommonIndexLimitGermThroughThatPointCanBePlanarInAnyDirection
import TwoAxisHelicoid.PaperTheComplementOfTheGenuineCurvatureConcentrationSetOfAnyTranslatedSecondaryZoomHasUniformTrueAllMaterialCurvatureBoundsOnANeighborhoodOfEachCompactSubset
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

theorem all_original_material_curvatures_at_marks_converging_to_a_regular_point_of_any_genuine_centered_planar_germ_tend_to_zero_in_the_secondary_scale
    (s:PaperSurface)(p v:ℕ→s.carrier)(l:Ultrafilter ℕ)(a t:ℕ→ℝ)(ap:∀i,0<a i)(tp:∀i,0<t i):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let Y:=fun i=>centeredCurvatureDilation s.position (p i) (b i)
    ∀{y:E3},y∉ActualSecondaryCurvatureConcentrations s a t o (l:Filter ℕ) →
    Tendsto (fun i=>coordinateToEuclidean (Y i (v i))) (l:Filter ℕ) (𝓝 y) →
    ∀{n:E3},‖n‖=1 → ∀{h:ℝ},HasCenteredOriginalFlatGerm s p b l n h y →
    Tendsto (fun i=>surfaceCurvatureScale (Y i) (v i)) (l:Filter ℕ) (𝓝 0) := by
  intro o b Y y reg hit n un h flat
  obtain ⟨U,op,sub,B,_,bounds⟩:=every_compact_subset_away_from_the_true_curvature_concentrations_of_an_arbitrary_secondary_zoom_has_a_single_open_neighborhood_with_a_uniform_original_material_curvature_bound s a t o l (isCompact_singleton (x:=y)) (fun z hz=>by rw [mem_singleton_iff.mp hz];exact reg)
  obtain ⟨R,rp,ballU⟩:=Metric.isOpen_iff.mp op y (sub (mem_singleton y))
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

  apply Metric.tendsto_nhds.mpr
  intro ε ep
  by_contra fail
  have low:∀ᶠ i in (l:Filter ℕ), ε≤ surfaceCurvatureScale (Y i) (v i):=by
    filter_upwards [Ultrafilter.eventually_not.mpr fail] with i hi
    change ¬dist (surfaceCurvatureScale (Y i) (v i)) 0<ε at hi
    rwa [dist_zero_right,Real.norm_of_nonneg (surfaceCurvatureScale_nonnegative _ _),not_lt] at hi
  apply a_mark_with_positive_limiting_material_curvature_in_a_true_regular_window_excludes_every_centered_original_planar_germ_in_every_direction s l p v b bp (half_pos rp) ep cc (window.mono fun _ u=>u.2) low n un h
  simpa only [surfaceEuclidean_toCartesian] using flat
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_original_material_curvatures_at_marks_converging_to_a_regular_point_of_any_genuine_centered_planar_germ_tend_to_zero_in_the_secondary_scale
