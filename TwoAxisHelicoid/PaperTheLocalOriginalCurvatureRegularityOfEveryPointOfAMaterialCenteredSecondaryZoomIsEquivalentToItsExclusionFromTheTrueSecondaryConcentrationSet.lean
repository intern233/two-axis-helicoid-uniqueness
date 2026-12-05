import TwoAxisHelicoid.PaperTheComplementOfTheGenuineCurvatureConcentrationSetOfAnyTranslatedSecondaryZoomHasUniformTrueAllMaterialCurvatureBoundsOnANeighborhoodOfEachCompactSubset
import TwoAxisHelicoid.PaperEveryCurvatureRegularPointOfTheEntireGenuineSpatialTraceOfArbitrarilyRecenteredOriginalSurfacesCarriesACenteredTrueAnalyticDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff
/-- The regularity used by actual centered analytic disk lemmas is precisely
the complement of the moving secondary concentration set at positive scales. -/
theorem a_point_of_a_genuine_material_centered_secondary_zoom_has_a_true_uniform_original_curvature_window_iff_it_is_outside_its_secondary_curvature_concentration_set
    (s:PaperSurface)(p:ℕ→s.carrier){a t:ℕ→ℝ}(ap:∀i,0<a i)(tp:∀i,0<t i)(l:Ultrafilter ℕ)(x:E3):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let Y:=fun i=>centeredCurvatureDilation s.position (p i) (b i)
    let Z:=fun i v=>coordinateToEuclidean (Y i v)
    (∃R>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,dist (Z i v) x<R → surfaceCurvatureScale (Y i) v≤B) ↔
      x∉ActualSecondaryCurvatureConcentrations s a t o (l:Filter ℕ) := by
  intro o b Y Z
  let X:=fun i v=>a i • coordinateToEuclidean (s.position v)
  let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
  have bp(i:ℕ):0<b i:=div_pos (ap i) (tp i)
  have geom(i:ℕ)(v:s.carrier):Z i v=(t i)⁻¹ • (X i v-o i):=by
    dsimp only [Z,Y,b,X,o,centeredCurvatureDilation]
    rw [map_smul,map_sub,←smul_sub,smul_smul,div_eq_inv_mul]
  have curv(i:ℕ)(v:s.carrier):surfaceCurvatureScale (Y i) v=t i*κ i v:=by
    have data:=positive_surface_dilation_curvature s.regular_charts s.minimal (ap i) 0 v
    simp only [sub_zero] at data
    dsimp only [Y,κ]
    rw [data,centeredCurvatureDilation_curvature s.regular_charts s.minimal (p i) v (bp i)]
    dsimp only [b];field_simp
  constructor
  · rintro ⟨R,rp,B,cap⟩ hit
    obtain ⟨i,bd,v,near,high⟩:=(cap.and (hit R rp B)).exists
    have low:=bd v (geom i v ▸ near)
    exact high.not_ge (curv i v ▸ low)
  · intro regular
    obtain ⟨O,op,sub,B,_,cap⟩:=every_compact_subset_away_from_the_true_curvature_concentrations_of_an_arbitrary_secondary_zoom_has_a_single_open_neighborhood_with_a_uniform_original_material_curvature_bound s a t o l (isCompact_singleton (x:=x)) (fun y hy=>mem_singleton_iff.mp hy ▸ regular)
    obtain ⟨R,he,room⟩:=Metric.isOpen_iff.mp op x (sub (mem_singleton x))
    refine ⟨R,he,B,cap.mono ?_⟩
    intro i bd v near
    rw [curv]
    exact bd v (room (mem_ball.mpr (by change dist ((t i)⁻¹ • (X i v-o i)) x<R;rw [←geom];exact near)))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_point_of_a_genuine_material_centered_secondary_zoom_has_a_true_uniform_original_curvature_window_iff_it_is_outside_its_secondary_curvature_concentration_set
