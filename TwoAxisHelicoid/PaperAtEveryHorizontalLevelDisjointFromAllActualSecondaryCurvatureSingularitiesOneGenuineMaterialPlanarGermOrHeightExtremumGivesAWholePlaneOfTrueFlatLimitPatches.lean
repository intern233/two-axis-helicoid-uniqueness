import TwoAxisHelicoid.PaperOnAnyCompletelyRegularHorizontalLevelOfATranslatedOriginalScalingSequenceOneActualFlatGermNecessarilyFillsTheWholePlaneWithoutAdditionalUniformChartAssumptions
import TwoAxisHelicoid.PaperTheComplementOfTheGenuineCurvatureConcentrationSetOfAnyTranslatedSecondaryZoomHasUniformTrueAllMaterialCurvatureBoundsOnANeighborhoodOfEachCompactSubset
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- At a level avoiding all true secondary concentrations of the moving
sequence, one planar germ implies an entire plane of true flat patches. -/
theorem one_genuine_flat_germ_at_a_level_disjoint_from_all_actual_secondary_curvature_concentrations_forces_a_genuine_flat_patch_at_every_point_of_the_level
    (s:PaperSurface)(p:ℕ→s.carrier)(l:Ultrafilter ℕ)(a t:ℕ→ℝ)(ap:∀i,0<a i)(tp:∀i,0<t i)
    {n:E3}(unit:‖n‖=1)(h:ℝ):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let S:=ActualSecondaryCurvatureConcentrations s a t o (l:Filter ℕ)
    (∀y:E3,inner ℝ n y=h → y∉S) →
    ∀{x:E3},inner ℝ n x=h → HasCenteredOriginalFlatGerm s p b l n h x →
      ∀y:E3,inner ℝ n y=h → HasCenteredOriginalFlatGerm s p b l n h y := by
  intro o b S free x xh seed
  have bp(i:ℕ):0<b i:=div_pos (ap i) (tp i)
  apply one_actual_planar_germ_fills_any_entire_regular_affine_plane_of_a_translated_original_sequence_using_only_the_true_local_curvature_bounds s p b l bp unit h _ xh seed
  intro y yh
  obtain ⟨U,op,sub,B,_,bounds⟩:=every_compact_subset_away_from_the_true_curvature_concentrations_of_an_arbitrary_secondary_zoom_has_a_single_open_neighborhood_with_a_uniform_original_material_curvature_bound s a t o l (isCompact_singleton (x:=y)) (fun z hz=>by rw [mem_singleton_iff.mp hz];exact free y yh)
  obtain ⟨R,rp,ballU⟩:=Metric.isOpen_iff.mp op y (sub (mem_singleton y))
  refine ⟨R,rp,B,?_⟩
  filter_upwards [bounds] with i bd
  intro z close
  let Y:=centeredCurvatureDilation s.position (p i) (b i)
  have phys:coordinateToEuclidean (Y z)=(t i)⁻¹ • (a i • coordinateToEuclidean (s.position z)-o i):=by
    dsimp only [Y,centeredCurvatureDilation,b,o]
    rw [map_smul,map_sub,←smul_sub,smul_smul,div_eq_inv_mul]
  have hit:=bd z (ballU (mem_ball.mpr (phys ▸ close)))
  change t i*surfaceCurvatureScale (fun w=>a i • s.position w) z≤B at hit
  rw [centeredCurvatureDilation_curvature s.regular_charts s.minimal (p i) z (bp i)]
  have scale:=positive_surface_dilation_curvature s.regular_charts s.minimal (ap i) 0 z
  simp only [sub_zero] at scale
  rw [scale] at hit
  convert hit using 1
  dsimp only [b];field_simp

theorem a_genuine_material_height_extremum_at_any_secondary_level_avoiding_the_true_singular_set_produces_flat_limit_disks_over_its_entire_horizontal_plane
    (s:PaperSurface)(p:ℕ→s.carrier)(l:Ultrafilter ℕ)(a t:ℕ→ℝ)(ap:∀i,0<a i)(tp:∀i,0<t i){n:E3}(unit:‖n‖=1):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let S:=ActualSecondaryCurvatureConcentrations s a t o (l:Filter ℕ)
    ∀Q:CenteredOriginalLimitDisk s p b l,∀u∈ball (0:ℂ) Q.radius,
      let H:=fun z=>inner ℝ n (coordinateToEuclidean (Q.position z))
      (∀y:E3,inner ℝ n y=H u → y∉S) → (IsLocalMin H u ∨ IsLocalMax H u) →
        ∀y:E3,inner ℝ n y=H u → HasCenteredOriginalFlatGerm s p b l n (H u) y := by
  intro o b S Q u hu H free extre
  exact one_genuine_flat_germ_at_a_level_disjoint_from_all_actual_secondary_curvature_concentrations_forces_a_genuine_flat_patch_at_every_point_of_the_level s p l a t ap tp unit (H u) free rfl (Q.a_local_height_extremum_gives_an_actual_planar_germ n hu extre)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_genuine_flat_germ_at_a_level_disjoint_from_all_actual_secondary_curvature_concentrations_forces_a_genuine_flat_patch_at_every_point_of_the_level
#print axioms TwoAxisHelicoid.Paper.a_genuine_material_height_extremum_at_any_secondary_level_avoiding_the_true_singular_set_produces_flat_limit_disks_over_its_entire_horizontal_plane
