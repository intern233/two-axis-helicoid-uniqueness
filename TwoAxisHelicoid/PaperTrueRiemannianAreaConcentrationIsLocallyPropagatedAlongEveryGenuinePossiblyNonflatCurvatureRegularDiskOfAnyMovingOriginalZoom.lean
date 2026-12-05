import TwoAxisHelicoid.PaperNearAPointOfAnyRegularTrueCenteredLimitDiskEveryNearbyOriginalMaterialComponentInsideAPrescribedSpatialBallPassesArbitrarilyNearEveryPointOfOneFixedOpenSubdisk
import TwoAxisHelicoid.PaperUnboundedGenuineMultiplicityInOneFixedMaterialWindowPropagatesActualRiemannianAreaConcentrationBetweenItsPointsWhenAllItsNearSeedComponentsReachTheTarget
import TwoAxisHelicoid.PaperInAllTrueCurvatureRegularWindowsOfAnArbitraryMovingCenteredOriginalZoomEachNearSeedComponentOfEverySmallerBallHasUniformPositiveLowerAndFiniteUpperPhysicalArea
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace MeasureTheory Manifold
open scoped RealInnerProductSpace Topology ContDiff Manifold ENNReal
/-- At a regular concentration point of a real centered limit disk, a whole
open piece of that very disk has genuine divergent original Riemannian area. -/
theorem CenteredOriginalLimitDisk.true_riemannian_area_concentration_at_one_regular_point_propagates_over_one_whole_open_subdisk_around_it
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}(Q:CenteredOriginalLimitDisk s q b l)
    (finer:(l:Filter ℕ)≤atTop)(bp:∀i,0<b i){ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    {u:ℂ}(iu:u∈ball (0:ℂ) Q.radius):
    let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
    let Z:=fun i v=>coordinateToEuclidean (Y i v)
    let F:=coordinateToEuclidean ∘ Q.position
    let C:=areaConcentrationSet (fun i U=>(ENNReal.ofReal (b i))^2*s.physicalRiemannianArea (Z i ⁻¹' U)) (l:Filter ℕ)
    (∃R>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,dist (Z i v) (F u)<R → surfaceCurvatureScale (Y i) v≤B) →
    F u∈C → ∃h>0,ball u h⊆ball 0 Q.radius ∧ ∀v∈ball u h,F v∈C := by
  intro Y Z F C reg conc
  let _:MeasurableSpace s.carrier:=borel s.carrier
  let _:BorelSpace s.carrier:=⟨rfl⟩
  let _:LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  obtain ⟨R,rp,B,cap⟩:=reg
  obtain ⟨r,pp,scale⟩:=uniform_true_original_component_area_bounds_in_all_smaller_balls_of_an_arbitrary_curvature_regular_translated_dilation_window s q bp normal (F u) ⟨R,rp,B,cap⟩
  let d:=min r (R/4)
  have dp:0<d:=lt_min pp (by positivity)
  have dR:d≤R/4:=min_le_right _ _
  obtain ⟨K,kf,upper⟩:=scale d dp (min_le_left _ _)
  obtain ⟨h,he,sub,transport⟩:=Q.every_original_component_inside_one_prescribed_physical_window_through_a_near_center_mark_reaches_each_point_of_a_single_open_parameter_subdisk finer bp iu ⟨R,rp,B,cap⟩ (2*d) (by positivity)
  refine ⟨h,he,sub,?_⟩
  intro v inside
  obtain ⟨near,reach⟩:=transport v inside
  have regv:∃R'>0,∃B':ℝ,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,dist (Z i p) (F v)<R' → surfaceCurvatureScale (Y i) p≤B':=by
    refine ⟨R/2,half_pos rp,B,cap.mono ?_⟩
    intro i h p pc
    exact h p ((dist_triangle (Z i p) (F v) (F u)).trans_lt (by linarith only [dR,near,pc,rp]))
  obtain ⟨ρ,ρp,fee⟩:=uniform_true_original_component_area_bounds_in_all_smaller_balls_of_an_arbitrary_curvature_regular_translated_dilation_window s q bp normal (F v) regv
  apply true_area_concentration_propagates_between_two_points_via_their_actual_connected_material_components_inside_a_single_fixed_window
    s.physicalRiemannianArea (fun i=>(ENNReal.ofReal (b i))^2) Z (fun i=>coordinateToEuclidean.continuous.comp (centeredCurvatureDilation_closedEmbedding s.closedEmbedding (q i) (bp i)).continuous)
    (l:Filter ℕ) (by positivity:0<2*d) (by linarith only [near,dp]) ⟨d,dp,K,kf,upper.mono fun i bd p hp=>(bd p hp).2⟩ reach _ conc
  intro ε ep
  let r':=min ρ (ε/4)
  have r'p:0<r':=lt_min ρp (by positivity)
  have er:r'≤ε/4:=min_le_right _ _
  obtain ⟨_,_,charge⟩:=fee r' r'p (min_le_left _ _)
  exact ⟨r',r'p,by linarith only [er,ep],tangentDiskAreaLower r',tangentDiskAreaLower_pos r'p,charge.mono fun i bd p hp=>(bd p hp).1⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalLimitDisk.true_riemannian_area_concentration_at_one_regular_point_propagates_over_one_whole_open_subdisk_around_it
