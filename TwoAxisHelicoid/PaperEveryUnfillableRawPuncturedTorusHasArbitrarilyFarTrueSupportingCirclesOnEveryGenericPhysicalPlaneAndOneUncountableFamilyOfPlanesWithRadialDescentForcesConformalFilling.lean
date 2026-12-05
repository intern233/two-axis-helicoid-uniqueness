import TwoAxisHelicoid.PaperEachGenericPlaneOnOneActualNonfillableCollarHasAnEntireOriginalLevelComponentWhoseTrueSpatialRadiusAttainsALocalMinimumArbitrarilyFarBeyondTheCore
import TwoAxisHelicoid.PaperAllPhysicalHeightDirectionsShareOneNonfillableCollarWhereArbitrarilyLargeExactConjugatesReturnInfinitelyOftenOutsideEverySpatialBall
import TwoAxisHelicoid.PaperOnEveryAffinePhysicalHeightPlaneTheTrueLateralProjectedCylinderIsAnExactMaterialSphereAtThePythagoreanRadiusAndItsBoundedSlabIsCompact
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology Manifold ContDiff RealInnerProductSpace
theorem nonfillability_forces_arbitrarily_far_supporting_circles_on_every_generic_actual_height_plane_with_the_nearby_material_level_entirely_outside_the_circle
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (m:E3)(unit:‖m‖=1):
    ∃A:Set ℝ,A.Countable ∧ ∀c∉A,∀R:ℝ,∃p∈M,R<‖p-c • m‖ ∧ inner ℝ p m=c ∧
      ∃ε>0,∀w∈M,inner ℝ w m=c → dist w p<ε → ‖p-c • m‖≤‖w-c • m‖:=by
  let _:=S
  obtain ⟨B,deep⟩:=the_same_actual_nonfillable_height_collar_has_arbitrarily_large_common_exact_conjugates_on_every_affine_plane_outside_each_prescribed_physical_ball raw normal hS no
  have closed:IsClosed M:=by obtain ⟨s,hs⟩:=raw;exact hs ▸ (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isClosed_range
  obtain ⟨A,ac,holes⟩:=B.every_generic_level_of_a_nonfillable_original_height_collar_has_a_true_material_radius_minimum_arbitrarily_far_out_on_its_whole_height_level closed m unit (fun c D=>by obtain ⟨y,_,inf⟩:=deep m unit c 0 D;exact ⟨y,inf⟩)
  refine ⟨A,ac,?_⟩
  intro c good R
  obtain ⟨p,pm,big,peq,ε,ep,minimum⟩:=holes c good (R+|c|)
  have tri:=norm_add_le (p-c • m) (c • m)
  rw [sub_add_cancel,norm_smul,Real.norm_eq_abs,unit,mul_one] at tri
  refine ⟨p,pm,by linarith,peq,ε,ep,?_⟩
  intro w wm weq close
  have mn:=minimum w wm weq close
  have ph:=lateral_projection_squared_add_height_squared_is_the_actual_spatial_radius_squared m unit p
  have wh:=lateral_projection_squared_add_height_squared_is_the_actual_spatial_radius_squared m unit w
  rw [peq] at ph
  rw [weq] at wh
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith only [ph,wh,(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr mn])
theorem radial_descent_on_all_distant_material_of_each_of_uncountably_many_exact_planes_for_one_fixed_direction_forces_the_original_conformal_one_point_filling
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)(m:E3)(unit:‖m‖=1)(J:Set ℝ)(many:¬J.Countable)
    (descent:∀c∈J,∃R:ℝ,∀p∈M,R<‖p-c • m‖ → inner ℝ p m=c →
       ∀ε>0,∃w∈M,inner ℝ w m=c ∧ dist w p<ε ∧ ‖w-c • m‖<‖p-c • m‖):
    letI:=S
    ∃T:ChartedSpace ℂ (OnePoint M),letI:=T
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M):=by
  let _:=S
  by_contra no
  obtain ⟨A,ac,holes⟩:=nonfillability_forces_arbitrarily_far_supporting_circles_on_every_generic_actual_height_plane_with_the_nearby_material_level_entirely_outside_the_circle raw normal hS no m unit
  obtain ⟨c,cj,good⟩:=Set.not_subset.mp (show ¬J⊆A from fun sub=>many (ac.mono sub))
  obtain ⟨R,fall⟩:=descent c cj
  obtain ⟨p,pm,far,ph,ε,ep,lower⟩:=holes c good R
  obtain ⟨w,wm,wh,wp,lt⟩:=fall p pm far ph ε ep
  exact lt.not_ge (lower w wm wh wp)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.nonfillability_forces_arbitrarily_far_supporting_circles_on_every_generic_actual_height_plane_with_the_nearby_material_level_entirely_outside_the_circle
#print axioms TwoAxisHelicoid.Paper.radial_descent_on_all_distant_material_of_each_of_uncountably_many_exact_planes_for_one_fixed_direction_forces_the_original_conformal_one_point_filling
