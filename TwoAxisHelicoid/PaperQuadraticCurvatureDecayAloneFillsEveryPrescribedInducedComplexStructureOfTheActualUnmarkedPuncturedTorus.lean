import TwoAxisHelicoid.PaperEveryUnmarkedOriginalSurfaceHasSharpSmoothExteriorTestsForItsTrueIntrinsicDistanceCones
import TwoAxisHelicoid.PaperEventualQuadraticTimesLogIntrinsicAreaGrowthAboutOneMaterialPointFillsEveryPrescribedInducedComplexStructure
import TwoAxisHelicoid.PaperClosedDirectionsQuadraticCurvatureDichotomy
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology Manifold ContDiff ENNReal
open DifferentialGeometry

/-- Quadratic curvature decay on the unmarked original embedded punctured
torus bounds each fixed-center intrinsic ball by a quadratic logarithm. -/
theorem quadratic_curvature_decay_on_the_unmarked_surface_bounds_its_true_intrinsic_ball_areas_by_a_quadratic_logarithm
    (s:PaperSurface)(o:s.carrier){C r:ℝ}
    (decay:∀q:s.carrier,r≤‖coordinateToEuclidean (s.position q)‖→
      ‖coordinateToEuclidean (s.position q)‖*surfaceCurvatureScale s.position q≤C):
    ∃L>0,∀ᶠ R:ℝ in atTop,s.physicalRiemannianArea.real
      {q|riemannianEDistOf s.physicalInducedMetric o q<ENNReal.ofReal R}≤L*R^2*(1+Real.log R):=
  quadratic_curvature_decay_and_sharp_smooth_original_cones_give_quadratic_times_logarithmic_intrinsic_area_growth
    s o decay (all_original_intrinsic_distance_cones_have_sharp_smooth_exterior_approximations s o)

/-- Construction 2.9(2) in the quadratic-decay case. The complex structure
on the finite part is the geometric one prescribed in the statement. -/
theorem paper_construction_2_9_part_2_of_quadratic_curvature_decay_on_the_original_unmarked_surface
    (s:PaperSurface) {C r:ℝ} (decay:∀q:s.carrier,r≤‖coordinateToEuclidean (s.position q)‖→
      ‖coordinateToEuclidean (s.position q)‖*surfaceCurvatureScale s.position q≤C)
    {M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S):
    letI:=S
    ∃T:ChartedSpace ℂ (OnePoint M),letI:=T
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M):=by
  let _ := punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier := s.topologicalType.symm.pathConnectedSpace
  obtain ⟨o⟩ : Nonempty s.carrier := inferInstance
  obtain ⟨L,lp,growth⟩:=quadratic_curvature_decay_on_the_unmarked_surface_bounds_its_true_intrinsic_ball_areas_by_a_quadratic_logarithm s o decay
  exact paper_construction_2_9_part_2_of_quadratic_logarithmic_intrinsic_ball_area s o hs normal hS lp growth

/-- If the prescribed geometric complex structure does not fill, there are
actual material points beyond any radius with any prescribed lower bound
on radius times curvature. -/
theorem failure_of_the_prescribed_original_conformal_filling_forces_unbounded_radius_times_curvature_outside_every_ball
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (fails:letI:=S;¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M)):
    ∀r C:ℝ,∃q:s.carrier,r≤‖coordinateToEuclidean (s.position q)‖ ∧
      C<‖coordinateToEuclidean (s.position q)‖*surfaceCurvatureScale s.position q:=by
  intro r C
  by_contra! bound
  exact fails (paper_construction_2_9_part_2_of_quadratic_curvature_decay_on_the_original_unmarked_surface s bound hs normal hS)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.quadratic_curvature_decay_on_the_unmarked_surface_bounds_its_true_intrinsic_ball_areas_by_a_quadratic_logarithm
#print axioms TwoAxisHelicoid.Paper.paper_construction_2_9_part_2_of_quadratic_curvature_decay_on_the_original_unmarked_surface
#print axioms TwoAxisHelicoid.Paper.failure_of_the_prescribed_original_conformal_filling_forces_unbounded_radius_times_curvature_outside_every_ball
