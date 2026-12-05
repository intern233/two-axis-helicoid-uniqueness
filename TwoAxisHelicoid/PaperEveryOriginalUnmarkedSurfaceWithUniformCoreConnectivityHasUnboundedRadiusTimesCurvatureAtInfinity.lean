import TwoAxisHelicoid.PaperAnIsolatedOriginalBlowdownWithUniformCoreConnectivityHasOnlyItsCentralFlatPlane
import TwoAxisHelicoid.PaperEveryUnmarkedOriginalSurfaceHasAnActualBlowdownWithAUnitSphereCurvaturePointOrAnIsolatedCoreAndAFullUnitThicknessParallelNormalSlabUpToATangentPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- Uniform access to the topology-carrying core excludes quadratic curvature decay
on the unmarked original surface. Neither a line nor a prescribed end is needed. -/
theorem original_uniform_access_to_a_fixed_core_forces_unbounded_radius_times_curvature_at_infinity
    (s : PaperSurface) (core : s.carrier) (conn : ∃ ε > (0:ℝ), ∃ B > (0:ℝ), ∀ R ≥ B, ∀ q : s.carrier,
      ‖coordinateToEuclidean (s.position q)‖ < ε * R →
        q ∈ connectedComponentIn ((coordinateToEuclidean ∘ s.position) ⁻¹' ball 0 R) core) :
    ∀ C R : ℝ, ∃ q : s.carrier, R ≤ ‖coordinateToEuclidean (s.position q)‖ ∧
      C < ‖coordinateToEuclidean (s.position q)‖ * surfaceCurvatureScale s.position q := by
  intro C R
  by_contra! bounded
  let D := |C| + 1
  have dp : 0 < D := by dsimp [D]; linarith [abs_nonneg C]
  have cap (q : s.carrier) (far : R ≤ ‖coordinateToEuclidean (s.position q)‖) :
      ‖coordinateToEuclidean (s.position q)‖ * surfaceCurvatureScale s.position q ≤ D :=
    (bounded q far).trans ((le_abs_self C).trans (by dsimp [D]; linarith))
  obtain ⟨a,l,S,L,A,sh,fine,_,blow,reg,hits,out,n,central,opt⟩ :=
    every_unmarked_original_minimal_punctured_torus_has_an_actual_blowdown_with_a_unit_sphere_singularity_or_an_isolated_core_and_a_unit_thickness_parallel_normal_slab_ending_at_the_tangent_plane s
  have iso := quadratic_decay_implies_blowdown_S_subset_origin s dp cap A.positive sh blow
  rcases opt with ⟨x,xs,hx⟩ | ⟨_,plane,_⟩
  · have h : x = 0 := iso xs
    rw [h,norm_zero] at hx
    norm_num at hx
  · exact one_ne_zero (uniform_physical_core_connectivity_forces_every_flat_height_of_an_isolated_blowdown_to_vanish
      s fine sh A blow reg hits out core conn (fun _ hs => iso hs) central plane)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_uniform_access_to_a_fixed_core_forces_unbounded_radius_times_curvature_at_infinity
