import TwoAxisHelicoid.UniformTangentGraphChartNormal
import TwoAxisHelicoid.NormalHemisphereOrientation
import TwoAxisHelicoid.MinimalDiskDevelopedEmbedding

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology
open scoped Topology ContDiff RealInnerProductSpace

/-- The actual normalized curvature patch has a uniformly sized
injective conformal disk. Its Gauss coordinate is bounded by six and its horizontal
Weierstrass coefficient is exactly one. Both coordinates are constructed
from the surface, including the choice of orientation. -/
theorem uniform_tangent_graph_actual_conformal_embedding {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} {N : M → SurfaceEuclideanSpace} {p : M}
    (g : UniformTangentGraph Y N p 2 (1/32)) (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (continuous : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (curvature : ∀ z ∈ ball 0 (1/32), surfaceCurvatureScale Y (g.complexParameter (unit p) z) ≤ 2) :
    ∃ (φ : ℂ → M) (G : ℂ → ℂ), φ 0 = p ∧ InjOn φ (ball 0 (1/4096)) ∧ AnalyticOnNhd ℂ G (ball 0 (1/4096)) ∧
      ∀ w ∈ ball 0 (1/4096), ‖G w‖ ≤ 6 ∧
        (∃ z ∈ ball 0 (1/64), φ w = g.complexParameter (unit p) z) ∧
        HasFDerivAt (Y ∘ φ) (nullRealDerivative (finiteGaussTriple (G w) 1)) w := by
  let X := Y ∘ g.complexParameter (unit p)
  have variation (z : ℂ) (hz : z ∈ ball 0 (1/32)) :
      ‖euclideanUnitChartNormal X z-euclideanUnitChartNormal X 0‖ ≤ 1/4 := by
    have h := g.complexChartNormal_variation embedded regular minimal continuous unit perpendicular
      (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 1/32) curvature hz
    have small := mem_ball_zero_iff.mp hz
    change _ ≤ 2*2*‖z‖ at h
    linarith
  obtain ⟨e, _, hemisphere⟩ := small_normal_variation_finite_chart variation
  have inside {z : ℂ} (hz : z ∈ ball 0 (1/32)) : e z ∈ ball 0 (1/32) := by
    simpa only [mem_ball, dist_zero_right, e.norm_map] using hz
  have first (z v : ℂ) : fderiv ℝ (X ∘ e) z v = fderiv ℝ X (e z) (e v) := by
    exact congrArg (fun A : ℂ →L[ℝ] (Fin 3 → ℝ) => A v)
      (e.toContinuousLinearEquiv.comp_right_fderiv (f := X) (x := z))
  have data (z : ℂ) (hz : z ∈ ball 0 (1/32)) : ContDiffAt ℝ ∞ (X ∘ e) z ∧
      Function.Injective (fderiv ℝ (X ∘ e) z) ∧ coordinateMeanCurvature (X ∘ e) z = 0 := by
    have smooth := g.complexCartesian_smooth (unit p) (inside hz)
    have minimalX := g.complexCartesian_minimal (unit p) embedded regular minimal (inside hz)
    refine ⟨smooth.comp z e.toContinuousLinearEquiv.contDiff.contDiffAt, ?_, ?_⟩
    · intro v w equal
      rw [first, first] at equal
      exact e.injective (g.complexCartesian_immersion (unit p) (inside hz) equal)
    · exact minimal_surface_reparametrization (smooth.of_le (by norm_num))
        e.toContinuousLinearEquiv.contDiff.contDiffAt minimalX
  have lower (z : ℂ) (hz : z ∈ ball 0 (1/32)) (v : ℂ) :
      ‖v‖ ≤ (1 : ℝ)*‖coordinateToEuclidean (fderiv ℝ (X ∘ e) z v)‖ := by
    rw [one_mul, first]
    have h := g.complexPosition_speed_lower (unit p) (inside hz) (e v)
    rw [e.norm_map, g.complexCartesian_differential] at h
    exact h
  obtain ⟨s, G, center, injective, analytic, developed⟩ := minimal_disk_actual_developed_embedding
    (X := X ∘ e) (a := 0) (R := 1/32) (D := 1) (r := 1/4096)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) data hemisphere lower
  let φ := g.complexParameter (unit p) ∘ e ∘ s
  have range {w : ℂ} (hw : w ∈ ball 0 (1/4096)) : e (s w) ∈ ball 0 (1/32) := by
    have inside := (developed w hw).1
    rw [mem_ball_zero_iff] at inside ⊢
    rw [e.norm_map]
    linarith
  have faithful : InjOn φ (ball 0 (1/4096)) := by
    intro u hu v hv equal
    apply injective hu hv
    apply e.injective
    apply (normalReferencePlaneCoordinates (unit p)).injective
    apply g.injective
      ((normalReferencePlaneCoordinates_ball (unit p)).mpr (range hu))
      ((normalReferencePlaneCoordinates_ball (unit p)).mpr (range hv))
    exact equal
  refine ⟨φ, G, ?_, faithful, analytic, ?_⟩
  · simp only [φ, Function.comp_apply, center, map_zero, g.complexParameter_zero]
  · intro w hw
    obtain ⟨sw, bound, _, derivative⟩ := developed w hw
    refine ⟨bound, ⟨e (s w), ?_, rfl⟩, derivative⟩
    have small : ‖s w‖ < (1 : ℝ)/64 := by
      have h := mem_ball_zero_iff.mp sw
      norm_num at h
      exact h
    exact mem_ball_zero_iff.mpr (by rwa [e.norm_map])

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.uniform_tangent_graph_actual_conformal_embedding
