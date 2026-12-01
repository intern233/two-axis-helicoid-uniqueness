import TwoAxisHelicoid.UniformTangentGraphMinimal
import TwoAxisHelicoid.EmbeddedParameterChartCurvature

namespace TwoAxisHelicoid
open Set Metric Filter Topology
open scoped Topology ContDiff RealInnerProductSpace

namespace UniformTangentGraph
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {Y : M → Fin 3 → ℝ} {N : M → SurfaceEuclideanSpace} {p : M} {B r : ℝ}
  (g : UniformTangentGraph Y N p B r)
  (embedded : IsEmbedding Y)
  (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
  (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
  (continuous : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
  (perpendicular : ∀ q v, ⟪coordinateToEuclidean
    (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)

include embedded regular minimal continuous perpendicular

theorem complexChartNormal_curvature {z : ℂ} (hz : z ∈ ball 0 r) (v : ℂ) :
    ‖fderiv ℝ (euclideanUnitChartNormal (Y ∘ g.complexParameter (unit p))) z v‖ =
      surfaceCurvatureScale Y (g.complexParameter (unit p) z) *
        ‖fderiv ℝ (g.complexPosition (unit p)) z v‖ := by
  rw [g.complexCartesian_differential]
  apply embedded_minimal_parameter_chart_curvature embedded regular minimal continuous unit perpendicular
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  exact ⟨g.complexCartesian_smooth (unit p) hw, g.complexCartesian_immersion (unit p) hw⟩

theorem complexChartNormal_variation (Bp : 0 ≤ B) (rp : 0 < r)
    (curvature : ∀ z ∈ ball 0 r, surfaceCurvatureScale Y (g.complexParameter (unit p) z) ≤ B)
    {z : ℂ} (hz : z ∈ ball 0 r) :
    ‖euclideanUnitChartNormal (Y ∘ g.complexParameter (unit p)) z -
      euclideanUnitChartNormal (Y ∘ g.complexParameter (unit p)) 0‖ ≤ 2*B*‖z‖ := by
  have smooth (w : ℂ) (hw : w ∈ ball 0 r) :
      ContDiffAt ℝ 1 (euclideanUnitChartNormal (Y ∘ g.complexParameter (unit p))) w :=
    euclideanUnitChartNormal_contDiffAt ((g.complexCartesian_smooth (unit p) hw).of_le (by norm_num))
      (g.complexCartesian_immersion (unit p) hw)
  have bound (w : ℂ) (hw : w ∈ ball 0 r) :
      ‖fderiv ℝ (euclideanUnitChartNormal (Y ∘ g.complexParameter (unit p))) w‖ ≤ 2*B := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [g.complexChartNormal_curvature embedded regular minimal continuous unit perpendicular hw]
    calc
      _ ≤ B*‖fderiv ℝ (g.complexPosition (unit p)) w v‖ :=
        mul_le_mul_of_nonneg_right (curvature w hw) (norm_nonneg _)
      _ ≤ B*(2*‖v‖) := mul_le_mul_of_nonneg_left (g.complexPosition_speed (unit p) hw v) Bp
      _ = _ := by ring
  simpa only [sub_zero] using (convex_ball (0 : ℂ) r).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => (smooth w hw).differentiableAt_one) bound (mem_ball_self rp) hz

end UniformTangentGraph
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.UniformTangentGraph.complexChartNormal_curvature
#print axioms TwoAxisHelicoid.UniformTangentGraph.complexChartNormal_variation
