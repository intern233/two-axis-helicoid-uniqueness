import TwoAxisHelicoid.LogarithmicGraphRegularity
import TwoAxisHelicoid.PlaneMetricDirectionalDistortion

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Matrix Set Function Topology Filter
open scoped Topology ContDiff

/-- The actual induced metric of the exponential graph in log
coordinates is the horizontal scalar metric plus the square of the
vertical differential. -/
theorem log_graph_tangent_metric {u : ℂ → ℝ} {z : ℂ} (h : DifferentiableAt ℝ u z) (v : ℂ) :
    let D := fderiv ℝ (logarithmicGraph u) z
    D v ⬝ᵥ D v = ‖exp z‖^2*‖v‖^2+(fderiv ℝ u z v)^2 := by
  dsimp only
  rw [logarithmicGraph_fderiv h]
  rw [dotProduct, Fin.sum_univ_three]
  change (v*exp z).re*(v*exp z).re + (v*exp z).im*(v*exp z).im +
    (fderiv ℝ u z v)*(fderiv ℝ u z v) = _
  have e := Complex.sq_norm (v*exp z)
  rw [norm_mul,mul_pow,Complex.normSq_apply] at e
  nlinarith only [e]

/-- The direction-by-direction distortion bound for a complex real
linear map gives the operator norm bound used in the Dirichlet energy. -/
theorem opnorm_square_of_directional_bound (L : ℂ →L[ℝ] ℂ) {A : ℝ} (an : 0≤A)
    (h : ∀ v, ‖L v‖^2≤A*‖v‖^2) : ‖L‖^2≤A := by
  have op : ‖L‖≤Real.sqrt A := L.opNorm_le_bound (Real.sqrt_nonneg _) (fun v => by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt an]
    exact h v)
  simpa only [Real.sq_sqrt an] using (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg A)).mpr op

end TwoAxisHelicoid.Paper
