import TwoAxisHelicoid.UniformTangentGraphComplex
import TwoAxisHelicoid.UniformFirstDerivativeCompactness

namespace TwoAxisHelicoid
open Set Metric Filter Topology
open scoped Topology ContDiff

/-- Uniform tangent patches have an actual C¹ immersed subsequential
limit on a fixed disk. The maps, derivatives and nondegeneracy all come
from the constructed surface parametrizations. -/
theorem uniform_tangent_graph_c1_subsequence {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : ℕ → M → Fin 3 → ℝ} {N : ℕ → M → SurfaceEuclideanSpace}
    {p : ℕ → M} {B r : ℝ} (Bp : 0 ≤ B) (rp : 0 < r)
    (g : ∀ n, UniformTangentGraph (Y n) (N n) (p n) B r)
    (unit : ∀ n, ‖N n (p n)‖ = 1) (center : ∀ n, Y n (p n) = 0) :
    ∃ (σ : ℕ → ℕ) (f : ℂ → SurfaceEuclideanSpace)
      (D : ℂ → ℂ →L[ℝ] SurfaceEuclideanSpace), StrictMono σ ∧ f 0 = 0 ∧
      ContinuousOn f (closedBall 0 (r/2)) ∧ ContinuousOn D (closedBall 0 (r/2)) ∧
      TendstoUniformlyOn (fun n => (g (σ n)).complexPosition (unit (σ n))) f atTop
        (closedBall 0 (r/2)) ∧
      TendstoUniformlyOn (fun n => fderiv ℝ ((g (σ n)).complexPosition (unit (σ n)))) D atTop
        (closedBall 0 (r/2)) ∧
      ∀ z ∈ ball 0 (r/2), ContDiffAt ℝ 1 f z ∧ HasFDerivAt f (D z) z ∧
        Function.Injective (D z) ∧ ∀ v, ‖v‖ ≤ ‖D z v‖ ∧ ‖D z v‖ ≤ 2*‖v‖ := by
  let F := fun n => (g n).complexPosition (unit n)
  have centers (n : ℕ) : F n 0 = 0 := by
    rw [show F n 0 = coordinateToEuclidean (Y n (p n)) from (g n).complexPosition_zero (unit n),
      center, map_zero]
  obtain ⟨σ, f, D, increasing, cf, cd, fc, dc, derivative, zero⟩ :=
    uniform_first_derivative_subsequence F rp (by norm_num : (0 : ℝ) ≤ 2)
      (show 0 ≤ 8*B by positivity) centers
      (fun n z hz => ((g n).complexPosition_smooth (unit n) hz).differentiableAt (by simp))
      (fun n z hz => ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
        ((g n).complexPosition_speed (unit n) hz))
      (fun n z w hz hw => (g n).complexPosition_variation (unit n) hz hw)
      (fun n z w hz hw => (g n).complexPosition_derivative_variation (unit n) Bp hz hw)
  refine ⟨σ, f, D, increasing, zero, cf, cd, fc, dc, ?_⟩
  intro z hz
  have inside : z ∈ ball 0 r := ball_subset_ball (by linarith : r/2 ≤ r) hz
  have bounds (v : ℂ) : ‖v‖ ≤ ‖D z v‖ ∧ ‖D z v‖ ≤ 2*‖v‖ := by
    have evaluation : Continuous (fun A : ℂ →L[ℝ] SurfaceEuclideanSpace => A v) :=
      continuous_id.clm_apply continuous_const
    have limit := ((evaluation.tendsto (D z)).comp
      (dc.tendsto_at (ball_subset_closedBall hz))).norm
    exact ⟨ge_of_tendsto limit (Eventually.of_forall fun n =>
      (g (σ n)).complexPosition_speed_lower (unit (σ n)) inside v),
      le_of_tendsto limit (Eventually.of_forall fun n =>
        (g (σ n)).complexPosition_speed (unit (σ n)) inside v)⟩
  have injective : Function.Injective (D z) := by
    intro v w same
    have h := (bounds (v-w)).1
    rw [map_sub, same, sub_self, norm_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  refine ⟨?_, derivative z hz, injective, bounds⟩
  apply contDiffAt_one_iff.mpr
  exact ⟨D, ball 0 (r/2), isOpen_ball.mem_nhds hz, cd.mono ball_subset_closedBall, derivative⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.uniform_tangent_graph_c1_subsequence
