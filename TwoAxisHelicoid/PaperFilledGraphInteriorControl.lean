import TwoAxisHelicoid.CM1GraphCurvature
import TwoAxisHelicoid.MinimalGraphCurvatureEstimate

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology ContDiff

/-- A smooth minimal graph with the raw small-slope estimate on its
punctured disk has controlled curvature and Lipschitz gradient on a
fixed fraction of the whole disk, including the center. -/
theorem filled_minimal_graph_uniform_curvature_and_tilt {u : ℂ→ℝ} {R:ℝ} (rp:0<R)
    (data : ∀ z∈ball (0:ℂ) R,ContDiffAt ℝ ∞ u z ∧ MinimalGraphEquation u z)
    (small : ∀ z∈ball (0:ℂ) R \ {0},‖fderiv ℝ u z‖≤1/100) :
    (∀ z∈ball (0:ℂ) (3*R/4),chartCurvatureScale (euclideanGraph u) z≤12288/R) ∧
    ∀ w∈ball (0:ℂ) (R/4),∀ z∈ball (0:ℂ) (R/4),
      ‖utsMgGrad u z-utsMgGrad u w‖≤(172032/R)*dist z w := by
  have small' (z) (hz:z∈ball (0:ℂ) R) : ‖fderiv ℝ u z‖≤1/100 := by
    by_cases ne:z=0
    · subst z
      have lim := ((data 0 (mem_ball_self rp)).1.continuousAt_fderiv (by simp)).norm.tendsto.mono_left
        (nhdsWithin_le_nhds (s:={(0:ℂ)}ᶜ))
      apply le_of_tendsto lim
      filter_upwards [self_mem_nhdsWithin,
        (nhdsWithin_le_nhds (ball_mem_nhds (0:ℂ) rp) : ball (0:ℂ) R∈𝓝[≠] (0:ℂ))] with y hne hy
      exact small y ⟨hy,hne⟩
    · exact small z ⟨hz,ne⟩
  have slope (z) (hz:z∈ball (0:ℂ) R) : ‖utsMgGrad u z‖≤1/2 := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    change |fderiv ℝ u z 1|+|fderiv ℝ u z I|≤1/2
    have one := (fderiv ℝ u z).le_opNorm (1:ℂ)
    have imag := (fderiv ℝ u z).le_opNorm I
    simp only [Real.norm_eq_abs,norm_one,norm_I,mul_one] at one imag
    linarith [small' z hz]
  have curv (z) (hz:z∈ball (0:ℂ) (3*R/4)) : chartCurvatureScale (euclideanGraph u) z≤12288/R := by
    have sub : ball z (R/4)⊆ball (0:ℂ) R := by
      intro b hb
      exact lt_of_le_of_lt (dist_triangle b z 0) (by linarith [mem_ball.mp hb,mem_ball.mp hz])
    calc
      _ ≤ 3072/(R/4) := minimal_graph_disk_curvature_bound (by linarith) (fun w hw=>(data w (sub hw)).1)
        (fun w hw=>(data w (sub hw)).2)
      _ = _ := by ring
  refine ⟨curv,?_⟩
  intro w hw z hz
  have sub : ball w (R/2)⊆ball (0:ℂ) (3*R/4) := by
    intro b hb
    exact lt_of_le_of_lt (dist_triangle b w 0) (by linarith [mem_ball.mp hb,mem_ball.mp hw])
  have all := sub.trans (ball_subset_ball (show 3*R/4≤R by linarith))
  have zw : z∈ball w (R/2) := by
    exact lt_of_le_of_lt (dist_triangle z 0 w) (by rw [dist_comm (0:ℂ) w];linarith [mem_ball.mp hw,mem_ball.mp hz])
  have bound := cm1_graph_grad_oscillation_of_curvature (show 0<R/2 by linarith)
    (show 0≤12288/R by positivity) (fun b hb=>(data b (all hb)).1) (fun b hb=>(data b (all hb)).2)
    (fun b hb=>slope b (all hb)) (fun b hb=>curv b (sub hb)) z zw
  calc
    _ ≤ _ := bound
    _ = _ := by rw [dist_eq_norm]; ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.filled_minimal_graph_uniform_curvature_and_tilt
