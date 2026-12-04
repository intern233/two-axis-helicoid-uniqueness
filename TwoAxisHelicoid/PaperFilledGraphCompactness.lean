import TwoAxisHelicoid.PaperFilledGraphInteriorControl
import TwoAxisHelicoid.TiltFromThinness
import TwoAxisHelicoid.UniformFirstDerivativeCompactness

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Metric Set Filter Topology
open scoped Topology ContDiff

/-- On a fixed interior disk the height functions of centered small-slope
minimal graphs form a precompact family in the C¹ topology. -/
theorem filled_graph_height_c1_subsequence {r : ℝ} (rp : 0<r) (u : ℕ→ℂ→ℝ)
    (zero : ∀ n,u n 0=0)
    (sm : ∀ n z,z∈ball (0:ℂ) r → ContDiffAt ℝ ∞ (u n) z ∧ MinimalGraphEquation (u n) z)
    (small : ∀ n z,z∈ball (0:ℂ) r → ‖fderiv ℝ (u n) z‖≤1/100) :
    ∃ (σ : ℕ→ℕ) (v : ℂ→ℝ) (D : ℂ→ℂ→L[ℝ]ℝ), StrictMono σ ∧ v 0=0 ∧
      ContinuousOn v (closedBall (0:ℂ) (r/8)) ∧ ContinuousOn D (closedBall (0:ℂ) (r/8)) ∧
      TendstoUniformlyOn (fun n => u (σ n)) v atTop (closedBall 0 (r/8)) ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (u (σ n))) D atTop (closedBall 0 (r/8)) ∧
      ∀ z∈ball (0:ℂ) (r/8),HasFDerivAt v (D z) z ∧ ContDiffAt ℝ 1 v z := by
  have sub := ball_subset_ball (x:=(0:ℂ)) (show r/4≤r by linarith)
  have df (n) z (hz:z∈ball (0:ℂ) (r/4)) := (sm n z (sub hz)).1.differentiableAt (by simp)
  have du (n) z (hz:z∈ball (0:ℂ) (r/4)) := small n z (sub hz)
  have osc n := (filled_minimal_graph_uniform_curvature_and_tilt rp (sm n)
    (fun z h=>small n z h.1)).2
  have deriv (n) (z w) (hz:z∈ball (0:ℂ) (r/4)) (hw:w∈ball (0:ℂ) (r/4)) :
      ‖fderiv ℝ (u n) w-fderiv ℝ (u n) z‖≤(172032/r)*‖w-z‖ := by
    let A := fderiv ℝ (u n) w-fderiv ℝ (u n) z
    have identity : utsMgGrad A (0:ℂ) = utsMgGrad (u n) w-utsMgGrad (u n) z := by
      unfold utsMgGrad
      rw [A.hasFDerivAt.fderiv]
      rfl
    have h := norm_fderiv_le_norm_utsMgGrad (u:=(A:ℂ→ℝ)) (a:=(0:ℂ))
    rw [A.hasFDerivAt.fderiv,identity] at h
    exact h.trans (by simpa only [dist_eq_norm] using osc n z hz w hw)
  obtain ⟨σ,v,D,seq,cv,cd,uv,ud,vd,v0⟩ := uniform_first_derivative_subsequence u
    (show 0<r/4 by linarith) (by norm_num : (0:ℝ)≤1/100) (show 0≤172032/r by positivity)
    zero df du (fun n z w hz hw => (convex_ball (0:ℂ) (r/4)).norm_image_sub_le_of_norm_fderiv_le
      (df n) (du n) hz hw) deriv
  have rr : r/4/2=r/8 := by ring
  rw [rr] at cv cd uv ud vd
  refine ⟨σ,v,D,seq,v0,cv,cd,uv,ud,?_⟩
  intro z hz
  exact ⟨vd z hz,contDiffAt_one_iff.mpr
    ⟨D,ball (0:ℂ) (r/8),isOpen_ball.mem_nhds hz,cd.mono ball_subset_closedBall,vd⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.filled_graph_height_c1_subsequence
