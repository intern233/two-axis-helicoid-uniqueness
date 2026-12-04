import TwoAxisHelicoid.PaperFiniteBoundedGaussCoordinates
import Mathlib.Analysis.Complex.Liouville

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Metric Function Filter Topology
open scoped Topology

/-- Cauchy's estimate uniformly over the central half of a disk,
applied simultaneously to every derivative order. -/
theorem bounded_holomorphic_disk_has_uniform_interior_jets {F:Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f:ℂ→F}
    {r B:ℝ} (rp:0<r) (an:AnalyticOnNhd ℂ f (ball 0 r)) (bound:∀ z∈ball (0:ℂ) r,‖f z‖≤B) :
    ∀ n:ℕ,∀ z∈closedBall (0:ℂ) (r/2),‖iteratedDeriv n f z‖≤n.factorial*B/(r/4)^n := by
  intro n z hz
  have radius:0<r/4:=div_pos rp (by norm_num)
  have inside:closedBall z (r/4)⊆ball (0:ℂ) r:=by
    intro u hu
    apply (dist_triangle u z 0).trans_lt
    have zz:dist z 0≤r/2:=hz
    have uz:dist u z≤r/4:=hu
    linarith
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n radius
  · refine ⟨fun w hw=>(an w (inside (ball_subset_closedBall hw))).differentiableAt.differentiableWithinAt,?_⟩
    exact an.continuousOn.mono ((closure_minimal ball_subset_closedBall isClosed_closedBall).trans inside)
  · exact fun w hw=>bound _ (inside (sphere_subset_closedBall hw))

/-- Uniform *all-order* jets of the holomorphic Weierstrass differential
in the bounded Gauss coordinate, even when its curvature at the center
vanishes. No lower curvature or nonzero Gauss derivative is required. -/
theorem finite_gauss_weierstrass_jet_bounds {G:ℂ→ℂ} {r:ℝ} (rp:0<r)
    (analytic:AnalyticOnNhd ℂ G (ball 0 r)) (bounded:∀ z∈ball (0:ℂ) r,‖G z‖≤6) :
    (∀ n:ℕ,∀ z∈closedBall (0:ℂ) (r/2),‖iteratedDeriv n G z‖≤n.factorial*6/(r/4)^n) ∧
    ∀ n:ℕ,∀ i:Fin 3,∀ z∈closedBall (0:ℂ) (r/2),
      ‖iteratedDeriv n (fun w=>finiteGaussTriple (G w) 1 i) z‖≤n.factorial*37/(r/4)^n := by
  refine ⟨bounded_holomorphic_disk_has_uniform_interior_jets rp analytic bounded,?_⟩
  intro n i
  apply bounded_holomorphic_disk_has_uniform_interior_jets rp (B:=37) (n:=n)
  · intro z hz
    have ag:=analytic z hz
    fin_cases i
    · exact ((analyticAt_const.sub (ag.pow 2)).mul analyticAt_const).div_const
    · exact ((analyticAt_const.mul (analyticAt_const.add (ag.pow 2))).mul analyticAt_const).div_const
    · exact ag.mul analyticAt_const
  · intro z hz
    have b:=bounded z hz
    have sq:‖G z‖^2≤36:=by nlinarith [mul_nonneg (sub_nonneg.mpr b) (show 0≤6+‖G z‖ by positivity)]
    fin_cases i
    · change ‖(1-G z^2)*1/2‖≤37
      rw [mul_one,norm_div]
      have v:=norm_sub_le (1:ℂ) (G z^2)
      rw [norm_one,norm_pow] at v
      norm_num
      linarith
    · change ‖I*(1+G z^2)*1/2‖≤37
      rw [mul_one,norm_div,norm_mul,norm_I,one_mul]
      have v:=norm_add_le (1:ℂ) (G z^2)
      rw [norm_one,norm_pow] at v
      norm_num
      linarith
    · change ‖G z*1‖≤37
      rw [mul_one]
      linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_gauss_weierstrass_jet_bounds
