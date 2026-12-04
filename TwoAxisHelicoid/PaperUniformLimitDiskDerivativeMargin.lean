import TwoAxisHelicoid.FiniteGaussDifferentialConvergence
import TwoAxisHelicoid.FiniteGaussDifferentialMetric
import Mathlib.Analysis.Calculus.MeanValue
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000

theorem bounded_gauss_patches_uniform_center_derivative_margin :
    ∃ δ:ℝ,0<δ ∧ δ<1/4096 ∧ ∀ (g:ℂ→ℂ) (Y:ℂ→SurfaceEuclideanSpace) (b:ℝ),0<b →
      AnalyticOnNhd ℂ g (ball 0 (1/4096)) →
      (∀ z∈ball 0 (1/4096),‖g z‖≤6) →
      (∀ z∈ball 0 (1/4096),HasFDerivAt Y (b • coordinateToEuclidean.comp (nullRealDerivative (finiteGaussTriple (g z) 1))) z) →
      ∀z∈closedBall (0:ℂ) δ,‖fderiv ℝ Y z-fderiv ℝ Y 0‖≤b/32:=by
  let D:=fun h:ℂ=>coordinateToEuclidean.comp (nullRealDerivative (finiteGaussTriple h 1))
  have cf:Continuous (fun h:ℂ=>nullRealDerivative (finiteGaussTriple h 1)) := by
    apply continuous_nullRealDerivative.comp
    apply continuous_pi
    intro j
    fin_cases j <;> dsimp [finiteGaussTriple] <;> fun_prop
  have dc:Continuous D:=continuous_const.clm_comp cf
  have unif:UniformContinuousOn D (closedBall 0 6):=(isCompact_closedBall (0:ℂ) 6).uniformContinuousOn_of_continuous dc.continuousOn
  obtain ⟨η,ep,ed⟩:=Metric.uniformContinuousOn_iff_le.mp unif (1/32) (by norm_num)
  let r:ℝ:=1/4096
  let C:=12/r
  have rp:0<r:=by norm_num [r]
  have cp:0<C:=div_pos (by norm_num) rp
  let δ:=min (r/2) (η/C)
  have dp:0<δ:=lt_min (half_pos rp) (div_pos ep cp)
  have dr:δ<r:=(min_le_left _ _).trans_lt (half_lt_self rp)
  refine ⟨δ,dp,dr,?_⟩
  intro g Y b bp ag bound der
  have gh:‖g 0‖≤6:=bound 0 (mem_ball_self rp)
  have bd:MapsTo g (ball 0 r) (closedBall (g 0) 12):=by
    intro z hz
    apply mem_closedBall.mpr
    have tri:=dist_triangle (g z) 0 (g 0)
    rw [dist_zero_right,dist_zero_left] at tri
    linarith [bound z hz]
  have ds:closedBall (0:ℂ) δ⊆ball 0 r:=closedBall_subset_ball dr
  have close (z:ℂ) (hz:z∈closedBall 0 δ) : ‖D (g z)-D (g 0)‖≤1/32:=by
    have l:=Complex.dist_le_div_mul_dist_of_mapsTo_ball ag.differentiableOn bd (ds hz)
    have gclose:dist (g z) (g 0)≤η:=by
      apply l.trans
      change C*dist z 0≤η
      rw [dist_zero_right]
      have h:‖z‖≤η/C:=(mem_closedBall_zero_iff.mp hz).trans (min_le_right _ _)
      exact (mul_comm C ‖z‖).le.trans ((le_div_iff₀ cp).mp h)
    rw [←dist_eq_norm]
    exact ed (g z) (mem_closedBall_zero_iff.mpr (bound z (ds hz))) (g 0) (mem_closedBall_zero_iff.mpr gh) gclose
  let T:=b • D (g 0)
  have lin (z:ℂ) (hz:z∈closedBall 0 δ):‖fderiv ℝ Y z-T‖≤b/32:=by
    rw [(der z (ds hz)).fderiv]
    change ‖b • D (g z)-b • D (g 0)‖≤b/32
    rw [←smul_sub b (D (g z)) (D (g 0)),norm_smul,Real.norm_of_nonneg bp.le]
    linarith [mul_le_mul_of_nonneg_left (close z hz) bp.le]
  intro z hz
  rw [(der 0 (mem_ball_self rp)).fderiv]
  exact lin z hz
end
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.bounded_gauss_patches_uniform_center_derivative_margin
