import TwoAxisHelicoid.FiniteGaussDifferentialConvergence
import TwoAxisHelicoid.FiniteGaussDifferentialMetric
import Mathlib.Analysis.Calculus.MeanValue
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000

/-- A fixed small disk works at every center of every normalized actual
Gauss chart with Gauss bound six. The lower chord estimate controls the
whole closed disk, rather than just radial lengths or derivatives. -/
theorem bounded_gauss_patches_uniform_bilipschitz_subdisk :
    ∃ δ:ℝ,0<δ ∧ δ<1/4096 ∧ ∀ (g:ℂ→ℂ) (Y:ℂ→SurfaceEuclideanSpace) (b:ℝ),0<b →
      AnalyticOnNhd ℂ g (ball 0 (1/4096)) →
      (∀ z∈ball 0 (1/4096),‖g z‖≤6) →
      (∀ z∈ball 0 (1/4096),HasFDerivAt Y (b • coordinateToEuclidean.comp (nullRealDerivative (finiteGaussTriple (g z) 1))) z) →
      ∀ u∈closedBall 0 δ,∀ v∈closedBall 0 δ,
        (b/4)*dist u v≤dist (Y u) (Y v) ∧ dist (Y u) (Y v)≤(20*b)*dist u v := by
  let D:=fun h:ℂ=>coordinateToEuclidean.comp (nullRealDerivative (finiteGaussTriple h 1))
  have cf:Continuous (fun h:ℂ=>nullRealDerivative (finiteGaussTriple h 1)) := by
    apply continuous_nullRealDerivative.comp
    apply continuous_pi
    intro j
    fin_cases j <;> dsimp [finiteGaussTriple] <;> fun_prop
  have dc:Continuous D:=continuous_const.clm_comp cf
  have unif:UniformContinuousOn D (closedBall 0 6):=(isCompact_closedBall (0:ℂ) 6).uniformContinuousOn_of_continuous dc.continuousOn
  obtain ⟨η,ep,ed⟩:=Metric.uniformContinuousOn_iff_le.mp unif (1/4) (by norm_num)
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
  have close (z:ℂ) (hz:z∈closedBall 0 δ) : ‖D (g z)-D (g 0)‖≤1/4:=by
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
  have lin (z:ℂ) (hz:z∈closedBall 0 δ):‖fderiv ℝ Y z-T‖≤b/4:=by
    rw [(der z (ds hz)).fderiv]
    change ‖b • D (g z)-b • D (g 0)‖≤b/4
    rw [←smul_sub b (D (g z)) (D (g 0)),norm_smul,Real.norm_of_nonneg bp.le]
    linarith [mul_le_mul_of_nonneg_left (close z hz) bp.le]
  have vel (w:ℂ):‖T w‖=b*((1+normSq (g 0))/2)*‖w‖:=by
    change ‖b • coordinateToEuclidean (nullRealDerivative (finiteGaussTriple (g 0) 1) w)‖=_
    rw [norm_smul,Real.norm_of_nonneg bp.le,finite_gauss_differential_speed];ring
  have normg:normSq (g 0)≤36:=by
    rw [normSq_eq_norm_sq];nlinarith [mul_nonneg (sub_nonneg.mpr gh) (by have:=norm_nonneg (g 0);linarith : 0≤6+‖g 0‖)]
  intro u hu v hv
  have err:‖Y u-Y v-T (u-v)‖≤b/4*‖u-v‖:=(convex_closedBall (0:ℂ) δ).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz=>(der z (ds hz)).differentiableAt) lin hv hu
  have low: b/2*‖u-v‖≤‖T (u-v)‖:=by
    rw [vel];apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    nlinarith [mul_nonneg bp.le (normSq_nonneg (g 0))]
  have high: ‖T (u-v)‖≤(19*b)*‖u-v‖:=by
    rw [vel];apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left normg bp.le]
  have sub:‖T (u-v)‖≤‖Y u-Y v‖+‖Y u-Y v-T (u-v)‖:=by
    calc ‖T (u-v)‖=‖(Y u-Y v)-(Y u-Y v-T (u-v))‖:=by congr 1;abel
         _≤_:=norm_sub_le _ _
  have add:‖Y u-Y v‖≤‖Y u-Y v-T (u-v)‖+‖T (u-v)‖:=by
    calc ‖Y u-Y v‖=‖Y u-Y v-T (u-v)+T (u-v)‖:=by rw [sub_add_cancel]
         _≤_:=norm_add_le _ _
  rw [dist_eq_norm,dist_eq_norm]
  constructor
  · linarith
  · nlinarith [mul_nonneg bp.le (norm_nonneg (u-v))]
end
end TwoAxisHelicoid.Paper
