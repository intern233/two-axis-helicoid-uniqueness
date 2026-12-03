import TwoAxisHelicoid.PaperNormalGraphNormInstances
import TwoAxisHelicoid.PaperGraphHessianPicone
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option synthInstance.maxSize 1500
noncomputable section
namespace TwoAxisHelicoid.Paper
open scoped NormalGraphNorms
open Set Function Filter Metric Topology MeasureTheory Complex
open scoped Topology ContDiff Interval

/-- Uniform ellipticity of the pure slope part of the unperturbed area
Hessian in a conformal chart, expressed using the true operator norm. -/
theorem complex_covector_norm_sq_le (v:ℂ→L[ℝ]ℝ) : ‖v‖^2 ≤ 2*((v 1)^2+(v I)^2) := by
  have n:‖v‖≤|v 1|+|v I|:=by
    apply v.opNorm_le_bound (by positivity)
    intro z
    have eq:z=z.re • (1:ℂ)+z.im • I:=by simp [Algebra.smul_def]
    have d:v z=z.re*v 1+z.im*v I:=by
      conv_lhs => rw [eq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    calc
      ‖v z‖ = |z.re*v 1+z.im*v I| := by rw [d,Real.norm_eq_abs]
      _ ≤ |z.re| * |v 1|+|z.im| * |v I|:=by simpa [abs_mul] using abs_add_le (z.re*v 1) (z.im*v I)
      _ ≤ ‖z‖ * |v 1|+‖z‖ * |v I|:=by gcongr <;> first | exact abs_re_le_norm _ | exact abs_im_le_norm _
      _ = (|v 1|+|v I|)*‖z‖:=by ring
  nlinarith [sq_nonneg (|v 1|-|v I|),sq_abs (v 1),sq_abs (v I),norm_nonneg v,
    mul_self_le_mul_self (norm_nonneg v) n]

theorem graph_hessian_op_error {J:Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
    (H K:J→L[ℝ]J→L[ℝ]ℝ) (v:J) :
    |H v v-K v v|≤‖H-K‖ * ‖v‖^2 := by
  have e:=((H-K) v).le_opNorm v
  have b:=(H-K).le_opNorm v
  calc
    |H v v-K v v| = ‖(H-K) v v‖:=by simp [Real.norm_eq_abs]
    _ ≤ ‖(H-K) v‖ * ‖v‖:=e
    _ ≤ (‖H-K‖ * ‖v‖)*‖v‖:=mul_le_mul_of_nonneg_right b (norm_nonneg _)
    _ = _:=by ring

theorem near_conformal_graph_hessian_slope_nonnegative
    {H K : (ℝ × (ℂ →L[ℝ] ℝ)) →L[ℝ] ((ℝ × (ℂ →L[ℝ] ℝ)) →L[ℝ] ℝ)}
    (slope:∀ v:ℂ→L[ℝ]ℝ,K (0,v) (0,v)=(v 1)^2+(v I)^2) (near:‖H-K‖≤1/2) (v:ℂ→L[ℝ]ℝ) :
    0≤H (0,v) (0,v) := by
  have norm:‖((0:ℝ),v)‖=‖v‖:=by simp [Prod.norm_def]
  have e:=graph_hessian_op_error H K ((0:ℝ),v)
  rw [norm,slope] at e
  have b:=abs_le.mp (e.trans (mul_le_mul_of_nonneg_right near (sq_nonneg ‖v‖)))
  linarith [complex_covector_norm_sq_le v,b.1]

end TwoAxisHelicoid.Paper
