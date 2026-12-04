import TwoAxisHelicoid.PaperRawOrderedQuadrantFlux
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Real MeasureTheory
open scoped Interval Topology

/-- Integrating a radially exponential remainder over any translated
quarter circle has cost independent of its radius. -/
theorem quarter_circle_exponential_error_uniform {x R d:ℝ}(xp:0≤x)(rp:0<R)(dp:0<d):
    (∫t in (0:ℝ)..Real.pi/2,R*Real.exp (-d*(x+R*Real.cos t)))≤Real.pi/(2*d):=by
  let b:=2*d*R/Real.pi
  have bp:0<b:=by dsimp [b];positivity
  let f(t:ℝ):=R*Real.exp (-d*(x+R*Real.cos t))
  let g(t:ℝ):=R*Real.exp (b*(t-Real.pi/2))
  have cf:Continuous f:=by dsimp [f];fun_prop
  have cg:Continuous g:=by dsimp [g];fun_prop
  have order(t:ℝ)(ht:t∈Icc (0:ℝ) (Real.pi/2)):f t≤g t:=by
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) rp.le
    have h:=Real.one_sub_mul_le_cos ht.1 ht.2
    have rhs:b*(t-Real.pi/2)= -d*R*(1-2/Real.pi*t):=by dsimp [b];field_simp;ring
    rw [rhs]
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h rp.le) dp.le,mul_nonneg dp.le xp]
  let G(t:ℝ):=(R/b)*Real.exp (b*(t-Real.pi/2))
  have der(t:ℝ):HasDerivAt G (g t) t:=by
    have inr:HasDerivAt (fun s:ℝ=>b*(s-Real.pi/2)) b t:=by simpa using ((hasDerivAt_id t).sub_const (Real.pi/2)).const_mul b
    convert inr.exp.const_mul (R/b) using 1
    dsimp [g];field_simp
  calc
    _≤∫t in (0:ℝ)..Real.pi/2,g t:=intervalIntegral.integral_mono_on (by positivity) (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _) order
    _=G (Real.pi/2)-G 0:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>der t) (cg.intervalIntegrable _ _)
    _≤R/b:=by dsimp [G];simp only [sub_self,mul_zero,Real.exp_zero,mul_one];exact sub_le_self _ (mul_nonneg (div_nonneg rp.le bp.le) (Real.exp_pos _).le)
    _=Real.pi/(2*d):=by dsimp [b];field_simp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.quarter_circle_exponential_error_uniform
