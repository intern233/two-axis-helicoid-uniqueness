import TwoAxisHelicoid.PaperGeometricUnitNormalCore
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Normed.Order.Lattice
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology MeasureTheory
open scoped Topology RealInnerProductSpace NNReal Interval

/-- A rectifiable curve with bounded speed accumulates very little change
in clipped height when the normal line is close to a fixed direction above
the clipping plane. The curve is allowed to pass below that plane. -/
theorem clipped_height_variation_of_unoriented_normals
    (Z:ℝ→E3)(v:ℝ→E3)(n:E3){B:ℝ≥0}(lip:LipschitzWith B Z){ε:ℝ}(ep:0≤ε)
    (perp:∀t∈Icc (0:ℝ) 1,DifferentiableAt ℝ Z t→inner ℝ (v t) (deriv Z t)=0)
    (gauss:∀t∈Icc (0:ℝ) 1,1< inner ℝ n (Z t)→‖v t-n‖≤ε ∨ ‖v t+n‖≤ε):
    |max (inner ℝ n (Z 1)) 1-max (inner ℝ n (Z 0)) 1|≤ε*(B:ℝ):=by
  let h:ℝ→ℝ:=fun t=>inner ℝ n (Z t)
  let H:ℝ→ℝ:=fun t=>max (h t) 1
  have lh:LipschitzWith (‖innerSL ℝ n‖₊*B) h:=(innerSL ℝ n).lipschitzWith.comp lip
  have lH:LipschitzWith (1*(‖innerSL ℝ n‖₊*B)) H:=(lipschitzWith_sup_right (1:ℝ)).comp lh
  have ac:AbsolutelyContinuousOnInterval H 0 1:=lH.lipschitzOnWith.absolutelyContinuousOnInterval
  have bound:∀ᵐ t:ℝ,t∈Ι (0:ℝ) 1→‖deriv H t‖≤ε*(B:ℝ):=by
    filter_upwards [lip.ae_differentiableAt] with t dt it
    have tt:t∈Icc (0:ℝ) 1:=Ioc_subset_Icc_self (by simpa only [uIoc_of_le zero_le_one] using it)
    by_cases hi:1<h t
    · have eq:H=ᶠ[𝓝 t] h:=by
        filter_upwards [lh.continuous.continuousAt.eventually_const_lt hi] with a ha
        exact max_eq_left ha.le
      have der:HasDerivAt h (inner ℝ n (deriv Z t)) t:=(innerSL ℝ n).hasFDerivAt.comp_hasDerivAt t dt.hasDerivAt
      rw [eq.deriv_eq,der.deriv,Real.norm_eq_abs]
      have orth:=perp t tt dt
      have vel:‖deriv Z t‖≤(B:ℝ):=norm_deriv_le_of_lipschitz lip
      rcases gauss t tt hi with plus|minus
      · have dot:inner ℝ (n-v t) (deriv Z t)=inner ℝ n (deriv Z t):=by rw [inner_sub_left,orth,sub_zero]
        rw [←dot]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul ((norm_sub_rev _ _).trans_le plus) vel (norm_nonneg _) ep)
      · have dot:inner ℝ (v t+n) (deriv Z t)=inner ℝ n (deriv Z t):=by rw [inner_add_left,orth,zero_add]
        rw [←dot]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul minus vel (norm_nonneg _) ep)
    · have minimum:IsLocalMin H t:=by
        apply Eventually.of_forall
        intro w
        change max (h t) 1≤max (h w) 1
        rw [max_eq_right (le_of_not_gt hi)]
        exact le_max_right _ _
      rw [minimum.deriv_eq_zero,norm_zero];exact mul_nonneg ep B.2
  have total:=intervalIntegral.norm_integral_le_of_norm_le_const_ae bound
  rw [ac.integral_deriv_eq_sub,Real.norm_eq_abs] at total
  simpa only [sub_zero,abs_one,mul_one] using total

theorem geometric_normal_perpendicular_to_scaled_real_curve
    {M:Set E3}{N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {a:ℝ}(ap:0<a)(Z:ℝ→E3)(inside:∀s:ℝ,a⁻¹ • Z s∈M){t:ℝ}(dt:DifferentiableAt ℝ Z t):
    inner ℝ (N (a⁻¹ • Z t)) (deriv Z t)=0:=by
  let P:ℂ→E3:=fun z=>a⁻¹ • Z z.re
  have d:HasFDerivAt P (a⁻¹ • ((1:ℝ→L[ℝ]ℝ).smulRight (deriv Z t)).comp Complex.reCLM) (t:ℂ):=by
    exact (dt.hasDerivAt.hasFDerivAt.comp (t:ℂ) Complex.reCLM.hasFDerivAt).const_smul a⁻¹
  have tan:=normal.perpendicular P (t:ℂ) _ d (.of_forall (fun w=>inside w.re)) 1
  change inner ℝ (a⁻¹ • ((1:ℝ) • deriv Z t)) (N (a⁻¹ • Z t))=0 at tan
  rw [one_smul,real_inner_smul_left] at tan
  exact (real_inner_comm _ _).trans ((mul_eq_zero.mp tan).resolve_left (inv_ne_zero ap.ne'))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.clipped_height_variation_of_unoriented_normals
#print axioms TwoAxisHelicoid.Paper.geometric_normal_perpendicular_to_scaled_real_curve
