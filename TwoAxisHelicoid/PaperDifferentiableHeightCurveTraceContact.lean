import TwoAxisHelicoid.PaperCompactClusterStrictTraceTest
import Mathlib.Analysis.Calculus.Deriv.Slope
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- A differentiable physical curve with a genuine height parameter admits
a strict positive two-plane-trace upper test at each differentiability
point. The set need only be contained in the curve locally. -/
theorem differentiable_height_graph_has_strict_two_plane_maximum
    (Z:Set E3) (h:E3→L[ℝ]ℝ) (γ:ℝ→E3) (inverse:LeftInverse h γ) (t:ℝ)
    (der:DifferentiableAt ℝ γ t) (agrees:∀ᶠ y in 𝓝 (γ t), y∈Z→γ (h y)=y) :
    HasStrictTwoPlaneMaximum Z (γ t) := by
  let v:=deriv γ t
  have ider:=h.hasFDerivAt.comp_hasDerivAt t der.hasDerivAt
  have ident : h ∘ γ = id := funext inverse
  rw [ident] at ider
  have nonzero:v≠0:=by
    intro zero
    have eq: h v = (1:ℝ) := ider.unique (hasDerivAt_id t)
    rw [zero,map_zero] at eq;exact zero_ne_one eq
  let e:=‖v‖⁻¹ • v
  have vp:=norm_pos_iff.mpr nonzero
  have un:‖e‖=1:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr vp),inv_mul_cancel₀ vp.ne']
  have ip:inner ℝ e v=‖v‖:=by
    rw [show e=‖v‖⁻¹ • v from rfl,real_inner_smul_left,real_inner_self_eq_norm_sq];field_simp
  let F:=singularQuadraticTest (γ t) e (3/2)
  let Q:=singularQuadraticTest 0 e (3/2)
  have Qneg: Q v<0:=by
    simp only [Q,singularQuadraticTest,sub_zero,real_inner_self_eq_norm_sq,ip]
    nlinarith only [sq_pos_of_pos vp]
  have sqs : Tendsto (slope γ t) (𝓝[≠] t) (𝓝 v) := hasDerivAt_iff_tendsto_slope.mp der.hasDerivAt
  have near : ∀ᶠ u in 𝓝[≠] t, Q (slope γ t u)<0 :=
    ((singularQuadraticTest_smooth 0 e (3/2)).continuous.continuousAt.tendsto.comp sqs).eventually
      (isOpen_Iio.mem_nhds Qneg)
  rw [eventually_nhdsWithin_iff] at near
  have hn : Tendsto h (𝓝 (γ t)) (𝓝 t) := by
    have ht := h.continuous.tendsto (γ t)
    rwa [inverse t] at ht
  have strict : ∀ᶠ y in 𝓝 (γ t), y∈Z → y≠γ t → F y<F (γ t) := by
    filter_upwards [agrees,hn.eventually near] with y hy hn
    intro zy neq
    have same:=hy zy
    have diff:h y≠t:=fun ht=>neq (same.symm.trans (congrArg γ ht))
    have neg:=hn diff
    let b:=(h y-t)⁻¹
    have nz:b≠0:=inv_ne_zero (sub_ne_zero.mpr diff)
    have sl:slope γ t (h y)=b • (y-γ t):=by rw [slope_def_module,same]
    have scale:Q (slope γ t (h y))=b^2*F y:=by
      rw [sl];simp only [Q,F,singularQuadraticTest,sub_zero,real_inner_smul_left,real_inner_smul_right];ring
    rw [scale] at neg
    have fy:F y<0:=neg_of_mul_neg_right neg (sq_nonneg b)
    simpa only [F,singularQuadraticTest,sub_self,inner_zero_left,inner_zero_right,zero_pow (by decide : 2≠0),mul_zero,sub_zero] using fy
  obtain ⟨ρ,rp,good⟩:=Metric.mem_nhds_iff.mp strict
  exact ⟨ρ,F,rp,singularQuadraticTest_smooth _ _ _,fun y _ v w=>singularQuadraticTest_two_plane_trace un y v w,
    fun y hy=>good hy.2 hy.1⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.differentiable_height_graph_has_strict_two_plane_maximum
