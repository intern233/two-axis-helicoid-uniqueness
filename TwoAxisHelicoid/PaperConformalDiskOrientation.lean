import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Topology Metric
open scoped Topology ContDiff ComplexConjugate

/-- A smooth real conformal change of disk parameters has one orientation on
the entire disk. Reflecting its source if needed makes it holomorphic. -/
theorem conformal_disk_change_is_holomorphic_up_to_reflection {r:ℝ} (rp:0<r)
    {f:ℂ→ℂ} (sf:ContDiffOn ℝ ∞ f (ball 0 r))
    (conf:∀ z∈ball (0:ℂ) r,IsConformalMap (fderiv ℝ f z)) :
    AnalyticOnNhd ℂ f (ball 0 r) ∨ AnalyticOnNhd ℂ (f ∘ conj) (ball 0 r) := by
  let A:=fun z=>fderiv ℝ f z 1
  let B:=fun z=>fderiv ℝ f z I
  let P:=fun z=>‖B z-I*A z‖-‖B z+I*A z‖
  have cf:=sf.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
  have ca:ContinuousOn A (ball 0 r):=fun _ h=>(cf _ h).clm_apply continuousWithinAt_const
  have cb:ContinuousOn B (ball 0 r):=fun _ h=>(cf _ h).clm_apply continuousWithinAt_const
  have cp:ContinuousOn P (ball 0 r):=(cb.sub (continuousOn_const.mul ca)).norm.sub (cb.add (continuousOn_const.mul ca)).norm
  have alt(z:ℂ)(hz:z∈ball (0:ℂ) r):B z=I*A z ∨ B z= -(I*A z):=by
    rcases (conf z hz).is_complex_or_conj_linear with ⟨L,hL⟩ | ⟨L,hL⟩
    · left
      change fderiv ℝ f z I=I*fderiv ℝ f z 1
      rw [←hL]
      change L I=I*L 1
      simpa only [smul_eq_mul,mul_one] using L.map_smul I (1:ℂ)
    · right
      have ev(w:ℂ):L w=fderiv ℝ f z (conj w):=congrArg (fun T:ℂ→L[ℝ]ℂ=>T w) hL
      have hv:L I=I*L 1:=by simpa only [smul_eq_mul,mul_one] using L.map_smul I (1:ℂ)
      rw [ev,ev] at hv
      simp only [conj_I,map_neg,map_one] at hv
      exact neg_eq_iff_eq_neg.mp hv
  have sep(z:ℂ)(hz:z∈ball (0:ℂ) r):0<‖I*A z+(I*A z)‖:=by
    have a:A z≠0:=fun H=>one_ne_zero ((conf z hz).injective (H.trans (map_zero _).symm))
    exact norm_pos_iff.mpr (by rw [←two_mul];exact mul_ne_zero (by norm_num) (mul_ne_zero I_ne_zero a))
  have casesP(z:ℂ)(hz:z∈ball (0:ℂ) r):(P z<0 ∧ B z=I*A z) ∨ (0<P z ∧ B z= -(I*A z)):=by
    rcases alt z hz with H|H
    · left;refine ⟨?_,H⟩
      simpa only [P,H,sub_self,norm_zero,zero_sub,Left.neg_neg_iff] using sep z hz
    · right;refine ⟨?_,H⟩
      simpa only [P,H,neg_add_cancel,norm_zero,sub_zero,←neg_add',norm_neg] using sep z hz
  have nz(z:ℂ)(hz:z∈ball (0:ℂ) r):P z≠0:=(casesP z hz).elim (fun H=>H.1.ne) (fun H=>H.1.ne')
  have same {u v:ℂ}(hu:u∈ball (0:ℂ) r)(hv:v∈ball (0:ℂ) r)(neg:P u<0)(pos:0<P v):False:=by
    obtain ⟨z,hz,zero⟩:=(convex_ball (0:ℂ) r).isPreconnected.intermediate_value hu hv cp (show (0:ℝ)∈Icc (P u) (P v) from ⟨neg.le,pos.le⟩)
    exact nz z hz zero
  have mem0:(0:ℂ)∈ball 0 r:=mem_ball_self rp
  have dr(z:ℂ)(hz:z∈ball (0:ℂ) r):DifferentiableAt ℝ f z:=(sf.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  rcases casesP 0 mem0 with h|h
  · left
    apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    intro z hz
    have orient:=((casesP z hz).resolve_right (fun pos=>same mem0 hz h.1 pos.1)).2
    exact (differentiableAt_complex_iff_differentiableAt_real.mpr ⟨dr z hz,orient⟩).differentiableWithinAt
  · right
    apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    intro z hz
    have H:conj z∈ball (0:ℂ) r:=by simpa only [mem_ball_zero_iff,norm_conj] using hz
    have orient:=((casesP (conj z) H).resolve_left (fun neg=>same H mem0 neg.1 h.1)).2
    have dif:HasFDerivAt (f ∘ conj) ((fderiv ℝ f (conj z)).comp (conjCLE:ℂ→L[ℝ]ℂ)) z:=
      (dr _ H).hasFDerivAt.comp z conjCLE.hasFDerivAt
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_complex_iff_differentiableAt_real.mpr
    refine ⟨dif.differentiableAt,?_⟩
    rw [dif.fderiv]
    change fderiv ℝ f (conj z) (conj I)=I*fderiv ℝ f (conj z) (conj 1)
    simp only [conj_I,map_neg,map_one]
    exact neg_eq_iff_eq_neg.mpr orient

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.conformal_disk_change_is_holomorphic_up_to_reflection
