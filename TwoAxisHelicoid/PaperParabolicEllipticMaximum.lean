import TwoAxisHelicoid.PaperParabolicMaximumHessian
import TwoAxisHelicoid.PaperParabolicPerturbedBarrier
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex
open scoped ContDiff

theorem parabolicOp_at_maximum (a:ℂ→Fin 2→Fin 2→ℝ) (b:ℂ→Fin 2→ℝ) {f:ℂ→ℝ} {z:ℂ}
    (sm:ContDiffAt ℝ 2 f z) (mx:IsLocalMax f z)
    (close:∀i j,|a z i j-(if i=j then 1 else 0)|≤1/4):parabolicOp a b f z≤0:=by
  let B:=fderiv ℝ (fderiv ℝ f) z
  have h (u:ℂ):B u u≤0:=parabolic_local_maximum_hessian sm mx u
  have sym:B 1 I=B I 1:=sm.isSymmSndFDerivAt (by norm_num) 1 I
  have pm:=h (1+I)
  have mm:=h (1-I)
  simp only [map_add,map_sub,add_apply,sub_apply,←sym] at pm mm
  have aa:|B 1 I|≤ -(B 1 1+B I I)/2:=abs_le.mpr ⟨by linarith,by linarith⟩
  have d i j:parabolicD i (parabolicD j f) z=B (parabolicBasis i) (parabolicBasis j):=parabolic_hessian_apply sm _ _
  have zero i:parabolicD i f z=0:=by rw [parabolicD,mx.fderiv_eq_zero];rfl
  have a0:=close 0 0
  have a1:=close 1 1
  have ao:=close 0 1
  have ar:=close 1 0
  norm_num at a0 a1 ao ar
  have x0:3/4≤a z 0 0:=by linarith [(abs_le.mp a0).1]
  have x1:3/4≤a z 1 1:=by linarith [(abs_le.mp a1).1]
  have os:|a z 0 1+a z 1 0|≤1/2:=(abs_add_le ..).trans (by linarith)
  have xy:(a z 0 1+a z 1 0)*B 1 I≤1/2*(-(B 1 1+B I I)/2):=
    (le_abs_self _).trans (by rw [abs_mul];exact mul_le_mul os aa (abs_nonneg _) (by norm_num))
  unfold parabolicOp
  simp only [Fin.sum_univ_two,d,zero,mul_zero,add_zero,show parabolicBasis 0=1 from rfl,show parabolicBasis 1=I from rfl]
  rw [←sym]
  linarith [mul_le_mul_of_nonpos_right x0 (h 1),mul_le_mul_of_nonpos_right x1 (h I),h 1,h I]

theorem parabolic_eventually_elliptic {X α:ℝ} {a:ℂ→Fin 2→Fin 2→ℝ} {b:ℂ→Fin 2→ℝ}
    (bounds:parabolicExponentialCoefficients a b X α):
    ∀ᶠ x:ℝ in atTop,∀z∈parabolicWedge X α,z.re=x→∀i j,|a z i j-(if i=j then 1 else 0)|≤1/4:=by
  obtain ⟨C,_,c,cp,event⟩:=bounds
  have decay:Tendsto (fun x:ℝ=>C*(x^(0:ℝ)*Real.exp (-c*x))) atTop (𝓝 (C*0)):=
    tendsto_const_nhds.mul (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 c cp)
  simp only [Real.rpow_zero,one_mul,mul_zero] at decay
  filter_upwards [event,decay.eventually_le_const (by norm_num : (0:ℝ)<1/4)] with x hs low
  exact fun z hz zr i j=>((hs z hz zr).1 i j).trans low
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.parabolicOp_at_maximum
