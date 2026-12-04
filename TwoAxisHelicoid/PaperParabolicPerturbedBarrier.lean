import TwoAxisHelicoid.PaperParabolicBarrierPositiveTrace
import TwoAxisHelicoid.PaperParabolicExponentialAbsorption
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex Real
open scoped BigOperators

def parabolicExponentialCoefficients (a:ℂ→Fin 2→Fin 2→ℝ) (b:ℂ→Fin 2→ℝ) (X α:ℝ):Prop:=
  ∃ C:ℝ,0≤C ∧ ∃ c:ℝ,0<c ∧ ∀ᶠ x:ℝ in atTop,∀z∈parabolicWedge X α,z.re=x→
    (∀i j,|a z i j-(if i=j then 1 else 0)|≤C*Real.exp (-c*x)) ∧ (∀i,|b z i|≤C*Real.exp (-c*x))

theorem parabolic_perturbed_barrier (a:ℂ→Fin 2→Fin 2→ℝ) (b:ℂ→Fin 2→ℝ) {X α m:ℝ}
    (ap:0≤α) (hm:1<m) (top:m≤11/10) (bounds:parabolicExponentialCoefficients a b X α):
    ∀ᶠ x:ℝ in atTop,∀z∈parabolicWedge X α,z.re=x→0<parabolicOp a b (parabolicBarrier m ((m-1)/4)) z:=by
  obtain ⟨C,Cp,c,cp,close⟩:=bounds
  let η:ℝ:=(m-1)/4
  let E:=ParabolicPotential.barrier m η
  let k:ℝ:=(m-1)/64
  have kp:0<k:=by dsimp [k];linarith
  have Pp:0≤m+2:=by linarith
  have jets (i j:Fin 2):=(parabolic_absorb_positive_power ((E.differentiate j).differentiate i) ap Cp cp kp Pp)
  have first (i:Fin 2):=(parabolic_absorb_positive_power (E.differentiate i) ap Cp cp kp Pp)
  filter_upwards [eventually_gt_atTop (0:ℝ),close,Filter.eventually_all.mpr (fun i=>Filter.eventually_all.mpr (jets i)),Filter.eventually_all.mpr first] with x xp coef quad lin
  intro z hz zr
  have pos:0<z.re:=zr ▸ xp
  have nz:z≠0:=fun e=>by rw [e,zero_re] at pos;exact pos.false
  let f:=parabolicBarrier m η
  have jf:E.eval=f:=ParabolicPotential.eval_barrier ..
  have rad:(parabolicRad (-(m+2)) z)=parabolicRad (-m-2) z:=by rw [show -(m+2)= -m-2 by ring]
  have side:|z.im|≤x^(1+α):=zr ▸ hz.2.le
  have mat (i j:Fin 2): -(k*parabolicRad (-m-2) z)≤(a z i j-(if i=j then 1 else 0))*parabolicD i (parabolicD j f) z:=by
    apply neg_le_of_abs_le
    rw [abs_mul,←jf,E.eval_second _ _ nz]
    exact (mul_le_mul_of_nonneg_right ((coef z hz zr).1 i j) (abs_nonneg _)).trans (rad ▸ quad i j z zr side)
  have vec (i:Fin 2): -(k*parabolicRad (-m-2) z)≤b z i*parabolicD i f z:=by
    apply neg_le_of_abs_le
    rw [abs_mul,←jf,E.eval_partial _ nz]
    exact (mul_le_mul_of_nonneg_right ((coef z hz zr).2 i) (abs_nonneg _)).trans (rad ▸ lin i z zr side)
  have base:=parabolicLap_lower hm top pos
  change (m-1)/8*parabolicRad (-m-2) z≤parabolicLap f z at base
  have rp:0<parabolicRad (-m-2) z:=by rw [parabolicRad_norm];exact Real.rpow_pos_of_pos (norm_pos_iff.mpr nz) _
  have gap:0<(m-1)*parabolicRad (-m-2) z:=mul_pos (sub_pos.mpr hm) rp
  change 0<parabolicOp a b f z
  rw [parabolicOp,Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two]
  rw [parabolicLap] at base
  have h00:=mat 0 0
  have h01:=mat 0 1
  have h10:=mat 1 0
  have h11:=mat 1 1
  norm_num [k] at h00 h01 h10 h11
  have l0:=vec 0
  have l1:=vec 1
  dsimp [k] at l0 l1
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.parabolic_perturbed_barrier
