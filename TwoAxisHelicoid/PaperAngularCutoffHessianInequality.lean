import TwoAxisHelicoid.PaperBoundedAngularTraceControlsLocalEnergy
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter MeasureTheory
/-- Pointwise bookkeeping for the physical Hessian trace after angular
restriction. The positive and potentially negative regions have separate
actual angular and spatial supports. -/
theorem angular_cutoff_trace_inequality {Y Z:Type*} (A W V:Set Y) (U K:Set Z) (X:Y→Z)
    (D H η:Y→ℝ) (dn:∀z,0≤D z) (θ:∀z,0≤η z ∧ η z≤1)
    (one:∀z∈W,η z=1) (van:∀z∉V,η z=0) {C c:ℝ} (cp:0≤C)
    (high:∀z∈A,X z∈U→c*D z≤H z) (nonneg:∀z∈A,X z∉K→0≤H z)
    (lower:∀z∈A,-(C*D z)≤H z):
    let E:={z:Y|(z∈A ∧ z∈W) ∧ X z∈U}
    let B:={z:Y|(z∈A ∧ z∈V) ∧ X z∈K}
    ∀z:Y,c*E.indicator D z≤A.indicator (fun w=>η w*H w) z+C*B.indicator D z:=by
  intro E B z
  have cn:0≤C*B.indicator D z:=mul_nonneg cp (indicator_nonneg (fun y _=>dn y) z)
  by_cases ae:z∈A
  · rw [indicator_of_mem ae]
    by_cases mem:z∈E
    · rw [indicator_of_mem mem,one z mem.1.2,one_mul]
      exact (high z ae mem.2).trans (le_add_of_nonneg_right cn)
    rw [indicator_of_notMem mem,mul_zero]
    by_cases sign:0≤H z
    · exact add_nonneg (mul_nonneg (θ z).1 sign) cn
    by_cases zv:z∈V
    · have zk:X z∈K:=by_contra fun miss=>sign (nonneg z ae miss)
      have zb:z∈B:=⟨⟨ae,zv⟩,zk⟩
      rw [indicator_of_mem zb]
      have h:H z≤η z*H z:=by simpa only [one_mul] using mul_le_mul_of_nonpos_right (θ z).2 (le_of_not_ge sign)
      linarith [lower z ae]
    · rw [van z zv,zero_mul,zero_add];exact cn
  · have ez:z∉E:=fun h=>ae h.1.1
    rw [indicator_of_notMem ae,indicator_of_notMem ez,mul_zero,zero_add]
    exact cn
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.angular_cutoff_trace_inequality
