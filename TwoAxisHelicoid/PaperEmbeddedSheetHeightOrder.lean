import TwoAxisHelicoid.PaperStrictAngularSheetOrdering

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Topology Metric
open scoped Topology

/-- The complex phase returns exactly after one turn of either
orientation. -/
theorem exponential_log_angular_period {k:ℝ}(ak:|k|=2*Real.pi)(t s:ℝ):
    Complex.exp ((t:ℂ)+((k*(s+1):ℝ):ℂ)*I)=Complex.exp ((t:ℂ)+((k*s:ℝ):ℂ)*I):=by
  have p:0<2*Real.pi:=by positivity
  have cases: k=2*Real.pi ∨ k= -(2*Real.pi):=(abs_eq_abs.mp (ak.trans (abs_of_pos p).symm))
  have period:Complex.exp ((k:ℂ)*I)=1:=by
    rcases cases with e|e <;> rw [e] <;> push_cast
    · exact Complex.exp_two_pi_mul_I
    · rw [neg_mul,Complex.exp_neg,Complex.exp_two_pi_mul_I,inv_one]
  rw [show (t:ℂ)+((k*(s+1):ℝ):ℂ)*I=(t+((k*s:ℝ):ℂ)*I)+(k:ℂ)*I by push_cast;ring,
    Complex.exp_add _ ((k:ℂ)*I),period,mul_one]

/-- Every single turn strictly decreases height on an embedded
quadrant whose sheets converge to the support plane. This holds
throughout the full outward radial range. -/
theorem embedded_log_quadrant_strict_height_order
    (Q:C(Ici (0:ℝ)×Ici (0:ℝ),E3))(inj:Injective Q)(P:E3→L[ℝ]ℂ)(T:E3→L[ℝ]ℝ)
    (split:∀v,‖v‖≤‖P v‖+|T v|){k:ℝ}(ak:|k|=2*Real.pi){p:ℂ}
    (project:∀z:Ici (0:ℝ)×Ici (0:ℝ),P (Q z)=Complex.exp (((z.1:ℝ):ℂ)+((k*(z.2:ℝ):ℝ):ℂ)*I)*p)
    (pos:∀z,0<T (Q z))(dec:∀R e:ℝ,0<e→∃N:ℕ,∀z:Ici (0:ℝ)×Ici (0:ℝ),(z.1:ℝ)≤R→(N:ℝ)≤z.2→T (Q z)<e):
    ∀(t u:Ici (0:ℝ)),T (Q (t,⟨(u:ℝ)+1,show 0≤(u:ℝ)+1 from add_nonneg u.2 zero_le_one⟩))<T (Q (t,u)):=by
  apply positive_decaying_quadrant_sheets_strictly_decrease ⟨T ∘ Q,T.continuous.comp Q.continuous⟩ pos _ dec
  intro t u same
  let v:Ici (0:ℝ):=⟨(u:ℝ)+1,show 0≤(u:ℝ)+1 from add_nonneg u.2 zero_le_one⟩
  have pk:P (Q (t,v))=P (Q (t,u)):=by
    rw [project,project,show (v:ℝ)=(u:ℝ)+1 from rfl,exponential_log_angular_period ak]
  change T (Q (t,v))=T (Q (t,u)) at same
  have b:=split (Q (t,v)-Q (t,u))
  rw [map_sub,map_sub,pk,same,sub_self,sub_self,norm_zero,abs_zero,add_zero] at b
  have e:=inj (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm b (norm_nonneg _))))
  have eq:(u:ℝ)+1=(u:ℝ):=congrArg (fun z:Ici (0:ℝ)×Ici (0:ℝ)=>(z.2:ℝ)) e
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.exponential_log_angular_period
#print axioms TwoAxisHelicoid.Paper.embedded_log_quadrant_strict_height_order
