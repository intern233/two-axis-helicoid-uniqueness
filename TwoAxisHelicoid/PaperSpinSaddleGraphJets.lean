import TwoAxisHelicoid.PaperSpinSaddleBumpProfile
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex
open scoped Topology ContDiff
theorem spin_saddle_graph_even (a e x:ℝ):spinSaddleGraph a e (-x)=spinSaddleGraph a e x := by
  simp [spinSaddleGraph,spinSaddleBump,neg_div]

theorem spin_saddle_graph_tail_jet {a e x:ℝ} (ap:0<a) (big:2*a<x) :
    spinSaddleGraph a e x=x ∧ deriv (spinSaddleGraph a e) x=1 ∧
    spinSaddleGraph a e (-x)=x ∧ deriv (spinSaddleGraph a e) (-x)= -1 := by
  have pos:0<x := lt_trans (by positivity:0<2*a) big
  have right:spinSaddleGraph a e =ᶠ[𝓝 x] id := by
    filter_upwards [lt_mem_nhds big] with y m
    have yp:0<y := lt_trans (by positivity:0<2*a) m
    rw [spinSaddleGraph_tails ap (by rw [abs_of_pos yp];exact m.le),abs_of_pos yp,id_eq]
  have left:spinSaddleGraph a e =ᶠ[𝓝 (-x)] (fun y=> -y) := by
    filter_upwards [gt_mem_nhds (neg_lt_neg big)] with y m
    have yn:y<0 := lt_trans m (by linarith)
    rw [spinSaddleGraph_tails ap (by rw [abs_of_neg yn];linarith),abs_of_neg yn]
  exact ⟨right.self_of_nhds,right.deriv_eq.trans (hasDerivAt_id x).deriv,by simpa only [neg_neg] using left.self_of_nhds,
    left.deriv_eq.trans ((hasDerivAt_id' (-x)).neg.deriv)⟩

def spinSaddlePositiveJet (a e:ℝ) (t:ℝ):ℂ × ℂ :=
  ((spinSaddleGraph a e t:ℂ)+(t:ℂ)*I,((deriv (spinSaddleGraph a e) t:ℝ):ℂ)+I)
def spinSaddleNegativeJet (a e:ℝ) (t:ℝ):ℂ × ℂ :=
  ((t:ℂ)+(spinSaddleGraph a e t:ℂ)*I,1+((deriv (spinSaddleGraph a e) t:ℝ):ℂ)*I)

theorem spin_saddle_chart_jets_continuous {a e:ℝ} (ap:0<a) (ep:0<e) :
    Continuous (spinSaddlePositiveJet a e) ∧ Continuous (spinSaddleNegativeJet a e) := by
  have h:=spinSaddleGraph_smooth ap ep
  have d:Continuous (deriv (spinSaddleGraph a e)) := h.continuous_deriv (by simp)
  have c:=h.continuous
  constructor
  · unfold spinSaddlePositiveJet; fun_prop
  · unfold spinSaddleNegativeJet; fun_prop

theorem spin_saddle_jets_in_disk {a e t:ℝ} (ap:0<a) (ep:0<e) (ea:e≤a^2) (st:|t|≤3*a) :
    ‖(spinSaddlePositiveJet a e t).1‖<7*a ∧ ‖(spinSaddleNegativeJet a e t).1‖<7*a ∧
    (spinSaddlePositiveJet a e t).2≠0 ∧ (spinSaddleNegativeJet a e t).2≠0 := by
  have eq:=spinSaddleGraph_square ap ep t
  have t2:=mul_self_le_mul_self (abs_nonneg t) st
  have e2:=mul_le_of_le_one_right ep.le (spinSaddleBump_bounds a t).2
  have size (z:ℂ) (hz:‖z‖^2=(spinSaddleGraph a e t)^2+t^2):‖z‖<7*a := by
    by_contra! bad
    have b:=mul_self_le_mul_self (show 0≤7*a by positivity) bad
    nlinarith [sq_abs t,sq_pos_of_pos ap]
  refine ⟨size _ ?_,size _ ?_,?_,?_⟩
  · rw [Complex.sq_norm,Complex.normSq_apply];simp [spinSaddlePositiveJet,pow_two]
  · rw [Complex.sq_norm,Complex.normSq_apply];simp [spinSaddleNegativeJet,pow_two,add_comm]
  · intro h
    have eq:=congrArg Complex.im h
    simp [spinSaddlePositiveJet] at eq
  · intro h
    have eq:=congrArg Complex.re h
    simp [spinSaddleNegativeJet] at eq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_saddle_graph_tail_jet
#print axioms TwoAxisHelicoid.Paper.spin_saddle_jets_in_disk
