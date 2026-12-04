import TwoAxisHelicoid.PaperParabolicProjectedInverseJets
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped ContDiff

theorem parabolic_uniform_exp_times_centers {ι:Type*} (p:ι→ℂ)
    (bounded:∀i,‖p i‖≤1):UniformSmoothJetsAt (fun i (t:ℂ)=>Complex.exp t*p i) (fun _=>0):=by
  have JI:UniformSmoothJetsAt (fun _:ι=>id (α:=ℂ)) (fun _=>0):=
    UniformSmoothJetsAt.fixed _ contDiff_id (A:=0) (fun _=>by simp)
  have JC:UniformSmoothJetsAt (fun i (_:ℂ)=>p i) (fun _=>0):=by
    refine ⟨fun _=>contDiffAt_const,?_⟩
    intro n;cases n with
    | zero=>exact ⟨1,fun i=>by simpa only [norm_iteratedFDeriv_zero] using bounded i⟩
    | succ n=>exact ⟨0,fun i=>by rw [iteratedFDeriv_succ_const];simp⟩
  let A(p:ℂ × ℂ):ℂ:=Complex.exp p.1*p.2
  have sa:ContDiff ℝ ∞ A:=by dsimp [A];fun_prop
  have ja:=UniformSmoothJetsAt.fixed A sa (x:=fun i:ι=>((0:ℂ),p i)) (A:=1)
    (fun i=>by simpa [Prod.norm_def] using bounded i)
  exact UniformSmoothJetsAt.comp (f:=fun i (t:ℂ)=>(t,p i)) (x:=fun _=>0) ja (JI.prodMk JC)

theorem parabolic_uniform_log_inverse_jets {ι:Type*} (W:ι→ℂ→E3) (JW:UniformSmoothJetsAt W (fun _=>0))
    (P:E3→L[ℝ]ℂ) (bound:∀i,‖P (W i 0)‖≤1) (m:E3) {c:ℝ} (cp:0<c)
    (lower:∀i v,c*‖v‖≤‖P (fderiv ℝ (W i) 0 v)‖):
    ∃G:ι→ℂ→ℂ, (∀i,G i 0=0 ∧ ContinuousAt (G i) 0 ∧
      (fun t=>P (W i (G i t)))=ᶠ[𝓝 0] (fun t=>Complex.exp t*P (W i 0))) ∧
      UniformSmoothJetsAt (fun i t=>inner ℝ (W i (G i t)) m) (fun _=>0):=by
  let p i:=P (W i 0)
  let a(i:ι)(t:ℂ):ℂ:=Complex.exp t*p i
  have ac(i:ι):a i 0=p i:=by simp [a]
  have JA:UniformSmoothJetsAt a (fun _=>0):=parabolic_uniform_exp_times_centers p bound
  obtain ⟨g,Jg,d⟩:=parabolic_projected_inverse_jets W JW P cp lower
  let G(i:ι):ℂ→ℂ:=g i ∘ a i
  have Jg':UniformSmoothJetsAt g (fun i=>a i 0):=by simpa only [ac,p] using Jg
  have JG:UniformSmoothJetsAt G (fun _=>0):=Jg'.comp JA
  have gc(i:ι):G i 0=0:=by change g i (a i 0)=0;rw [ac];exact (d i).1
  refine ⟨G,fun i=>⟨gc i,(JG.smooth i).continuousAt,?_⟩,?_⟩
  · have t:Tendsto (a i) (𝓝 0) (𝓝 (p i)):=ac i ▸ (JA.smooth i).continuousAt.tendsto
    exact t ((d i).2)
  · have jw':UniformSmoothJetsAt W (fun i=>G i 0):=by simpa only [gc] using JW
    have jw:=jw'.comp JG
    let T:=innerSL ℝ m
    have act(v:E3):T v=inner ℝ v m:=by change inner ℝ m v=inner ℝ v m;exact real_inner_comm _ _
    obtain ⟨M,bd⟩:=jw.bounded_values
    have jt:=UniformSmoothJetsAt.fixed T T.contDiff bd
    simpa only [comp_def,act] using jt.comp jw
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.parabolic_uniform_log_inverse_jets
