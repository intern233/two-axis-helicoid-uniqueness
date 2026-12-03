import TwoAxisHelicoid.GaussLogarithmZeroPeriod
import TwoAxisHelicoid.FourEdgeLogExtension

namespace TwoAxisHelicoid
open Complex Set Metric Topology
open scoped unitInterval Topology

/-- For a holomorphic unit on a punctured disk, one essential boundary
loop detects the whole logarithmic obstruction. A closed continuous log
on that loop gives a single-valued holomorphic log throughout the disk
and vanishing of every logarithmic circle integral. -/
theorem annular_gauss_log_from_essential_loop {g : ℂ → ℂ} {R : ℝ} (positive : 0<R)
    (unit : ∀ z : ℂ, 0<‖z‖ → ‖z‖<R → AnalyticAt ℂ g z ∧ g z≠0)
    (p : C(I,ℂ)) (closed : p 1=p 0) (inside : ∀ s, 0<‖p s‖ ∧ ‖p s‖<R)
    (essential : ¬∃ k : C(I,ℂ), (∀ s, exp (k s)=p s) ∧ k 1=k 0)
    (v : C(I,ℂ)) (along : ∀ s, exp (v s)=g (p s)) (single : v 1=v 0) :
    ∃ H : ℂ → ℂ, (∀ z : ℂ, 0<‖z‖ → ‖z‖<R → AnalyticAt ℂ H z ∧ g z=exp (H z)) ∧
      ∀ r∈Ioo (0:ℝ) R, (∮ z in C(0,r), logDeriv g z)=0 := by
  obtain ⟨n,H,factor,period⟩ := gauss_logarithmic_circle_periods positive unit
  obtain ⟨k,logp⟩ := interval_chord_log p (fun s => norm_pos_iff.mp (inside s).1)
  have different : k 1≠k 0 := fun eq => essential ⟨k,logp,eq⟩
  let D := fun s : I => v s-((n:ℂ)*k s+H (p s))
  have ch : Continuous (fun s => H (p s)) := continuous_iff_continuousAt.mpr fun s =>
    (factor (p s) (inside s).1 (inside s).2).1.continuousAt.comp p.continuous.continuousAt
  have cd : Continuous D := v.continuous.sub ((continuous_const.mul k.continuous).add ch)
  have ex (s : I) : exp (D s)=1 := by
    rw [show D s=v s-((n:ℂ)*k s+H (p s)) from rfl,exp_sub,along,exp_add,exp_int_mul,logp,
      (factor (p s) (inside s).1 (inside s).2).2,div_self]
    exact mul_ne_zero (zpow_ne_zero _ (norm_pos_iff.mp (inside s).1)) (exp_ne_zero _)
  let π := fun w : ℂ => (⟨exp w,exp_ne_zero w⟩:{x : ℂ // x≠0})
  have cov : IsCoveringMap π := Complex.isCoveringMap_exp
  have fixed : D=(fun _ : I => D 0) := cov.eq_of_comp_eq cd continuous_const
    (funext fun s => Subtype.ext ((ex s).trans (ex 0).symm)) 0 rfl
  have same : v 1-((n:ℂ)*k 1+H (p 1))=v 0-((n:ℂ)*k 0+H (p 0)) := congrFun fixed 1
  rw [single,closed] at same
  have times : (n:ℂ)*(k 1-k 0)=0 := by linear_combination -same
  have nc : (n:ℂ)=0 := (mul_eq_zero.mp times).resolve_right (sub_ne_zero.mpr different)
  have nz : n=0 := by exact_mod_cast nc
  subst n
  refine ⟨H,fun z hp hr => ?_,fun r hr => ?_⟩
  · simpa only [zpow_zero,one_mul] using factor z hp hr
  · simpa only [Int.cast_zero,zero_mul] using period r hr

end TwoAxisHelicoid
