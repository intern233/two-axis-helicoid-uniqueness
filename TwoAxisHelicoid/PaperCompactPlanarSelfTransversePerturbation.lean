import TwoAxisHelicoid.PaperPlanarRelativeTransversality
import TwoAxisHelicoid.PaperAllGenusRegularRepresentatives

/-! In a chosen chart, every smooth regular curve can be made self-transverse at all
pairs touched by a bump, while the full straight deformation is C¹-small, regular
and remains in the chart along a prescribed compact parameter set. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
open scoped Topology ContDiff
set_option maxHeartbeats 1500000

theorem planeCurveBump_separates_distinct {ρ : ℝ → ℝ} {s t : ℝ} (diff : s≠t) (nz : ρ s≠0 ∨ ρ t≠0) :
    planeCurveBump ρ s≠planeCurveBump ρ t := by
  intro eq
  have re := congrArg Complex.re eq
  have im := congrArg Complex.im eq
  simp [planeCurveBump,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im] at re im
  have non : ρ t≠0 := by rcases nz with h|h;exact re ▸ h;exact h
  rw [re] at im
  exact diff (mul_left_cancel₀ non im)

theorem planeCurve_compact_regular_homotopy_self_transverse
    (f : ℝ → ℂ) (ρ : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hρ : ContDiff ℝ ∞ ρ)
    {K : Set ℝ} (k : IsCompact K) (reg : ∀ t∈K,deriv f t≠0) {V : Set ℂ} (op : IsOpen V) (fv : ∀ t∈K,f t∈V)
    (ε : ℝ) (ep : 0<ε) :
    ∃ z : ℂ,‖z‖<ε ∧
      let G := fun (r t : ℝ)=>f t+planeCurveBump ρ t*(r • z)
      (∀ r,ContDiff ℝ ∞ (G r)) ∧
      (∀ r t,ρ t=0 → G r t=f t) ∧
      (∀ r∈Icc (0:ℝ) 1,∀ t∈K,G r t∈V ∧ deriv (G r) t≠0 ∧ ‖G r t-f t‖+‖deriv (G r) t-deriv f t‖<ε) ∧
      ∀ s t,s≠t → ρ s≠0 ∨ ρ t≠0 → G 1 s=G 1 t → crossingDeterminant (deriv (G 1) s) (deriv (G 1) t)≠0 := by
  let ψ := planeCurveBump ρ
  have hψ : ContDiff ℝ ∞ ψ := planeCurveBump_smooth ρ hρ
  let F := fun (v : ℂ) (t : ℝ)=>f t+ψ t*v
  have dg (v : ℂ) (t : ℝ) : deriv (F v) t=deriv f t+deriv ψ t*v :=
    (((hf.differentiable (by simp) t).hasDerivAt).add (((hψ.differentiable (by simp) t).hasDerivAt).mul_const v)).deriv
  have cd (g : ℝ → ℂ) (sg : ContDiff ℝ ∞ g) : Continuous (deriv g) := (contDiff_infty_iff_deriv.mp sg).2.continuous
  have c₁ : Continuous (fun x : ℂ×ℝ=>f x.2+ψ x.2*x.1) :=
    (hf.continuous.comp continuous_snd).add ((hψ.continuous.comp continuous_snd).mul continuous_fst)
  have c₂ : Continuous (fun x : ℂ×ℝ=>deriv f x.2+deriv ψ x.2*x.1) :=
    ((cd f hf).comp continuous_snd).add (((cd ψ hψ).comp continuous_snd).mul continuous_fst)
  have c₃ : Continuous (fun x : ℂ×ℝ=>‖ψ x.2*x.1‖+‖deriv ψ x.2*x.1‖) :=
    ((hψ.continuous.comp continuous_snd).mul continuous_fst).norm.add (((cd ψ hψ).comp continuous_snd).mul continuous_fst).norm
  have stay : ∀ᶠ z : ℂ in 𝓝 0,∀ t∈K,f t+ψ t*z∈V ∧ deriv f t+deriv ψ t*z≠0 ∧ ‖ψ t*z‖+‖deriv ψ t*z‖<ε := by
    apply k.eventually_forall_of_forall_eventually
    intro t ht
    exact (c₁.continuousAt.eventually (op.mem_nhds (by simpa using fv t ht))).and
      ((c₂.continuousAt.eventually_ne (by simpa using reg t ht)).and (c₃.continuousAt.eventually_lt continuousAt_const (by simpa using ep)))
  obtain ⟨η,hη,keep⟩ := Metric.mem_nhds_iff.mp stay
  obtain ⟨z,nz,tr⟩ := plane_curves_generic_perturbation_transverse f f ψ ψ univ univ
    (fun t _=>hf.differentiable (by simp) t) (fun t _=>hf.differentiable (by simp) t)
    (fun t _=>hψ.differentiable (by simp) t) (fun t _=>hψ.differentiable (by simp) t) (min ε η) (lt_min ep hη)
  refine ⟨z,nz.trans_le (min_le_left _ _),fun r=>hf.add (hψ.mul contDiff_const),?_,?_,?_⟩
  · intro r t zero
    simp [planeCurveBump,zero]
  · intro r hr t ht
    have nr : ‖r • z‖≤‖z‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hr.2
    have m : r • z∈ball (0:ℂ) η := by rw [mem_ball,dist_zero_right];exact nr.trans_lt (nz.trans_le (min_le_right _ _))
    obtain ⟨inV,non,near⟩ := keep m t ht
    change F (r • z) t∈V ∧ deriv (F (r • z)) t≠0 ∧ ‖F (r • z) t-f t‖+‖deriv (F (r • z)) t-deriv f t‖<ε
    rw [dg]
    exact ⟨inV,non,by simpa only [F,add_sub_cancel_left] using near⟩
  · intro s t st non eq
    simpa only [one_smul] using tr s (mem_univ _) t (mem_univ _) (planeCurveBump_separates_distinct st non) (by simpa only [one_smul] using eq)

end TwoAxisHelicoid.Paper
