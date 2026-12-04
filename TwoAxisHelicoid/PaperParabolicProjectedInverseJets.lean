import TwoAxisHelicoid.PaperParabolicActualLeafJets
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped ContDiff

theorem parabolic_equiv_of_bounded_below (D:ℂ→L[ℝ]ℂ) {c:ℝ} (cp:0<c)
    (lower:∀v,c*‖v‖≤‖D v‖):∃e:ℂ≃L[ℝ]ℂ,(e:ℂ→L[ℝ]ℂ)=D ∧ ‖(e.symm:ℂ→L[ℝ]ℂ)‖≤c⁻¹:=by
  have inj:Injective D:=by
    intro v w eq
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    have h:=lower (v-w)
    rw [map_sub,eq,sub_self,norm_zero] at h
    by_contra! bad;exact (not_lt_of_ge h) (mul_pos cp bad)
  have sur:Surjective D:=LinearMap.surjective_of_injective (f:=D.toLinearMap) inj
  let e:ℂ≃L[ℝ]ℂ:=(LinearEquiv.ofBijective D.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv
  refine ⟨e,rfl,ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr cp.le) ?_⟩
  intro v
  have h:=lower (e.symm v)
  change c*‖e.symm v‖≤‖e (e.symm v)‖ at h
  rw [e.apply_symm_apply] at h
  change ‖e.symm v‖≤c⁻¹*‖v‖
  exact (le_inv_mul_iff₀ cp).mpr h

theorem parabolic_projected_inverse_jets {ι:Type*} (W:ι→ℂ→E3)
    (JW:UniformSmoothJetsAt W (fun _=>0)) (P:E3→L[ℝ]ℂ) {c:ℝ} (cp:0<c)
    (lower:∀i v,c*‖v‖≤‖P (fderiv ℝ (W i) 0 v)‖):
    ∃G:ι→ℂ→ℂ,UniformSmoothJetsAt G (fun i=>P (W i 0)) ∧
      ∀i,G i (P (W i 0))=0 ∧ ((P ∘ W i) ∘ G i)=ᶠ[𝓝 (P (W i 0))] id:=by
  obtain ⟨K,bound⟩:=JW.bounded_values
  let F (i:ι):ℂ→ℂ:=P ∘ W i
  have JF:UniformSmoothJetsAt F (fun _=>0):=(UniformSmoothJetsAt.fixed P P.contDiff bound).comp JW
  choose e eq inv using fun i=>parabolic_equiv_of_bounded_below
    (P.comp (fderiv ℝ (W i) 0)) cp (lower i)
  have deriv(i:ι):HasFDerivAt (F i) (e i:ℂ→L[ℝ]ℂ) 0:=by
    rw [eq];exact P.hasFDerivAt.comp _ ((JW.smooth i).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨G,JG,hG⟩:=uniform_local_inverse_jets F (fun _=>0) e JF deriv (A:=0) (fun _=>by simp) inv
  exact ⟨G,JG,fun i=>⟨(hG i).1,(hG i).2.2⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.parabolic_projected_inverse_jets
