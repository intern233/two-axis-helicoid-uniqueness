import TwoAxisHelicoid.PaperFilledLogCoverStability

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Real Filter Topology MeasureTheory
open scoped Topology ContDiff

/-- Any negative test on a filled parameter surface with a locally finite
removed set gives an actual negative compact logarithmic-cover test over a
relatively compact coordinate domain, avoiding every removed point there. -/
theorem negative_filled_test_produces_compact_negative_log_test {U S:Set ℂ}
    (op:IsOpen U) (discrete:∀ K:Set ℂ,IsCompact K → K⊆U → (K∩S).Finite)
    (P:ℂ→ℝ) (cP:ContinuousOn P U) {φ:ℂ→ℝ} (sf:ContDiff ℝ ∞ φ) (cf:HasCompactSupport φ)
    (sub:tsupport φ⊆U) (neg:(∫ z,planeGradientSq φ z-P z*φ z^2)<0) :
    ∃ O:Set ℂ,IsOpen O ∧ tsupport φ⊆O ∧ IsCompact (closure O) ∧ closure O⊆U ∧
      ∃ F:Finset ℂ,(↑F:Set ℂ)=closure O∩S ∧ ∃ψ:ℂ→ℝ,ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
        tsupport ψ⊆O \ S ∧ ∃ n:ℕ,0<n ∧ HasCompactSupport (totalLogCoverTest (fun i:F=>i.1) n ψ) ∧
          Integrable (logCoverJacobiTrace (fun i:F=>i.1) n P ψ) ∧
          (∫ z,logCoverJacobiTrace (fun i:F=>i.1) n P ψ z)<0 := by
  classical
  obtain ⟨V,ov,inside,cv⟩:=exists_isOpen_superset_and_isCompact_closure cf
  obtain ⟨O,oo,sO,cl⟩:=cf.exists_isOpen_closure_subset ((op.inter ov).mem_nhdsSet.mpr (subset_inter sub inside))
  have compact:IsCompact (closure O):=cv.of_isClosed_subset isClosed_closure (cl.trans (inter_subset_right.trans subset_closure))
  have cU:closure O⊆U:=cl.trans inter_subset_left
  let F:Finset ℂ:=(discrete (closure O) compact cU).toFinset
  have eF:(↑F:Set ℂ)=closure O∩S:=by simp [F]
  refine ⟨O,oo,sO,compact,cU,F,eF,?_⟩
  by_contra absent
  have cO:ContinuousOn P O:=cP.mono (subset_closure.trans cU)
  have stable:∀ ψ:ℂ→ℝ,ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ⊆O \ (↑F:Set ℂ) →
      ∀ (n:ℕ) [NeZero n],0≤∫ z,logCoverJacobiTrace (fun i:F=>i.1) n P ψ z:=by
    intro ψ smooth supp base n nn
    apply le_of_not_gt
    intro bad
    have avoids:tsupport ψ⊆O \ S:=by
      intro z hz
      obtain ⟨zo,off⟩:=base hz
      refine ⟨zo,fun zs=>off ?_⟩
      rw [eF]
      exact ⟨subset_closure zo,zs⟩
    have phys:=finite_puncture_log_cover_energy_approximation (fun i:F=>i.1) oo P ψ cO smooth supp
      (fun _ hz=>(base hz).1) (fun z hz i eq=>(base hz).2 (eq ▸ i.2))
    obtain ⟨_,_,est⟩:=phys
    exact absent ⟨ψ,smooth,supp,avoids,n,Nat.pos_of_ne_zero (NeZero.ne n),(est n).1,(est n).2.1,bad⟩
  exact neg.not_ge (filled_stability_of_finite_log_tests F oo P cO stable φ sf cf sO)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.negative_filled_test_produces_compact_negative_log_test
