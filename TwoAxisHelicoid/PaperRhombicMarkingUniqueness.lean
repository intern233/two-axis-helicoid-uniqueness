import TwoAxisHelicoid.RhombicMarkedMapRigidity

/-! Definition-Proposition 6.1(2): uniqueness of ANY two normalized
rhombic markings of the SAME actual complex surface. HEq is used only
because the two target torus types initially depend on t and s; after
the proved equality s=t it is ordinary equality of the marking maps. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology ContDiff Manifold ComplexConjugate
set_option maxHeartbeats 1600000

theorem paper_rhombic_marking_uniqueness {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace ℂ Y] (E : Y) (R : Y → Y)
    {t s : ℝ} (ht : 0<t) (hs : 0<s)
    (J : Y ≃ₜ PeriodTorus (rhombicPeriodPair t ht))
    (J' : Y ≃ₜ PeriodTorus (rhombicPeriodPair s hs))
    (inverseHolomorphic : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J.symm)
    (holomorphic' : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J')
    (zero : J E=0) (zero' : J' E=0)
    (reflection : ∀ x,J (R x)=periodTorusConjugation _ (fun _ hz => rhombic_conj_mem ht hz) (J x))
    (reflection' : ∀ x,J' (R x)=periodTorusConjugation _ (fun _ hz => rhombic_conj_mem hs hz) (J' x)) :
    s=t ∧ (HEq (fun x => J' x) (fun x => J x) ∨ HEq (fun x => J' x) (fun x => -J x)) := by
  let f:=J.symm.trans J'
  have hol : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f := holomorphic'.comp inverseHolomorphic
  have f0 : f 0=0 := by
    change J' (J.symm 0)=0
    rw [← zero,J.symm_apply_apply,zero']
  have commutes (q : PeriodTorus (rhombicPeriodPair t ht)) :
      f (periodTorusConjugation _ (fun _ hz => rhombic_conj_mem ht hz) q)=
        periodTorusConjugation _ (fun _ hz => rhombic_conj_mem hs hz) (f q) := by
    change J' (J.symm (periodTorusConjugation _ _ q))=_
    have eq : J.symm (periodTorusConjugation _ (fun _ hz => rhombic_conj_mem ht hz) q)=R (J.symm q) := by
      apply J.injective
      rw [J.apply_symm_apply,reflection,J.apply_symm_apply]
    rw [eq,reflection']
    rfl
  obtain ⟨height,signs⟩ := rhombic_marked_homeomorph_rigidity ht hs f hol f0 commutes
  refine ⟨height,?_⟩
  subst s
  rcases signs with plus | minus
  · left
    apply heq_of_eq
    funext x
    obtain ⟨z,hz⟩ := Quotient.exists_rep (J x)
    have hp : periodTorusProjection (rhombicPeriodPair t ht) z=J x := hz
    have h:=plus z
    change J' (J.symm (periodTorusProjection (rhombicPeriodPair t ht) z))=
      periodTorusProjection (rhombicPeriodPair t ht) z at h
    rwa [hp,J.symm_apply_apply] at h
  · right
    apply heq_of_eq
    funext x
    obtain ⟨z,hz⟩ := Quotient.exists_rep (J x)
    have hp : periodTorusProjection (rhombicPeriodPair t ht) z=J x := hz
    have h:=minus z
    change J' (J.symm (periodTorusProjection (rhombicPeriodPair t ht) z))=
      -(periodTorusProjection (rhombicPeriodPair t ht) z) at h
    rwa [hp,J.symm_apply_apply] at h

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_rhombic_marking_uniqueness
