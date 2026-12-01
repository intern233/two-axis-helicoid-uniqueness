import TwoAxisHelicoid.TorusBetweenAffine
import TwoAxisHelicoid.RhombicMarkedLatticeRigidity

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology ContDiff Manifold ComplexConjugate
set_option maxHeartbeats 1700000

theorem linear_torus_lift_commuting_conjugation_real {L M : PeriodPair}
    (hL : ConjugationInvariantLattice L) (hM : ConjugationInvariantLattice M)
    {f : PeriodTorus L → PeriodTorus M} {c : ℂ}
    (lift : ∀ z,periodTorusProjection M (c*z)=f (periodTorusProjection L z))
    (commutes : ∀ q,f (periodTorusConjugation L hL q)=periodTorusConjugation M hM (f q)) :
    c.im=0 := by
  have mem (z : ℂ) : c*conj z-conj (c*z)∈M.lattice := by
    apply (periodTorusProjection_eq_iff M (conj (c*z)) (c*conj z)).mp
    rw [← periodTorusConjugation_projection M hM (c*z),lift z,← commutes,
      periodTorusConjugation_projection L hL z,lift (conj z)]
  have h:=continuous_lattice_valued_constant M
    (show Continuous (fun z : ℂ => c*conj z-conj (c*z)) by fun_prop) mem 1 0
  have e : c=conj c := by simpa using sub_eq_zero.mp (by simpa using h)
  have im:=congrArg Complex.im e
  simp only [conj_im] at im
  linarith

theorem rhombic_marked_homeomorph_rigidity {t s : ℝ} (ht : 0<t) (hs : 0<s)
    (f : PeriodTorus (rhombicPeriodPair t ht) ≃ₜ PeriodTorus (rhombicPeriodPair s hs))
    (hol : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f) (zero : f 0=0)
    (commutes : ∀ q,f (periodTorusConjugation _ (fun _ hz => rhombic_conj_mem ht hz) q)=
      periodTorusConjugation _ (fun _ hz => rhombic_conj_mem hs hz) (f q)) :
    s=t ∧ ((∀ z,f (periodTorusProjection (rhombicPeriodPair t ht) z)=
        periodTorusProjection (rhombicPeriodPair s hs) z) ∨
      (∀ z,f (periodTorusProjection (rhombicPeriodPair t ht) z)=
        periodTorusProjection (rhombicPeriodPair s hs) (-z))) := by
  obtain ⟨c,hc,lift,period⟩ := torus_holomorphic_homeomorph_zero_linear f
    (torusHolomorphic_of_contMDiff hol) zero
  have im:=linear_torus_lift_commuting_conjugation_real
    (fun _ hz => rhombic_conj_mem ht hz) (fun _ hz => rhombic_conj_mem hs hz) lift commutes
  have cr : c=(c.re:ℂ) := Complex.ext rfl (by simpa using im)
  have nr : c.re≠0 := fun h => hc (by rw [cr,h,ofReal_zero])
  have pp (z : ℂ) : z∈(rhombicPeriodPair t ht).lattice ↔
      (c.re:ℂ)*z∈(rhombicPeriodPair s hs).lattice := by rw [← cr];exact period z
  obtain ⟨signs,height⟩ := rhombic_real_multiplier_rigidity ht hs nr pp
  refine ⟨height.symm,?_⟩
  rcases signs with h | h
  · left
    intro z
    have ce : c=1 := cr.trans (by rw [h,ofReal_one])
    simpa only [ce,one_mul] using (lift z).symm
  · right
    intro z
    have ce : c= -1 := cr.trans (by rw [h,ofReal_neg,ofReal_one])
    simpa only [ce,neg_one_mul] using (lift z).symm

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.linear_torus_lift_commuting_conjugation_real
#print axioms TwoAxisHelicoid.rhombic_marked_homeomorph_rigidity
