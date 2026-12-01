import TwoAxisHelicoid.PaperImmersionSpinorPair

/-! The actual immersion differential lifts, in the literal sense of
Definition 8.1(6), to the multiplier spin line S_m. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold TensorProduct
set_option maxHeartbeats 2400000

theorem harmonic_integer_immersion_actual_spin_lift
    {t a c : ℝ} (ht : 0<t) (ha : a∈Ioo (0:ℝ) 1) (hc : c≠0) (m : ℤ)
    {X : ℂ → Fin 3 → ℝ}
    (hX : TwoAxisHarmonicConformalImmersion (rhombicPeriodPair t ht) X)
    (hh : ∀ z∉(rhombicPeriodPair t ht).lattice,
      puncturedImmersionCoefficient (rhombicPeriodPair t ht) X z 2=
        I*c*((rhombicPeriodPair t ht).weierstrassP z-(rhombicPeriodPair t ht).weierstrassP a))
    (hg : ∀ z∉gaussLogPoleSet (rhombicPeriodPair t ht) a,
      nullGauss (puncturedImmersionCoefficient (rhombicPeriodPair t ht) X z)=thetaGauss t a m z) :
    ∃ C : ℂ,C≠0 ∧
      (∀ q : PeriodTorus (rhombicPeriodPair t ht),q≠0 →
        ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
          (multiplierBundleSectionMap _ _ (paperSpinorOneSection ht a m C)) q ∧
        ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
          (multiplierBundleSectionMap _ _ (paperSpinorTwoSection ht a m C)) q) ∧
      ∀ z∉(rhombicPeriodPair t ht).lattice,∀ v : ℂ,∀ j : Fin 3,
        paperPartialX X z v j=
          spinPairCotangentForm (rhombicPeriodPair t ht)
            (latticeSpinParity (rhombicPeriodPair t ht) m)
            (paperSpinorOneSection ht a m C) (paperSpinorTwoSection ht a m C)
            (periodTorusProjection (rhombicPeriodPair t ht) z) j
            (mfderiv 𝓘(ℂ) 𝓘(ℂ) (periodTorusProjection (rhombicPeriodPair t ht)) z v) := by
  have haL := real_not_mem_rhombic_lattice_of_pos ht ha.1 (by linarith [ha.2])
  obtain ⟨C,hC,hC2⟩ := exists_spinor_normalizing_constant ht haL hc
  refine ⟨C,hC,paperSpinorSections_analytic ht a m C,?_⟩
  intro z hz v j
  have hd := harmonic_integer_data_has_spinor_differential ht ha hc m hC2 hX hh hg z hz
  rw [paperPartialX_of_nullDerivative hd]
  exact (congrFun (paperSpinorSections_form_pullback ht a m C z v) j).symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.harmonic_integer_immersion_actual_spin_lift
