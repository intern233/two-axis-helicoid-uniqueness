import TwoAxisHelicoid.PaperInducedIntegerSpinLine
import TwoAxisHelicoid.PaperKnownSpinModelRegularity

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2200000

variable (L : PeriodPair) (X : ℂ → Fin 3 → ℝ)
  (E : PuncturedPeriodTorus L → Type*)
  [∀ b,AddCommGroup (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)]
  (μ : Bundle.TotalSpace ℂ E → PuncturedTorusCotangentTotal L)

/-- The literal paper lift equation for the actual immersion differential;
smooth sections in the manuscript in particular satisfy this continuous
version. No model character is present in the definition. -/
def HasContinuousCotangentSpinLift : Prop :=
  ∃ T : Fin 2 → ∀ q,E q,
    (∀ i,Continuous (fun q => (⟨q,T i q⟩ : Bundle.TotalSpace ℂ E))) ∧
    ∀ z (hz : z∉L.lattice) (v : ℂ) (j : Fin 3),
      let q : PuncturedPeriodTorus L :=
        ⟨periodTorusProjection L z,fun h => hz ((periodTorusProjection_eq_zero L _).mp h)⟩
      puncturedCotangentPairForm L E μ q (fun i => T i q) j
        (mfderiv 𝓘(ℂ) 𝓘(ℂ) (periodTorusProjection L) z v)=paperPartialX X z v j

end TwoAxisHelicoid.Paper
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
variable {t a c : ℝ} (ht : 0<t) (ha : a∈Ioo (0:ℝ) 1) (hc : c≠0) (m : ℤ)
  {X : ℂ → Fin 3 → ℝ}
  (hX : TwoAxisHarmonicConformalImmersion (rhombicPeriodPair t ht) X)
  (hh : ∀ z∉(rhombicPeriodPair t ht).lattice,
    puncturedImmersionCoefficient (rhombicPeriodPair t ht) X z 2=
      I*c*((rhombicPeriodPair t ht).weierstrassP z-(rhombicPeriodPair t ht).weierstrassP a))
  (hg : ∀ z∉gaussLogPoleSet (rhombicPeriodPair t ht) a,
    nullGauss (puncturedImmersionCoefficient (rhombicPeriodPair t ht) X z)=thetaGauss t a m z)
variable (E : PuncturedPeriodTorus (rhombicPeriodPair t ht) → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  (μ : Bundle.TotalSpace ℂ E → PuncturedTorusCotangentTotal (rhombicPeriodPair t ht))
  (hbase : ∀ v : Bundle.TotalSpace ℂ E,(μ v).1.1=v.1.1)
  (hhom : ∀ (b : PuncturedPeriodTorus (rhombicPeriodPair t ht)) (α : ℂ) (v : E b),
    (show ℂ →L[ℂ] ℂ from (μ ⟨b,α • v⟩).1.2)=
      α^2 • (show ℂ →L[ℂ] ℂ from (μ ⟨b,v⟩).1.2))

include ha hc hX hh hg hbase hhom in
theorem integer_immersion_spin_lift_has_model
    (lift : HasContinuousCotangentSpinLift (rhombicPeriodPair t ht) X E μ) :
    HasPuncturedSpinModel (rhombicPeriodPair t ht) E μ (latticeSpinParity (rhombicPeriodPair t ht) m) := by
  obtain ⟨T,hT,hlift⟩ := lift
  exact induced_integer_spin_line_character ht ha hc m hX hh hg E μ hbase hhom T hT hlift

include ha hc hX hh hg hbase hhom in
theorem integer_immersion_spin_lift_smooth_model
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (hμ : ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ))
      (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ →L[ℂ] ℂ)) ∞ (fun v => (μ v).1))
    (hsurj : Function.Surjective μ)
    (lift : HasContinuousCotangentSpinLift (rhombicPeriodPair t ht) X E μ) :
    HasSmoothPuncturedSpinExtension (rhombicPeriodPair t ht) E μ (latticeSpinParity (rhombicPeriodPair t ht) m) :=
  knownPuncturedSpinModel_smooth _ E μ hbase hhom hsurj hμ _
    (integer_immersion_spin_lift_has_model ht ha hc m hX hh hg E μ hbase hhom lift)

include ha hc hX hh hg hbase hhom in
theorem integer_immersion_spin_lift_holomorphic_model
    [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
    (hμ : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ))
      (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω (fun v => (μ v).1))
    (hsurj : Function.Surjective μ)
    (lift : HasContinuousCotangentSpinLift (rhombicPeriodPair t ht) X E μ) :
    HasHolomorphicPuncturedSpinExtension (rhombicPeriodPair t ht) E μ (latticeSpinParity (rhombicPeriodPair t ht) m) :=
  knownPuncturedSpinModel_holomorphic _ E μ hbase hhom hsurj hμ _
    (integer_immersion_spin_lift_has_model ht ha hc m hX hh hg E μ hbase hhom lift)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.integer_immersion_spin_lift_has_model
#print axioms TwoAxisHelicoid.Paper.integer_immersion_spin_lift_smooth_model
#print axioms TwoAxisHelicoid.Paper.integer_immersion_spin_lift_holomorphic_model
