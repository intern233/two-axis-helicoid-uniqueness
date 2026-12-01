import TwoAxisHelicoid.PaperGeometricIntegerDifferential
import TwoAxisHelicoid.PaperPuncturedSpinorRegularity

/-! Proposition 8.5(3) on the SAME geometric parametrization and arbitrary
integer branch: the actual differential has a lift in S_m, and every ordinary
spin line with that lift is isomorphic to S_m preserving its cotangent square.
No assumption m=1 is used. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold ComplexConjugate
set_option maxHeartbeats 2200000
theorem paper_geometric_integer_spin_exists {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (normal : ContinuousOn N M) (unit : ∀ x∈M,‖N x‖=1)
    {t a c : ℝ} (ht : 0<t) (ha : a∈Ioo (0:ℝ) 1) (hc : c≠0) (m : ℤ) :
    letI:=S
    ∀ X : PuncturedPeriodTorus (rhombicPeriodPair t ht) ≃ₜ M,
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω X → ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω X.symm →
    ∀ Xg : ℂ → Fin 3 → ℝ,
    (∀ z,∀ hz : z∉(rhombicPeriodPair t ht).lattice,
      WithLp.ofLp (X ⟨periodTorusProjection (rhombicPeriodPair t ht) z,
        fun h => hz ((periodTorusProjection_eq_zero _ z).mp h)⟩:E3)=Xg z) →
    (∀ z∉(rhombicPeriodPair t ht).lattice,Xg (-z)=![-Xg z 0,Xg z 1,-Xg z 2]) →
    (∀ z∉(rhombicPeriodPair t ht).lattice,Xg (conj z)=![Xg z 0,-Xg z 1,-Xg z 2]) →
    (∀ z∉(rhombicPeriodPair t ht).lattice,∀ v : ℂ,
      paperHeightDifferentialAmbient (N (coordinateToEuclidean (Xg z)))
        (fderiv ℝ (coordinateToEuclidean ∘ Xg) z v)=
        I*(c:ℂ)*((rhombicPeriodPair t ht).weierstrassP z-
          (((Real.pi/t:ℝ):ℂ)-thetaZeta t 1))*v) →
    (rhombicPeriodPair t ht).weierstrassP (a:ℂ)=(((Real.pi/t:ℝ):ℂ)-thetaZeta t 1) →
    (∀ z∉gaussLogPoleSet (rhombicPeriodPair t ht) a,
      stereoGauss (N (coordinateToEuclidean (Xg z)))=thetaGauss t a m z) →
    ∃ C : ℂ, C≠0 ∧
      (∀ i : Fin 2,ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
        (fun q => (⟨q,paperPuncturedSpinorPair ht a m C i q⟩ :
          Bundle.TotalSpace ℂ (PuncturedMultiplierFiber (rhombicPeriodPair t ht)
            (latticeSpinParity (rhombicPeriodPair t ht) m))))) ∧
      ∀ z (hz : z∉(rhombicPeriodPair t ht).lattice) (v : ℂ) (j : Fin 3),
        puncturedCotangentPairForm (rhombicPeriodPair t ht)
          (PuncturedMultiplierFiber (rhombicPeriodPair t ht) (latticeSpinParity (rhombicPeriodPair t ht) m))
          (puncturedMultiplierCotangentMap (rhombicPeriodPair t ht) (latticeSpinParity (rhombicPeriodPair t ht) m))
          ⟨periodTorusProjection (rhombicPeriodPair t ht) z,
            fun h => hz ((periodTorusProjection_eq_zero _ _).mp h)⟩
          (fun i => paperPuncturedSpinorPair ht a m C i _) j
          (mfderiv 𝓘(ℂ) 𝓘(ℂ) (periodTorusProjection (rhombicPeriodPair t ht)) z v)=
            paperPartialX Xg z v j := by
  let _:=S
  let _:=hS.1
  intro X hX hi Xg cover neg conjugation height root gauss
  obtain ⟨imm,hh,hg⟩ := paper_geometric_integer_differential_data hM hS normal unit ht ha hc m
    X hX hi Xg cover neg conjugation height root gauss
  obtain ⟨C,hC,_,lift⟩ := harmonic_integer_immersion_actual_spin_lift ht ha hc m imm hh hg
  refine ⟨C,hC,paperPuncturedSpinorPair_analytic ht a m C,?_⟩
  intro z hz v j
  rw [punctured_model_pair_form]
  exact (lift z hz v j).symm

theorem paper_geometric_integer_spin_unique {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (normal : ContinuousOn N M) (unit : ∀ x∈M,‖N x‖=1)
    {t a c : ℝ} (ht : 0<t) (ha : a∈Ioo (0:ℝ) 1) (hc : c≠0) (m : ℤ) :
    letI:=S
    ∀ X : PuncturedPeriodTorus (rhombicPeriodPair t ht) ≃ₜ M,
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω X → ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω X.symm →
    ∀ Xg : ℂ → Fin 3 → ℝ,
    (∀ z,∀ hz : z∉(rhombicPeriodPair t ht).lattice,
      WithLp.ofLp (X ⟨periodTorusProjection (rhombicPeriodPair t ht) z,
        fun h => hz ((periodTorusProjection_eq_zero _ z).mp h)⟩:E3)=Xg z) →
    (∀ z∉(rhombicPeriodPair t ht).lattice,Xg (-z)=![-Xg z 0,Xg z 1,-Xg z 2]) →
    (∀ z∉(rhombicPeriodPair t ht).lattice,Xg (conj z)=![Xg z 0,-Xg z 1,-Xg z 2]) →
    (∀ z∉(rhombicPeriodPair t ht).lattice,∀ v : ℂ,
      paperHeightDifferentialAmbient (N (coordinateToEuclidean (Xg z)))
        (fderiv ℝ (coordinateToEuclidean ∘ Xg) z v)=
        I*(c:ℂ)*((rhombicPeriodPair t ht).weierstrassP z-
          (((Real.pi/t:ℝ):ℂ)-thetaZeta t 1))*v) →
    (rhombicPeriodPair t ht).weierstrassP (a:ℂ)=(((Real.pi/t:ℝ):ℂ)-thetaZeta t 1) →
    (∀ z∉gaussLogPoleSet (rhombicPeriodPair t ht) a,
      stereoGauss (N (coordinateToEuclidean (Xg z)))=thetaGauss t a m z) →
    ∀ (E : PuncturedPeriodTorus (rhombicPeriodPair t ht) → Type*)
      [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
      [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
      (μ : Bundle.TotalSpace ℂ E → PuncturedTorusCotangentTotal (rhombicPeriodPair t ht)),
      (∀ v : Bundle.TotalSpace ℂ E,(μ v).1.1=v.1.1) →
      (∀ (b : PuncturedPeriodTorus (rhombicPeriodPair t ht)) (α : ℂ) (v : E b),
        (show ℂ →L[ℂ] ℂ from (μ ⟨b,α • v⟩).1.2)=
          α^2 • (show ℂ →L[ℂ] ℂ from (μ ⟨b,v⟩).1.2)) →
      HasContinuousCotangentSpinLift (rhombicPeriodPair t ht) Xg E μ →
      HasPuncturedSpinModel (rhombicPeriodPair t ht) E μ
        (latticeSpinParity (rhombicPeriodPair t ht) m) := by
  let _:=S
  let _:=hS.1
  intro X hX hi Xg cover neg conjugation height root gauss
  obtain ⟨imm,hh,hg⟩ := paper_geometric_integer_differential_data hM hS normal unit ht ha hc m
    X hX hi Xg cover neg conjugation height root gauss
  intro E _ _ _ _ _ _ μ hbase hhom lift
  exact integer_immersion_spin_lift_has_model ht ha hc m imm hh hg E μ hbase hhom lift

theorem paper_geometric_integer_spin_smooth_unique {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (normal : ContinuousOn N M) (unit : ∀ x∈M,‖N x‖=1)
    {t a c : ℝ} (ht : 0<t) (ha : a∈Ioo (0:ℝ) 1) (hc : c≠0) (m : ℤ) :
    letI:=S
    ∀ X : PuncturedPeriodTorus (rhombicPeriodPair t ht) ≃ₜ M,
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω X → ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω X.symm →
    ∀ Xg : ℂ → Fin 3 → ℝ,
    (∀ z,∀ hz : z∉(rhombicPeriodPair t ht).lattice,
      WithLp.ofLp (X ⟨periodTorusProjection (rhombicPeriodPair t ht) z,
        fun h => hz ((periodTorusProjection_eq_zero _ z).mp h)⟩:E3)=Xg z) →
    (∀ z∉(rhombicPeriodPair t ht).lattice,Xg (-z)=![-Xg z 0,Xg z 1,-Xg z 2]) →
    (∀ z∉(rhombicPeriodPair t ht).lattice,Xg (conj z)=![Xg z 0,-Xg z 1,-Xg z 2]) →
    (∀ z∉(rhombicPeriodPair t ht).lattice,∀ v : ℂ,
      paperHeightDifferentialAmbient (N (coordinateToEuclidean (Xg z)))
        (fderiv ℝ (coordinateToEuclidean ∘ Xg) z v)=
        I*(c:ℂ)*((rhombicPeriodPair t ht).weierstrassP z-
          (((Real.pi/t:ℝ):ℂ)-thetaZeta t 1))*v) →
    (rhombicPeriodPair t ht).weierstrassP (a:ℂ)=(((Real.pi/t:ℝ):ℂ)-thetaZeta t 1) →
    (∀ z∉gaussLogPoleSet (rhombicPeriodPair t ht) a,
      stereoGauss (N (coordinateToEuclidean (Xg z)))=thetaGauss t a m z) →
    ∀ (E : PuncturedPeriodTorus (rhombicPeriodPair t ht) → Type*)
      [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
      [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
      [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
      [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
      (μ : Bundle.TotalSpace ℂ E → PuncturedTorusCotangentTotal (rhombicPeriodPair t ht)),
      (∀ v : Bundle.TotalSpace ℂ E,(μ v).1.1=v.1.1) →
      (∀ (b : PuncturedPeriodTorus (rhombicPeriodPair t ht)) (α : ℂ) (v : E b),
        (show ℂ →L[ℂ] ℂ from (μ ⟨b,α • v⟩).1.2)=
          α^2 • (show ℂ →L[ℂ] ℂ from (μ ⟨b,v⟩).1.2)) →
      ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ))
        (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ →L[ℂ] ℂ)) ∞ (fun v => (μ v).1) →
      Function.Surjective μ →
      HasContinuousCotangentSpinLift (rhombicPeriodPair t ht) Xg E μ →
      HasSmoothPuncturedSpinExtension (rhombicPeriodPair t ht) E μ
        (latticeSpinParity (rhombicPeriodPair t ht) m) := by
  let _:=S
  let _:=hS.1
  intro X hX hi Xg cover neg conjugation height root gauss
  obtain ⟨imm,hh,hg⟩ := paper_geometric_integer_differential_data hM hS normal unit ht ha hc m
    X hX hi Xg cover neg conjugation height root gauss
  intro E _ _ _ _ _ _ _ _ _ _ μ hbase hhom hμ hsurj lift
  exact integer_immersion_spin_lift_smooth_model ht ha hc m imm hh hg E μ hbase hhom hμ hsurj lift

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_geometric_integer_spin_exists
#print axioms TwoAxisHelicoid.Paper.paper_geometric_integer_spin_unique

#print axioms TwoAxisHelicoid.Paper.paper_geometric_integer_spin_smooth_unique
