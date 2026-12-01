import TwoAxisHelicoid.PaperIntegerSpinLiftPredicate
import TwoAxisHelicoid.PaperPuncturedMultiplierHolomorphic
import TwoAxisHelicoid.PaperCotangentSpinLiftUniqueness

/-! The literal restriction μ_m on the actual pullback bundle, and
existence of a spin lift of the actual integer-branch immersion. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2400000
variable (L : PeriodPair) (χ : L.lattice →+ ZMod 2)

def puncturedMultiplierCotangentMap (v : Bundle.TotalSpace ℂ (PuncturedMultiplierFiber L χ)) :
    PuncturedTorusCotangentTotal L :=
  ⟨multiplierSpinCotangentMap L χ (puncturedMultiplierTotalHomeomorph L χ v).1,v.1.2⟩

theorem puncturedMultiplierCotangentMap_analytic :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω
      (fun v => (puncturedMultiplierCotangentMap L χ v).1) := by
  have base := (puncturedTorusHolomorphicInclusion L).contMDiff.comp
    (Bundle.contMDiff_proj (IB:=𝓘(ℂ)) (𝕜:=ℂ) (n:=ω) (F:=ℂ) (PuncturedMultiplierFiber L χ))
  have hc : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ,ℂ →L[ℂ] ℂ) ω
      (fun _ : Bundle.TotalSpace ℂ (PuncturedMultiplierFiber L χ) => ContinuousLinearMap.id ℂ ℂ) := contMDiff_const
  exact (torusCotangentFromProduct_analytic L).comp
    (base.prodMk ((puncturedMultiplierCoefficient_holomorphic L χ).smul hc))

theorem puncturedMultiplierCotangentMap_homogeneous (q : PuncturedPeriodTorus L) (a : ℂ)
    (v : PuncturedMultiplierFiber L χ q) :
    (show ℂ →L[ℂ] ℂ from (puncturedMultiplierCotangentMap L χ ⟨q,a • v⟩).1.2)=
      a^2 • (show ℂ →L[ℂ] ℂ from (puncturedMultiplierCotangentMap L χ ⟨q,v⟩).1.2) :=
  multiplierSpinCotangentMap_homogeneous L χ q.1 v a

theorem puncturedMultiplierCotangentMap_surjective : Function.Surjective (puncturedMultiplierCotangentMap L χ) := by
  rintro ⟨⟨q,f⟩,hq⟩
  obtain ⟨v,hv⟩ := multiplierSpinSquare_fiber_surjective L χ q f
  refine ⟨⟨⟨q,hq⟩,v⟩,Subtype.ext ?_⟩
  change (⟨q,multiplierSpinSquareFiber L χ q v⟩ : TorusCotangentTotal L)=⟨q,f⟩
  rw [hv]

theorem puncturedMultiplierCotangentMap_coefficient :
    puncturedSpinCoefficient L (PuncturedMultiplierFiber L χ) (puncturedMultiplierCotangentMap L χ)=
      puncturedMultiplierCoefficient L χ := by
  funext v
  change (show ℂ from v.2)^2*1=(show ℂ from v.2)^2
  rw [mul_one]

theorem punctured_model_pair_form {t : ℝ} (ht : 0<t) (a : ℝ) (m : ℤ) (C : ℂ)
    (q : PuncturedPeriodTorus (rhombicPeriodPair t ht)) :
    puncturedCotangentPairForm (rhombicPeriodPair t ht)
      (PuncturedMultiplierFiber (rhombicPeriodPair t ht) (latticeSpinParity (rhombicPeriodPair t ht) m))
      (puncturedMultiplierCotangentMap (rhombicPeriodPair t ht) (latticeSpinParity (rhombicPeriodPair t ht) m))
      q (fun i => paperPuncturedSpinorPair ht a m C i q)=
    spinPairCotangentForm (rhombicPeriodPair t ht) (latticeSpinParity (rhombicPeriodPair t ht) m)
      (paperSpinorOneSection ht a m C) (paperSpinorTwoSection ht a m C) q.1 := by
  have hf := puncturedCotangentPairForm_coefficient (rhombicPeriodPair t ht)
    (PuncturedMultiplierFiber (rhombicPeriodPair t ht) (latticeSpinParity (rhombicPeriodPair t ht) m))
    (puncturedMultiplierCotangentMap (rhombicPeriodPair t ht) (latticeSpinParity (rhombicPeriodPair t ht) m)) q
    (fun i => paperPuncturedSpinorPair ht a m C i q)
  rw [puncturedMultiplierCotangentMap_coefficient,paperPuncturedSpinorPair_form_eq] at hf
  funext j
  apply complex_covector_eq_of_unit
  exact congrFun hf j

theorem integer_immersion_model_actual_spin_lift
    {t a c : ℝ} (ht : 0<t) (ha : a∈Ioo (0:ℝ) 1) (hc : c≠0) (m : ℤ)
    {X : ℂ → Fin 3 → ℝ}
    (hX : TwoAxisHarmonicConformalImmersion (rhombicPeriodPair t ht) X)
    (hh : ∀ z∉(rhombicPeriodPair t ht).lattice,
      puncturedImmersionCoefficient (rhombicPeriodPair t ht) X z 2=
        I*c*((rhombicPeriodPair t ht).weierstrassP z-(rhombicPeriodPair t ht).weierstrassP a))
    (hg : ∀ z∉gaussLogPoleSet (rhombicPeriodPair t ht) a,
      nullGauss (puncturedImmersionCoefficient (rhombicPeriodPair t ht) X z)=thetaGauss t a m z) :
    HasContinuousCotangentSpinLift (rhombicPeriodPair t ht) X
      (PuncturedMultiplierFiber (rhombicPeriodPair t ht) (latticeSpinParity (rhombicPeriodPair t ht) m))
      (puncturedMultiplierCotangentMap (rhombicPeriodPair t ht) (latticeSpinParity (rhombicPeriodPair t ht) m)) := by
  obtain ⟨C,_,_,lift⟩ := harmonic_integer_immersion_actual_spin_lift ht ha hc m hX hh hg
  refine ⟨paperPuncturedSpinorPair ht a m C,paperPuncturedSpinorPair_continuous ht a m C,?_⟩
  intro z hz v j
  dsimp only
  rw [punctured_model_pair_form]
  exact (lift z hz v j).symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.puncturedMultiplierCotangentMap_analytic
#print axioms TwoAxisHelicoid.Paper.integer_immersion_model_actual_spin_lift
