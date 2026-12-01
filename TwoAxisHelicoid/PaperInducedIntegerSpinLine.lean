import TwoAxisHelicoid.PaperPuncturedSpinorSections
import TwoAxisHelicoid.PaperPuncturedSpinLineClassification

/-! Any actual punctured spin line admitting the literal two-section lift
of the integer-branch immersion is S_m. No character or bundle
identification is assumed. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2800000

variable (L : PeriodPair) (E : PuncturedPeriodTorus L → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  (μ : Bundle.TotalSpace ℂ E → PuncturedTorusCotangentTotal L)

/-- The paper's exact cotangent expression, using the actual μ of the
candidate line. Its three components are genuine complex covectors. -/
def puncturedCotangentPairForm (q : PuncturedPeriodTorus L) (T : Fin 2 → E q) :
    Fin 3 → TorusCanonicalFiber L q.1 :=
  let a : ℂ →L[ℂ] ℂ := (μ ⟨q,T 0⟩).1.2
  let b : ℂ →L[ℂ] ℂ := (μ ⟨q,T 1⟩).1.2
  let c : ℂ →L[ℂ] ℂ := (μ ⟨q,T 0+T 1⟩).1.2
  let d : ℂ →L[ℂ] ℂ := (μ ⟨q,T 0-T 1⟩).1.2
  ![a-b,I • (a+b),(1/2:ℂ) • (c-d)]

omit [∀ b,TopologicalSpace (E b)] [∀ b,Module ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
  [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] in
theorem puncturedCotangentPairForm_coefficient (q : PuncturedPeriodTorus L) (T : Fin 2 → E q) :
    (fun j => (show ℂ →L[ℂ] ℂ from puncturedCotangentPairForm L E μ q T j) 1)=
      quadraticPairForm E (puncturedSpinCoefficient L E μ) q T := by
  funext j
  fin_cases j <;> rfl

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
theorem induced_integer_spin_line_character
    (T : Fin 2 → ∀ q,E q)
    (hT : ∀ i,Continuous (fun q => (⟨q,T i q⟩ : Bundle.TotalSpace ℂ E)))
    (lift : ∀ z (hz : z∉(rhombicPeriodPair t ht).lattice) (v : ℂ) (j : Fin 3),
      let q : PuncturedPeriodTorus (rhombicPeriodPair t ht) :=
        ⟨periodTorusProjection (rhombicPeriodPair t ht) z,fun h => hz ((periodTorusProjection_eq_zero _ _).mp h)⟩
      puncturedCotangentPairForm (rhombicPeriodPair t ht) E μ q (fun i => T i q) j
        (mfderiv 𝓘(ℂ) 𝓘(ℂ) (periodTorusProjection (rhombicPeriodPair t ht)) z v)=paperPartialX X z v j) :
    HasPuncturedSpinModel (rhombicPeriodPair t ht) E μ
      (latticeSpinParity (rhombicPeriodPair t ht) m) := by
  let L := rhombicPeriodPair t ht
  let χ := latticeSpinParity L m
  have haL := real_not_mem_rhombic_lattice_of_pos ht ha.1 (by linarith [ha.2])
  obtain ⟨C,hC,hC2⟩ := exists_spinor_normalizing_constant ht haL hc
  let S := paperPuncturedSpinorPair ht a m C
  let Q := puncturedMultiplierCoefficient L χ
  let P := puncturedSpinCoefficient L E μ
  have eq (q : PuncturedPeriodTorus L) :
      quadraticPairForm (PuncturedMultiplierFiber L χ) Q q (fun i => S i q)=
        quadraticPairForm E P q (fun i => T i q) := by
    obtain ⟨z,hz⟩ := Quotient.exists_rep q.1
    change periodTorusProjection L z=q.1 at hz
    have hzL : z∉L.lattice := fun h => q.2 (hz.symm.trans ((periodTorusProjection_eq_zero L _).mpr h))
    have hq : q=(⟨periodTorusProjection L z,fun h => hzL ((periodTorusProjection_eq_zero L _).mp h)⟩ : PuncturedPeriodTorus L) :=
      Subtype.ext hz.symm
    rw [hq]
    change quadraticPairForm (PuncturedMultiplierFiber L χ) Q _ (fun i => paperPuncturedSpinorPair ht a m C i _)=_
    rw [paperPuncturedSpinorPair_form,← puncturedCotangentPairForm_coefficient]
    funext j
    have hl := lift z hzL 1 j
    dsimp only at hl
    rw [(period_torus_projection_has_complex_mfderiv L z).mfderiv] at hl
    have hd := harmonic_integer_data_has_spinor_differential ht ha hc m hC2 hX hh hg z hzL
    rw [paperPartialX_of_nullDerivative hd,mul_one] at hl
    exact hl.symm
  obtain ⟨K,hK,hKP⟩ := spin_lift_line_isomorphism (PuncturedMultiplierFiber L χ) E Q
    (puncturedMultiplierCoefficient_homogeneous L χ) (puncturedMultiplierCoefficient_surjective L χ)
    P (puncturedSpinCoefficient_homogeneous L E μ hhom) S T
    (paperPuncturedSpinorPair_continuous ht a m C) hT
    (paperPuncturedSpinorPair_form_nonzero ht a m C ha hC) eq
  let G := (puncturedMultiplierTotalHomeomorph L χ).symm.trans K
  refine ⟨G,?_,?_⟩
  · intro b
    obtain ⟨k,hk,_⟩ := hK b
    exact ⟨k,hk⟩
  · intro v
    apply torusCotangentTotal_ext_unit L
    · let w := (puncturedMultiplierTotalHomeomorph L χ).symm v
      obtain ⟨k,hk,_⟩ := hK w.1
      have hb : (K w).1=w.1 := congrArg (Bundle.TotalSpace.proj : Bundle.TotalSpace ℂ E → _) (hk w.2)
      exact (hbase (K w)).trans (congrArg Subtype.val hb)
    · have h := hKP ((puncturedMultiplierTotalHomeomorph L χ).symm v)
      change P (K ((puncturedMultiplierTotalHomeomorph L χ).symm v))=(show ℂ from v.1.2)^2 at h
      change P (K ((puncturedMultiplierTotalHomeomorph L χ).symm v))=(show ℂ from v.1.2)^2*1
      rw [mul_one]
      exact h

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.induced_integer_spin_line_character
