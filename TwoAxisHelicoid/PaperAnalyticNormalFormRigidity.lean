import TwoAxisHelicoid.PaperNormalModelRigidity
import TwoAxisHelicoid.ActualNullDifferentialRegularity

/-! Rigidity from the literal holomorphic Weierstrass differential.
Harmonicity, conformality, regularity and the map's own complex coefficient
are derived rather than supplied as an opaque immersion premise. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Matrix
open scoped ComplexConjugate
set_option maxHeartbeats 1400000

theorem null_derivative_determines_coefficient {L : PeriodPair}
    {X : ℂ → Fin 3 → ℝ} {Φ : Fin 3 → ℂ} {z : ℂ} (hz : z∉L.lattice)
    (hd : HasFDerivAt X (nullRealDerivative Φ) z) :
    puncturedImmersionCoefficient L X z=Φ := by
  rw [puncturedImmersionCoefficient_eq hz]
  have he := (immersionComplexCoefficient_hasFDerivAt hd.differentiableAt).unique hd
  ext j
  apply realCoefficientDerivative_injective
  ext v
  exact congrArg (fun D : ℂ →L[ℝ] (Fin 3 → ℝ) => D v j) he

theorem holomorphic_normal_form_two_axis {L : PeriodPair}
    {X : ℂ → Fin 3 → ℝ} {Φ : ℂ → Fin 3 → ℂ}
    (analytic : AnalyticOnNhd ℂ Φ L.latticeᶜ)
    (null : ∀ z∉L.lattice,ComplexNull (Φ z))
    (regular : ∀ z∉L.lattice,Φ z≠0)
    (derivative : ∀ z∉L.lattice,HasFDerivAt X (nullRealDerivative (Φ z)) z)
    (periodic : ∀ z∉L.lattice,∀ w∈L.lattice,X (z+w)=X z)
    (neg : ∀ z∉L.lattice,X (-z)=![-X z 0,X z 1,-X z 2])
    (conjugation : ∀ z∉L.lattice,X (conj z)=![X z 0,-X z 1,-X z 2]) :
    TwoAxisHarmonicConformalImmersion L X := by
  obtain ⟨_,harmonic,immersion⟩ := actual_holomorphic_null_primitive_regular
    L.isClosed_lattice.isOpen_compl analytic null regular derivative
  refine ⟨fun z hz => (derivative z hz).differentiableAt,
    fun z hz j => (harmonic z hz).comp_CLM (ContinuousLinearMap.proj j),?_,
    fun z hz => (immersion z hz).1,periodic,neg,conjugation⟩
  intro z hz
  rw [conformalCoordinateDerivatives_iff_dot (derivative z hz).differentiableAt,
    (derivative z hz).fderiv]
  obtain ⟨_,h1,hI,orth⟩ := nullRealDerivative_conformal (null z hz) (regular z hz)
  constructor
  · simpa only [dotProduct,pow_two] using h1.trans hI.symm
  · exact orth

/-- The arbitrary normal-form map has the same scalar c as its height form.
The geometric torus-map injectivity is stated on the actual quotient. -/
theorem analytic_normal_form_rigidity {t a c : ℝ} (ht : 0<t)
    (ha : a∈Ioo (0:ℝ) 1) (hc : c≠0) (m : ℤ)
    {X : ℂ → Fin 3 → ℝ} {Φ : ℂ → Fin 3 → ℂ}
    (analytic : AnalyticOnNhd ℂ Φ (rhombicPeriodPair t ht).latticeᶜ)
    (null : ∀ z∉(rhombicPeriodPair t ht).lattice,ComplexNull (Φ z))
    (regular : ∀ z∉(rhombicPeriodPair t ht).lattice,Φ z≠0)
    (derivative : ∀ z∉(rhombicPeriodPair t ht).lattice,HasFDerivAt X (nullRealDerivative (Φ z)) z)
    (periodic : ∀ z∉(rhombicPeriodPair t ht).lattice,∀ w∈(rhombicPeriodPair t ht).lattice,X (z+w)=X z)
    (neg : ∀ z∉(rhombicPeriodPair t ht).lattice,X (-z)=![-X z 0,X z 1,-X z 2])
    (conjugation : ∀ z∉(rhombicPeriodPair t ht).lattice,X (conj z)=![X z 0,-X z 1,-X z 2])
    (injective : ∀ x y,x∉(rhombicPeriodPair t ht).lattice → y∉(rhombicPeriodPair t ht).lattice →
      X x=X y → periodTorusProjection (rhombicPeriodPair t ht) x=periodTorusProjection (rhombicPeriodPair t ht) y)
    (height : ∀ z∉(rhombicPeriodPair t ht).lattice,Φ z 2=coordinateData t a c ht z 2)
    (gauss : ∀ z∉gaussLogPoleSet (rhombicPeriodPair t ht) a,nullGauss (Φ z)=thetaGauss t a m z)
    (center : X 1=0) :
    m=1 ∧ t=t0 ∧ a=a0 ∧ ∀ z∉(rhombicPeriodPair t ht).lattice,X z=c • X0global z := by
  let L:=rhombicPeriodPair t ht
  have hX := holomorphic_normal_form_two_axis analytic null regular derivative periodic neg conjugation
  have coeff (z : ℂ) (hz : z∉L.lattice) : puncturedImmersionCoefficient L X z=Φ z :=
    null_derivative_determines_coefficient hz (derivative z hz)
  have inj : Function.Injective (harmonicTorusImmersion hX) := by
    intro x y hxy
    obtain ⟨u,hu⟩ := Quotient.exists_rep x.1
    obtain ⟨v,hv⟩ := Quotient.exists_rep y.1
    have hup : periodTorusProjection L u=x.1 := hu
    have hvp : periodTorusProjection L v=y.1 := hv
    have hun : u∉L.lattice := fun h => x.2 (hup.symm.trans ((periodTorusProjection_eq_zero L u).mpr h))
    have hvn : v∉L.lattice := fun h => y.2 (hvp.symm.trans ((periodTorusProjection_eq_zero L v).mpr h))
    have hx : x=⟨periodTorusProjection L u,fun h => hun ((periodTorusProjection_eq_zero L u).mp h)⟩ := Subtype.ext hup.symm
    have hy : y=⟨periodTorusProjection L v,fun h => hvn ((periodTorusProjection_eq_zero L v).mp h)⟩ := Subtype.ext hvp.symm
    rw [hx,hy,harmonicTorusImmersion_projection hX hun,harmonicTorusImmersion_projection hX hvn] at hxy
    apply Subtype.ext
    exact hup.symm.trans ((injective u v hun hvn hxy).trans hvp)
  apply centered_normal_form_eq_model ht ha hc m hX inj _ _ center
  · intro z hz
    rw [coeff z hz]
    exact height z hz
  · intro z hz
    rw [coeff z ((not_mem_gaussLogPoleSet L a z).mp hz).1]
    exact gauss z hz

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.null_derivative_determines_coefficient
#print axioms TwoAxisHelicoid.Paper.holomorphic_normal_form_two_axis
#print axioms TwoAxisHelicoid.Paper.analytic_normal_form_rigidity
