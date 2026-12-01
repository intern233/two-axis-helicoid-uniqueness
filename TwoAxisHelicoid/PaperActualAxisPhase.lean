import TwoAxisHelicoid.PaperGeometricIntegerDifferential
import TwoAxisHelicoid.HarmonicAxisPhaseExtension

/-! Actual Gauss phases in every original geometric normal-form tuple.
The same surface, normal, complex atlas and biholomorphism are retained.
The end coefficient 2(a-m)/c is identified separately by IntegerAxisCoefficient. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology InnerProductSpace Matrix
open scoped Topology ContDiff Manifold ComplexConjugate
set_option maxHeartbeats 2400000
attribute [local irreducible] coordinateData

theorem paper_axis_actual_phase {M : Set E3}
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
    (∀ y∈Ioo (0:ℝ) (2*t),‖stereoGauss (N (coordinateToEuclidean (Xg (I*y))))‖=1) ∧
    (∃ φ:ℝ → ℝ,ContinuousOn φ (Ioo 0 (2*t)) ∧ ∀ y∈Ioo (0:ℝ) (2*t),
      stereoGauss (N (coordinateToEuclidean (Xg (I*y))))=exp (I*(φ y:ℂ))) ∧
    (∀ (φ ψ:ℝ → ℝ),ContinuousOn φ (Ioo 0 (2*t)) → ContinuousOn ψ (Ioo 0 (2*t)) →
      (∀ y∈Ioo (0:ℝ) (2*t),stereoGauss (N (coordinateToEuclidean (Xg (I*y))))=exp (I*(φ y:ℂ))) →
      (∀ y∈Ioo (0:ℝ) (2*t),stereoGauss (N (coordinateToEuclidean (Xg (I*y))))=exp (I*(ψ y:ℂ))) →
      ∃ n:ℤ,∀ y∈Ioo (0:ℝ) (2*t),φ y-ψ y=2*Real.pi*n) ∧
    ∀ φ:ℝ → ℝ,ContinuousOn φ (Ioo 0 (2*t)) →
      (∀ y∈Ioo (0:ℝ) (2*t),stereoGauss (N (coordinateToEuclidean (Xg (I*y))))=exp (I*(φ y:ℂ))) →
      ∃ δ:ℝ → ℝ,ContDiff ℝ ∞ δ ∧
        (∀ y∈Ioo (0:ℝ) (2*t),δ y=φ y-(2*(a-(m:ℝ))/c)*Xg (I*y) 2) ∧
        δ t-δ 0=Real.pi*(2*(m:ℝ)-1) ∧ δ (2*t)-δ t=Real.pi*(2*(m:ℝ)-1) := by
  let _:=S
  intro X hol inv Xg cover neg conjugation height root gauss
  obtain ⟨imm,hh,hg⟩:=paper_geometric_integer_differential_data hM hS normal unit ht ha hc m
    X hol inv Xg cover neg conjugation height root gauss
  have hh':∀ z∉(rhombicPeriodPair t ht).lattice,
      puncturedImmersionCoefficient (rhombicPeriodPair t ht) Xg z 2=coordinateData t a c ht z 2:=by
    intro z hz
    simpa [coordinateData] using hh z hz
  have closed:thetaG t a=0:=by
    rw [thetaG_eq_weierstrassP_of_pos ht ht a
      (real_not_mem_rhombic_lattice_of_pos ht ha.1 (by linarith [ha.2])),root,thetaZeta_one]
    push_cast
    ring
  have phase (y:ℝ) (hy:y∈Ioo (0:ℝ) (2*t)) :
      stereoGauss (N (coordinateToEuclidean (Xg (I*y))))=thetaGauss t a m (I*y):=
    gauss _ ((not_mem_gaussLogPoleSet _ _ _).mpr (integerAxis_regular_points ht ha hy))
  refine ⟨?_,?_,?_,?_⟩
  · intro y hy
    rw [phase y hy,Complex.norm_def,thetaGauss_axis_normSq ht ha m hy,Real.sqrt_one]
  · obtain ⟨φ,continuous,lift⟩:=harmonic_axis_continuous_phase ht ha hc closed m imm hh'
    exact ⟨φ,continuous,fun y hy=>(phase y hy).trans (lift y hy)⟩
  · intro φ ψ cf cg lf lg
    let J:=Ioo (0:ℝ) (2*t)
    let _ : PreconnectedSpace J:=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
    have htJ:t∈J:=⟨ht,by linarith⟩
    obtain ⟨n,eq⟩:=continuous_real_argument_difference (⟨t,htJ⟩:J)
      (continuousOn_iff_continuous_domRestrict.mp cf)
      (continuousOn_iff_continuous_domRestrict.mp cg)
      (fun y=>(lf y y.property).symm.trans (lg y y.property))
    exact ⟨n,fun y hy=>eq ⟨y,hy⟩⟩
  · intro φ cf lf
    exact harmonic_axis_relative_phase_extension ht ha hc closed m imm hh' cf
      (fun y hy=>(phase y hy).symm.trans (lf y hy))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_axis_actual_phase
