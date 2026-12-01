import TwoAxisHelicoid.PaperGeometricIntegerDifferential
import TwoAxisHelicoid.PaperIntegerBranchTheorem
import TwoAxisHelicoid.ImaginaryAxisHeightDiffeomorphism
import TwoAxisHelicoid.HarmonicBasicDataRecognition

/-! The first two clauses of Definition-Proposition7.2 for ANY given
original geometric normal form. Both inverse identities and smoothness
of the actual height and its constructed inverse are conclusions. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology InnerProductSpace Matrix
open scoped Topology ContDiff Manifold ComplexConjugate
set_option maxHeartbeats 2400000

theorem paper_definition_proposition_7_2_parts_1_2 {M : Set E3}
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
    Xg 1=0 →
    ((∀ y∈Ioo (0:ℝ) (2*t),I*(y:ℂ)∉(rhombicPeriodPair t ht).lattice ∧
      Xg (I*y)=![0,0,Xg (I*y) 2]) ∧ Xg (I*t)=0) ∧
    (∀ y∈Ioo (0:ℝ) (2*t),
      HasDerivAt (fun u:ℝ=>Xg (I*u) 2)
        (c*(Real.pi/t-(thetaZeta t 1).re-((rhombicPeriodPair t ht).weierstrassP (I*y)).re)) y ∧
      c*(Real.pi/t-(thetaZeta t 1).re-((rhombicPeriodPair t ht).weierstrassP (I*y)).re)≠0) ∧
    ∃ g:ℝ → ℝ,(∀ s,g s∈Ioo (0:ℝ) (2*t) ∧ Xg (I*g s) 2=s) ∧
      (∀ y∈Ioo (0:ℝ) (2*t),g (Xg (I*y) 2)=y) ∧
      ContDiffOn ℝ ∞ (fun y:ℝ=>Xg (I*y) 2) (Ioo 0 (2*t)) ∧ ContDiff ℝ ∞ g := by
  let _:=S
  intro X hol inv Xg cover neg conjugation height root gauss center
  have one:=paper_theorem_8_8 hM hS normal unit ht ha hc m X hol inv Xg cover neg conjugation height root gauss center
  subst m
  obtain ⟨imm,hh,hg⟩:=paper_geometric_integer_differential_data hM hS normal unit ht ha hc 1
    X hol inv Xg cover neg conjugation height root gauss
  have basic:∀ z∉gaussLogPoleSet (rhombicPeriodPair t ht) a,
      nullGauss (puncturedImmersionCoefficient (rhombicPeriodPair t ht) Xg z)=1*thetaGauss t a 1 z:=by
    simpa only [one_mul] using hg
  have hd:=harmonic_basic_gauss_data_has_coordinate_differential ht ha hc norm_one imm hh basic
  have phase (z:ℂ):phasedCoordinateData t a c ht 1 z=coordinateData t a c ht z:=by
    ext j
    fin_cases j <;> simp [phasedCoordinateData,complexVerticalRotation]
  have d:HasTwoAxisHelicoidCoordinateDifferential Xg t a c ht:=by
    intro z hz
    simpa only [phase] using hd z hz
  obtain ⟨derivative,inverse⟩:=actual_imaginary_axis_height_diffeomorphism ht ha hc imm d
  refine ⟨harmonic_imaginary_axis_center ht ha imm center,?_,inverse⟩
  intro y hy
  have coefficient:(I*coordinateData t a c ht (I*y) 2).re=
      c*(Real.pi/t-(thetaZeta t 1).re-((rhombicPeriodPair t ht).weierstrassP (I*y)).re):=by
    simp [coordinateData,root,Complex.mul_re,Complex.mul_im]
    ring
  exact coefficient ▸ derivative y hy

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_definition_proposition_7_2_parts_1_2
