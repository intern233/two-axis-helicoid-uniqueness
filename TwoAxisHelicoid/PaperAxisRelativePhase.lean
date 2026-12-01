import TwoAxisHelicoid.PaperActualAxisPhase
import TwoAxisHelicoid.PaperAxisPitchCoefficient
import TwoAxisHelicoid.PaperNormalFormPhysicalPitch
import TwoAxisHelicoid.HarmonicAxisPhysicalTangency

/-! Definition-Proposition7.2(3-6) for the same original surface,
normal, normal-form tuple, genuine end chart and end coefficient.
Both physical pitch and actual tangent-plane equality are derived. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology InnerProductSpace Matrix
open scoped Topology ContDiff Manifold ComplexConjugate
set_option maxHeartbeats 2600000

theorem paper_definition_proposition_7_2_parts_3_6 {M : Set E3}
    {p:ℝ} (standard:InStandardPosition M p) {N : E3 → E3}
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
    ∀ E:PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    ∀ α:ℝ,(∃ Q:ℂ → ℂ,AnalyticAt ℂ Q 0 ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ),
      paperChartOmega N E.coord z-I*(α:ℂ)*paperChartHeight N E.coord z=Q z) →
    α=1/p ∧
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
        (∀ y∈Ioo (0:ℝ) (2*t),δ y=φ y-α*Xg (I*y) 2) ∧
        δ t-δ 0=Real.pi*(2*(m:ℝ)-1) ∧ δ (2*t)-δ t=Real.pi*(2*(m:ℝ)-1) ∧
        ∀ y∈Ioo (0:ℝ) (2*t),
          (range (fderiv ℝ (coordinateToEuclidean ∘ Xg) (I*y))=
            range (fderiv ℝ (helicoidMap p) (0,Xg (I*y) 2/p)) ↔
              ∃ n:ℤ,δ y-δ t=(n:ℝ)*Real.pi) := by
  let _:=S
  intro X hol inv Xg cover neg conjugation height root gauss center E endhol α coefficient
  have pitch:=paper_definition_proposition_7_2_part_5 standard hS normal unit E endhol α coefficient
  have speed:=paper_given_normal_form_physical_pitch standard hS normal unit ht ha hc m
    X hol inv Xg cover neg conjugation height root gauss
  have eq:2*(a-(m:ℝ))/c=α:=speed.trans pitch.symm
  obtain ⟨norm,exist,unique,extend⟩:=paper_axis_actual_phase standard.1.1 hS normal unit ht ha hc m
    X hol inv Xg cover neg conjugation height root gauss
  refine ⟨pitch,norm,exist,unique,?_⟩
  intro φ continuous lift
  obtain ⟨δ,smooth,relative,lo,hi⟩:=extend φ continuous lift
  rw [eq] at relative
  refine ⟨δ,smooth,relative,lo,hi,?_⟩
  intro y hy
  obtain ⟨imm,hh,hg⟩:=paper_geometric_integer_differential_data standard.1.1 hS normal unit ht ha hc m
    X hol inv Xg cover neg conjugation height root gauss
  apply harmonic_axis_physical_tangency ht ha hc standard.2.1 m imm hh hg center
  · intro u hu
    have e:=gauss _ ((not_mem_gaussLogPoleSet _ _ _).mpr (integerAxis_regular_points ht ha hu))
    exact e.symm.trans (lift u hu)
  · intro u hu
    rw [relative u hu,pitch]
    ring
  · exact hy

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_definition_proposition_7_2_parts_3_6
