import TwoAxisHelicoid.PaperGeometricIntegerDifferential
import TwoAxisHelicoid.PaperGeometricCoverImage
import TwoAxisHelicoid.PaperGraphPitchNormalization
import TwoAxisHelicoid.HarmonicEndPhysicalPitch

/-! The integer angular speed equals 1/p for the SAME original
standard-position surface and the SAME original normal-form tuple. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
open scoped Topology ContDiff Manifold ComplexConjugate
set_option maxHeartbeats 2200000

theorem paper_given_normal_form_physical_pitch {M : Set E3}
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
    2*(a-(m:ℝ))/c=1/p := by
  let _:=S
  intro X hol inv Xg cover neg conjugation height root gauss
  obtain ⟨imm,hh,hg⟩:=paper_geometric_integer_differential_data standard.1.1 hS normal unit ht ha hc m
    X hol inv Xg cover neg conjugation height root gauss
  have hh':∀ z∉(rhombicPeriodPair t ht).lattice,
      puncturedImmersionCoefficient (rhombicPeriodPair t ht) Xg z 2=coordinateData t a c ht z 2:=by
    intro z hz
    simpa [coordinateData] using hh z hz
  have image:=paper_geometric_cover_image X cover imm
  have distance:DistTendsToZero M (helicoidSurface p):=
    graphEnd_dist' standard.1.1 (graphEnd_of_standard standard.2.1 standard.2.2.1)
  have approach:ApproachesSetAtInfinity (range (harmonicTorusImmersion imm))
      (range (axisRuledHelicoid I p⁻¹ 0)):=by
    rw [← helicoid_preimage p standard.2.1]
    intro ε pos
    obtain ⟨R,all⟩:=distance ε pos
    refine ⟨R,?_⟩
    rintro x ⟨q,rfl⟩ far
    have mem:coordinateToEuclidean (harmonicTorusImmersion imm q)∈M:=image ▸ mem_range_self q
    have close:=all _ mem (far.trans (norm_le_norm_coord _))
    obtain ⟨y,hy,dy⟩:=(infDist_lt_iff (range_nonempty (helicoidMap p))).mp close
    refine ⟨WithLp.ofLp y,show coordinateToEuclidean (WithLp.ofLp y)∈helicoidSurface p from hy,?_⟩
    calc
      dist (harmonicTorusImmersion imm q) (WithLp.ofLp y)=‖harmonicTorusImmersion imm q-WithLp.ofLp y‖:=dist_eq_norm _ _
      _≤‖coordinateToEuclidean (harmonicTorusImmersion imm q-WithLp.ofLp y)‖:=norm_le_norm_coord _
      _=dist (coordinateToEuclidean (harmonicTorusImmersion imm q)) y:=by rw [map_sub,dist_eq_norm];rfl
      _<ε:=dy
  simpa only [one_div] using harmonic_integer_physical_pitch ht ha hc m imm hh' hg approach

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_given_normal_form_physical_pitch
