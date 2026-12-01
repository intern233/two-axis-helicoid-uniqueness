import TwoAxisHelicoid.PaperGeometricCoverImmersion
import TwoAxisHelicoid.PaperTorusCoverTangent
import TwoAxisHelicoid.PaperActualHeightCoefficient
import TwoAxisHelicoid.PaperActualGaussCoefficient

/-! The same genuine geometric normal form gives the actual integer
Weierstrass differential, independently of the m=1 classification. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology InnerProductSpace Matrix
open scoped Topology ContDiff Manifold ComplexConjugate
set_option maxHeartbeats 2200000
attribute [local irreducible] coordinateData

theorem paper_geometric_integer_differential_data {M : Set E3}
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
    TwoAxisHarmonicConformalImmersion (rhombicPeriodPair t ht) Xg ∧
      (∀ z∉(rhombicPeriodPair t ht).lattice,
        puncturedImmersionCoefficient (rhombicPeriodPair t ht) Xg z 2=
          I*(c:ℂ)*((rhombicPeriodPair t ht).weierstrassP z-(rhombicPeriodPair t ht).weierstrassP a)) ∧
      (∀ z∉gaussLogPoleSet (rhombicPeriodPair t ht) a,
        nullGauss (puncturedImmersionCoefficient (rhombicPeriodPair t ht) Xg z)=thetaGauss t a m z) := by
  let _:=S
  let _:=hS.1
  intro X hX hi Xg cover neg conjugation height root gauss
  let L:=rhombicPeriodPair t ht
  have imm := paper_geometric_cover_immersion hM hS normal unit X hX hi Xg cover neg conjugation
  have coverE (z : ℂ) (hz : z∉L.lattice) :
      (X ⟨periodTorusProjection L z,fun h => hz ((periodTorusProjection_eq_zero L z).mp h)⟩:E3)=
        coordinateToEuclidean (Xg z) := congrArg coordinateToEuclidean (cover z hz)
  have cross := paper_biholomorphic_cover_tangent hM hS normal unit X hX hi
    (coordinateToEuclidean ∘ Xg) coverE
  dsimp only [Function.comp_apply] at cross
  have hn (z : ℂ) (hz : z∉L.lattice) : ‖N (coordinateToEuclidean (Xg z))‖=1 := by
    rw [← coverE z hz]
    exact unit _ (X _).2
  have hh (z : ℂ) (hz : z∉L.lattice) :
      puncturedImmersionCoefficient L Xg z 2=coordinateData t a c ht z 2 := by
    have h := height z hz 1
    rw [actual_height_hodge_coefficient (imm.differentiable z hz) _ (cross z hz),mul_one,mul_one] at h
    rw [puncturedImmersionCoefficient_eq hz]
    simpa [coordinateData,root] using h
  have hh' (z : ℂ) (hz : z∉L.lattice) :
      puncturedImmersionCoefficient L Xg z 2=I*(c:ℂ)*(L.weierstrassP z-L.weierstrassP a) := by
    simpa [coordinateData] using hh z hz
  have hg (z : ℂ) (hz : z∉gaussLogPoleSet L a) :
      nullGauss (puncturedImmersionCoefficient L Xg z)=thetaGauss t a m z := by
    have off := ((not_mem_gaussLogPoleSet L a z).mp hz).1
    have hne := null_height_nonzero_away_pair ht ha
      (mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hc)) hh' hz
    rw [puncturedImmersionCoefficient_eq off] at hne ⊢
    rw [← actual_gauss_eq_immersionComplexCoefficient (imm.differentiable z off)
      (hn z off) (cross z off) hne]
    exact gauss z hz
  exact ⟨imm,hh',hg⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_geometric_integer_differential_data
