import TwoAxisHelicoid.PaperGeometricCoverImmersion
import TwoAxisHelicoid.PaperTorusCoverTangent
import TwoAxisHelicoid.PaperActualHeightCoefficient
import TwoAxisHelicoid.PaperActualGaussCoefficient
import TwoAxisHelicoid.PaperNormalModelRigidity

/-! Definition-Theorem 12.1(2) for an arbitrary genuine geometric normal
form. The actual biholomorphism, normal, height-plus-Hodge form and Gauss
map are retained. Harmonicity, conformality, regularity, periodicity and
the analytic coefficient identifications are derived in this theorem. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology InnerProductSpace Matrix
open scoped Topology ContDiff Manifold ComplexConjugate
set_option maxHeartbeats 2200000
attribute [local irreducible] coordinateData

theorem paper_geometric_normal_form_rigidity {M : Set E3}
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
    m=1 ∧ t=t0 ∧ a=a0 ∧
      (∀ z∉(rhombicPeriodPair t ht).lattice,Xg z=c • X0global z) ∧
      M=(fun x : E3 => c • x) '' paperM0 := by
  let _:=S
  let _:=hS.1
  intro X hX hi Xg cover neg conjugation height root gauss center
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
  have inj:=paper_geometric_cover_injective X cover imm
  obtain ⟨hm,ht0,ha0,point⟩ := centered_normal_form_eq_model ht ha hc m imm inj hh hg center
  obtain ⟨_,_,_,im⟩ := centered_normal_form_image_eq_model ht ha hc m imm inj hh hg center
  refine ⟨hm,ht0,ha0,point,?_⟩
  have eq (q : PuncturedPeriodTorus L) :
      coordinateToEuclidean (harmonicTorusImmersion imm q)=(X q:E3) := by
    obtain ⟨z,hz⟩ := Quotient.exists_rep q.1
    have hp : periodTorusProjection L z=q.1 := hz
    have off : z∉L.lattice := fun h => q.2 (hp.symm.trans ((periodTorusProjection_eq_zero L z).mpr h))
    have qp : q=⟨periodTorusProjection L z,fun h => off ((periodTorusProjection_eq_zero L z).mp h)⟩ :=
      Subtype.ext hp.symm
    rw [qp,harmonicTorusImmersion_projection imm off,← coverE z off]
  rw [← im]
  ext x
  constructor
  · intro hx
    refine ⟨X.symm ⟨x,hx⟩,?_⟩
    change coordinateToEuclidean (harmonicTorusImmersion imm (X.symm ⟨x,hx⟩))=x
    rw [eq,X.apply_symm_apply]
  · rintro ⟨q,rfl⟩
    change coordinateToEuclidean (harmonicTorusImmersion imm q)∈M
    rw [eq]
    exact (X q).2

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_geometric_normal_form_rigidity
