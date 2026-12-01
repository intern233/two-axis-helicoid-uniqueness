import TwoAxisHelicoid.PaperGivenRhombicCoordinates
import TwoAxisHelicoid.PaperActualChartWeierstrass

/-! The given original normal and Hodge height form in every supplied
biholomorphic marking of the same original compactification. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Matrix
open scoped Topology Manifold ContDiff RealInnerProductSpace
set_option maxHeartbeats 2000000

theorem paper_given_marked_tangent {M : Set E3} {N : E3 → E3}
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (unit : ∀ x∈M,‖N x‖=1) :
    letI:=S
    ∀ (E : PuncturedComplexEnd M),E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    letI:=compactifiedEndAtlas E
    ∀ {L : PeriodPair} (J : OnePoint M ≃ₜ PeriodTorus L),J OnePoint.infty=0 →
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J → ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω J.symm →
    ∀ z∉L.lattice,
    coordinateToEuclidean (paperMarkedCover J z)∈M ∧
    ∀ v : ℂ,cross3 (N (coordinateToEuclidean (paperMarkedCover J z)))
      (fderiv ℝ (coordinateToEuclidean ∘ paperMarkedCover J) z v)=
      fderiv ℝ (coordinateToEuclidean ∘ paperMarkedCover J) z (I*v) := by
  let _:=S
  let _:=hS.1
  intro E hE
  let _:=compactifiedEndAtlas E
  let _:=compactifiedEndAtlas_isManifold E hE
  intro L J zero hol inv z hz
  have finite : J.symm (periodTorusProjection L z)≠OnePoint.infty := by
    intro eq
    apply hz
    apply (periodTorusProjection_eq_zero L z).mp
    exact (J.apply_symm_apply _).symm.trans ((congrArg J eq).trans zero)
  obtain ⟨x,hx⟩ := OnePoint.ne_infty_iff_exists.mp finite
  let e:=chartAt ℂ x
  let χ:=finiteOnePointChart e
  have hc : χ∈atlas ℂ (OnePoint M):=Or.inl ⟨e,chart_mem_atlas ℂ x,rfl⟩
  have src : J.symm (periodTorusProjection L z)∈χ.source := by
    rw [← hx]
    exact (finiteOnePointChart_coe_source _ _).mpr (mem_chart_source ℂ x)
  obtain ⟨u,au,uz,_,germ⟩ := torus_marking_local_coordinate J hol inv χ
    (IsManifold.subset_maximalAtlas hc) z src
  have target : u z∈e.target:=uz.symm ▸ χ.map_source src
  have same : (coordinateToEuclidean ∘ paperMarkedCover J) =ᶠ[𝓝 z]
      (fun w=>(e.symm w:E3)) ∘ u := by
    filter_upwards [germ] with w hw
    change coordinateToEuclidean ((J.symm (periodTorusProjection L w)).elim 0 (fun x : M=>WithLp.ofLp (x:E3)))=_
    rw [← hw]
    rfl
  obtain ⟨D,dD,_,orth,len,orientation⟩ := hS.2 e (chart_mem_atlas ℂ x) (u z) target
  have composed:=dD.comp z (au.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have point := same.self_of_nhds
  change coordinateToEuclidean (paperMarkedCover J z)=(e.symm (u z):E3) at point
  refine ⟨by rw [point]; exact (e.symm (u z)).2,?_⟩
  intro v
  rw [same.fderiv_eq (𝕜:=ℝ),composed.fderiv,point]
  change cross3 (N (e.symm (u z))) (D (v*deriv u z))=D ((I*v)*deriv u z)
  rw [oriented_conformal_tangent_complex D (unit _ (e.symm (u z)).2) orth len orientation,mul_assoc]

theorem oriented_map_weierstrass {X : ℂ → Fin 3 → ℝ} {z : ℂ} {n : E3}
    (diff : DifferentiableAt ℝ X z) (regular : Function.Injective (fderiv ℝ X z))
    (unit : ‖n‖=1)
    (cross : ∀ v : ℂ,cross3 n (fderiv ℝ (coordinateToEuclidean ∘ X) z v)=
      fderiv ℝ (coordinateToEuclidean ∘ X) z (I*v)) :
    (∀ v : ℂ,paperHeightDifferentialAmbient n (fderiv ℝ (coordinateToEuclidean ∘ X) z v)=
      immersionComplexCoefficient X z 2*v) ∧ stereoGauss n=immersionGaussMap X z := by
  refine ⟨actual_height_hodge_coefficient diff n cross,?_⟩
  let D:=fderiv ℝ (coordinateToEuclidean ∘ X) z
  have dd:=(coordinateToEuclidean.hasFDerivAt.comp z diff.hasFDerivAt).fderiv
  have inj : Function.Injective D := by
    rw [show D=coordinateToEuclidean.comp (fderiv ℝ X z) from dd]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3=>ℝ)).symm.injective.comp regular
  have coeff (j : Fin 3) : immersionComplexCoefficient X z j=(D 1 j:ℂ)-I*(D I j:ℂ) := by
    have hj:=((ContinuousLinearMap.proj j : (Fin 3→ℝ) →L[ℝ] ℝ).hasFDerivAt.comp z diff.hasFDerivAt).fderiv
    change fderiv ℝ (fun w=>X w j) z=(ContinuousLinearMap.proj j).comp (fderiv ℝ X z) at hj
    unfold immersionComplexCoefficient scalarComplexCoefficient
    rw [hj]
    dsimp only [D]
    rw [dd]
    rfl
  simpa only [immersionGaussMap,← funext coeff] using oriented_regular_gauss_all unit inj cross

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_given_marked_tangent
#print axioms TwoAxisHelicoid.Paper.oriented_map_weierstrass
