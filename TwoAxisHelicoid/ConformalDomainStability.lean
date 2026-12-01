import TwoAxisHelicoid.ConformalDomainAlmostMinimal
import TwoAxisHelicoid.AlmostMinimalJacobi
import TwoAxisHelicoid.HarmonicCompactNormalVariation
import TwoAxisHelicoid.EuclideanCoordinateArea
import TwoAxisHelicoid.MinimalChartComplexData
import TwoAxisHelicoid.ImmersedTangentProjection
import TwoAxisHelicoid.HarmonicRegularLocus
import TwoAxisHelicoid.EuclideanMorreyHull

/-!
Euclidean Jacobi stability of the regular patches of an actual Morrey disk
of the complete conformal domain metric `δ⁻² g` on `U = {δ > 0}` that lies
in the level set `{δ = 1}`, where `δ` is flat to fourth order.

The disk is Euclidean harmonic and conformal, and its Euclidean area is
minimal up to a quartic relative error under every compactly supported
smooth displacement (`TwoAxisHelicoid.canonical_domain_morrey_almost_minimal`).
Along the actual normal variation of a regular patch this is exactly the
hypothesis of `TwoAxisHelicoid.almost_minimizing_patch_jacobi_energy_nonnegative`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Matrix Manifold InnerProductSpace MeasureTheory Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Harmonicity and Euclidean conformality of a map into Euclidean space
give the coordinate predicates used by the actual area Hessian. -/
theorem euclidean_coordinate_data_of_harmonic_conformal
    {u : ℂ → EuclideanSpace ℝ (Fin 3)} {z : ℂ} (harmonic : HarmonicAt u z)
    (conformal : ⟪fderiv ℝ u z 1,fderiv ℝ u z I⟫=0 ∧ ‖fderiv ℝ u z 1‖=‖fderiv ℝ u z I‖) :
    (∀ j,HarmonicAt (fun w => (surfaceCartesianEquiv ∘ u) w j) z) ∧
      ConformalCoordinateDerivatives (surfaceCartesianEquiv ∘ u) z := by
  let X := surfaceCartesianEquiv ∘ u
  have harmonicX : HarmonicAt X z := harmonic.comp_CLM surfaceCartesianEquiv.toContinuousLinearMap
  have differentiable : DifferentiableAt ℝ X z := harmonicX.1.differentiableAt (by norm_num)
  have back : coordinateToEuclidean ∘ X=u := by
    funext w
    exact surfaceEuclidean_toCartesian (u w)
  have derivative : fderiv ℝ u z=coordinateToEuclidean.comp (fderiv ℝ X z) := by
    rw [←back]
    exact (coordinateToEuclidean.hasFDerivAt.comp z differentiable.hasFDerivAt).fderiv
  obtain ⟨orth,equal⟩ := conformal
  rw [derivative,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    coordinate_euclidean_inner] at orth
  rw [derivative,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply] at equal
  have equalDot : fderiv ℝ X z 1 ⬝ᵥ fderiv ℝ X z 1=fderiv ℝ X z I ⬝ᵥ fderiv ℝ X z I := by
    rw [←coordinate_euclidean_inner,←coordinate_euclidean_inner,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq,equal]
  exact ⟨fun j => harmonicX.comp_CLM (ContinuousLinearMap.proj j),
    (conformalCoordinateDerivatives_iff_dot differentiable).mpr ⟨equalDot,orth⟩⟩

/-- Jacobi stability of a regular open patch of a harmonic, Euclidean
conformal disk whose Euclidean area is minimal up to a quartic relative
error under every compactly supported smooth displacement of the patch. -/
theorem euclidean_almost_minimal_patch_stable {u : ℂ → EuclideanSpace ℝ (Fin 3)}
    {Ω : Set ℂ} (openΩ : IsOpen Ω)
    (harmonic : ∀ z∈Ω,HarmonicAt u z)
    (conformal : ∀ z∈Ω,⟪fderiv ℝ u z 1,fderiv ℝ u z I⟫=0 ∧ ‖fderiv ℝ u z 1‖=‖fderiv ℝ u z I‖)
    (regular : ∀ z∈Ω,Function.Injective (fderiv ℝ (surfaceCartesianEquiv ∘ u) z))
    {v : ℝ × ℝ → ℝ} (smooth : ContDiff ℝ ∞ v) (compact : HasCompactSupport v)
    (support : tsupport (scalarComplexLift v)⊆Ω)
    (almost : ∀ D : ℂ → EuclideanSpace ℝ (Fin 3),ContDiff ℝ ∞ D →
      tsupport D⊆tsupport (scalarComplexLift v) →
      ∃ B : ℝ,0≤B ∧ ∀ᶠ s in 𝓝 (0:ℝ),
        riemannianArea euclideanMetric u (tsupport (scalarComplexLift v))≤
          (1+B*s^4)*riemannianArea euclideanMetric (fun z => u z+s • D z)
            (tsupport (scalarComplexLift v))) :
    0≤planarQuadraticEnergy
      (fun p => jacobiPotentialDensity (surfaceCartesianEquiv ∘ u) (planeComplex p)) v := by
  let X := surfaceCartesianEquiv ∘ u
  have data (z : ℂ) (hz : z∈Ω) :=
    euclidean_coordinate_data_of_harmonic_conformal (harmonic z hz) (conformal z hz)
  have harmonicCoord (z : ℂ) (hz : z∈Ω) : ∀ j,HarmonicAt (fun w => X w j) z := (data z hz).1
  have conformalX (z : ℂ) (hz : z∈Ω) : ConformalCoordinateDerivatives X z := (data z hz).2
  have differentiableX (z : ℂ) (hz : z∈Ω) : DifferentiableAt ℝ X z :=
    (analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt
      (harmonicCoord z hz j)).differentiableAt
  let N := fun z => scalarComplexLift v z • harmonicChartNormal X z
  have smoothN : ContDiff ℝ ∞ N :=
    harmonic_compact_normal_field_smooth harmonicCoord conformalX regular smooth support
  let D := coordinateToEuclidean ∘ N
  have smoothD : ContDiff ℝ ∞ D := coordinateToEuclidean.contDiff.comp smoothN
  have supportD : tsupport D⊆tsupport (scalarComplexLift v) := by
    apply closure_mono
    intro z hz
    change D z≠0 at hz
    change scalarComplexLift v z≠0
    intro zero
    apply hz
    simp only [D,N,Function.comp_apply,zero,zero_smul,map_zero]
  have compactK : IsCompact (tsupport (scalarComplexLift v)) :=
    (compact.comp_homeomorph Complex.equivRealProdCLM.toHomeomorph).isCompact
  have coordinateVariation (s : ℝ) :
      (fun z => u z+s • D z)=coordinateToEuclidean ∘ (fun z => X z+s • N z) := by
    funext z
    simp only [Function.comp_apply,map_add,map_smul,D]
    change u z+s • coordinateToEuclidean (N z)=
      coordinateToEuclidean (surfaceCartesianEquiv (u z))+s • coordinateToEuclidean (N z)
    rw [surfaceEuclidean_toCartesian]
  have movedArea (s : ℝ) : riemannianArea euclideanMetric (fun z => u z+s • D z)
      (tsupport (scalarComplexLift v))=
      ∫ z in tsupport (scalarComplexLift v),harmonicPlaneVariationDensity X v s z := by
    rw [coordinateVariation]
    unfold riemannianArea
    apply setIntegral_congr_fun compactK.measurableSet
    intro z hz
    exact euclidean_coordinate_area_density
      ((differentiableX z (support hz)).add ((smoothN.differentiable (by simp) z).const_smul s))
  have baseArea : riemannianArea euclideanMetric u (tsupport (scalarComplexLift v))=
      ∫ z in tsupport (scalarComplexLift v),harmonicPlaneVariationDensity X v 0 z := by
    have h := movedArea 0
    simp only [zero_smul,add_zero] at h
    exact h
  obtain ⟨B,hB,hAlmost⟩ := almost D smoothD supportD
  have joint (z : ℂ) (hz : z∈tsupport (scalarComplexLift v)) :=
    harmonic_patch_variation_density_joint (harmonicCoord z (support hz))
      (conformalX z (support hz)) (regular z (support hz)) smooth
  have slices := compact_slice_integral_hessian compactK compactK.measurableSet
    (Subset.refl _) joint
  have continuousArea : ContinuousAt
      (fun s => ∫ z in tsupport (scalarComplexLift v),harmonicPlaneVariationDensity X v s z) 0 :=
    slices.1.self_of_nhds.continuousAt
  have bounded : ∀ᶠ s in 𝓝 (0:ℝ),
      (∫ z in tsupport (scalarComplexLift v),harmonicPlaneVariationDensity X v s z)<
        (∫ z in tsupport (scalarComplexLift v),harmonicPlaneVariationDensity X v 0 z)+1 :=
    continuousArea.eventually_lt continuousAt_const (lt_add_one _)
  apply almost_minimizing_patch_jacobi_energy_nonnegative openΩ harmonicCoord conformalX regular
    smooth compact support
    (C := B*((∫ z in tsupport (scalarComplexLift v),harmonicPlaneVariationDensity X v 0 z)+1))
  filter_upwards [hAlmost,bounded] with s hs hb
  rw [baseArea,movedArea] at hs
  have nonneg : 0≤B*s^4 := mul_nonneg hB (by positivity)
  have step := mul_le_mul_of_nonneg_left hb.le nonneg
  nlinarith

/-- An embedded loop in an open subset of Euclidean space has distinct
image points. -/
theorem smooth_embedded_open_loop_nonconstant
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} {γ : freeLoop U}
    (embedded : IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γ) :
    ∃ a b,γ a≠γ b := by
  refine ⟨0,((1/2:ℝ):loopCircle),?_⟩
  intro equal
  have halfZero : ((1/2:ℝ):loopCircle)=0 := (embedded.embedding.injective equal).symm
  have impossible := (AddCircle.coe_eq_zero_iff_of_mem_Ico
    (by norm_num : (1/2:ℝ)∈Ico 0 1)).mp halfZero
  norm_num at impossible

section Domain

variable {δ : EuclideanSpace ℝ (Fin 3) → ℝ}
  (hδ : ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ,ℝ) ∞ δ)
  (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) (hU : ∀ x,x∈U ↔ 0<δ x)

/-- Euclidean Jacobi stability of every regular open patch of an actual
Morrey disk of the conformal domain metric lying in the flat level
`{δ = 1}`. -/
theorem canonical_domain_morrey_regular_patch_stable
    (flat : ∃ C ρ : ℝ,0<ρ ∧ ∀ x : EuclideanSpace ℝ (Fin 3),δ x=1 →
      ∀ w : EuclideanSpace ℝ (Fin 3),‖w‖≤ρ → 1-C*‖w‖^4≤δ (x+w))
    {γU : freeLoop U} {q : C(closedDisk,U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q)
    (core : ∀ z∈closedBall (0:ℂ) 1,δ (Q z)=1)
    (harmonic : ∀ z∈ball (0:ℂ) 1,HarmonicAt (fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z)
    {Ω : Set ℂ} (openΩ : IsOpen Ω) (insideΩ : Ω⊆ball (0:ℂ) 1)
    (regular : ∀ z∈Ω,Function.Injective
      (fderiv ℝ (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z))
    {v : ℝ × ℝ → ℝ} (smooth : ContDiff ℝ ∞ v) (compact : HasCompactSupport v)
    (support : tsupport (scalarComplexLift v)⊆Ω) :
    0≤planarQuadraticEnergy (fun p => jacobiPotentialDensity
      (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) (planeComplex p)) v := by
  obtain ⟨C,ρ,hρ,hflat⟩ := flat
  have compactK : IsCompact (tsupport (scalarComplexLift v)) :=
    (compact.comp_homeomorph Complex.equivRealProdCLM.toHomeomorph).isCompact
  exact euclidean_almost_minimal_patch_stable openΩ (fun z hz => harmonic z (insideΩ hz))
    (fun z hz => (canonical_domain_morrey_bridge hδ U hU hq hQ (insideΩ hz)).2.1) regular smooth
    compact support (fun D smoothD supportD => canonical_domain_morrey_almost_minimal hδ U hU hρ
      hflat hq hQ core smoothD compactK (support.trans insideΩ) supportD)

/-- A Morrey disk of the conformal domain metric spanning a nonconstant
loop has nonconstant interior coordinates. -/
theorem canonical_domain_morrey_coordinates_nonconstant {γU : freeLoop U} {q : C(closedDisk,U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q)
    (nonconstant : ∃ a b,γU a≠γU b) :
    ∃ x∈ball (0:ℂ) 1,∃ y∈ball (0:ℂ) 1,
      (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) x≠
        (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) y := by
  obtain ⟨a,b,different⟩ := nonconstant
  obtain ⟨σ,phase,trace⟩ := hq.trace
  obtain ⟨α,hα⟩ := weak_circle_phase_surjective phase a
  obtain ⟨β,hβ⟩ := weak_circle_phase_surjective phase b
  have value (θ : loopCircle) : Q (diskBoundary θ)=γU (σ θ) :=
    (hQ.1 (diskBoundary θ)).trans (congrArg (fun F : freeLoop _ => F θ) trace)
  have continuousU : ContinuousOn (fun w => (Q w : EuclideanSpace ℝ (Fin 3)))
      (closedBall (0:ℂ) 1) := by
    obtain ⟨_,N,_,inN,smoothQ⟩ := id hQ
    exact continuous_subtype_val.comp_continuousOn (smoothQ.continuousOn.mono inN)
  by_contra missing
  have equal : ∀ x∈ball (0:ℂ) 1,∀ y∈ball (0:ℂ) 1,
      (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) x=
        (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) y := by
    simpa only [not_exists,not_and,not_not] using missing
  have constant : EqOn (fun w => (Q w : EuclideanSpace ℝ (Fin 3)))
      (fun _ => (Q 0 : EuclideanSpace ℝ (Fin 3))) (ball (0:ℂ) 1) := by
    intro x hx
    exact surfaceCartesianEquiv.injective (equal x hx 0 (mem_ball_self zero_lt_one))
  have onBoundary := constant.of_subset_closure continuousU continuousOn_const
    ball_subset_closedBall (by rw [closure_ball (0:ℂ) one_ne_zero])
  have boundary (θ : loopCircle) : (diskBoundary θ : ℂ)∈closedBall (0:ℂ) 1 :=
    sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _))
  apply different
  rw [← hα,← hβ,← value,← value]
  exact Subtype.ext ((onBoundary (boundary α)).trans (onBoundary (boundary β)).symm)

/-- Under the mean-convex collar hypotheses and fourth-order flatness of
`δ` at its maximum level, a Morrey disk of the conformal domain metric
spanning a smooth embedded loop in `{δ = 1}` exists, lies in `{δ = 1}`, is
Euclidean harmonic and conformal, has a nonempty open regular locus with
finitely many branch points in each compact interior region, and is
Euclidean Jacobi stable on every regular open patch. -/
theorem canonical_domain_barrier_morrey_stable
    (compact : IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin 3)))))
    (atMostOne : ∀ x,δ x≤1)
    (collar : ∀ x,0<δ x → δ x<1 → fderiv ℝ δ x≠0)
    (meanConvex : ∀ x,0<δ x → δ x<1 → ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 3),⟪w₁,w₂⟫=0 →
      ‖w₁‖=‖w₂‖ → fderiv ℝ δ x w₁=0 → fderiv ℝ δ x w₂=0 →
      fderiv ℝ (fderiv ℝ δ) x w₁ w₁+fderiv ℝ (fderiv ℝ δ) x w₂ w₂≤0)
    (flat : ∃ C ρ : ℝ,0<ρ ∧ ∀ x : EuclideanSpace ℝ (Fin 3),δ x=1 →
      ∀ w : EuclideanSpace ℝ (Fin 3),‖w‖≤ρ → 1-C*‖w‖^4≤δ (x+w))
    (γU : freeLoop U) (hγ : IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU)
    (onCore : ∀ θ,δ (γU θ)=1)
    (finite : (spanningDiskCompetitors (canonicalPositiveDomainMetric
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) hδ U hU) γU).Nonempty) :
    ∃ (q : C(closedDisk,U)) (Q : ℂ → U),
      IsMorreyDisk (canonicalPositiveDomainMetric
        (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) hδ U hU) γU q ∧
      SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q ∧
      (∀ z∈closedBall (0:ℂ) 1,δ (Q z)=1) ∧
      (∀ z∈ball (0:ℂ) 1,HarmonicAt (fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z ∧
        ⟪fderiv ℝ (fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z 1,
          fderiv ℝ (fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z I⟫=0 ∧
        ‖fderiv ℝ (fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z 1‖=
          ‖fderiv ℝ (fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z I‖) ∧
      (∀ Ω : Set ℂ,IsOpen Ω → Ω⊆ball (0:ℂ) 1 →
        (∀ z∈Ω,Function.Injective
          (fderiv ℝ (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z)) →
        ∀ v : ℝ × ℝ → ℝ,ContDiff ℝ ∞ v → HasCompactSupport v →
          tsupport (scalarComplexLift v)⊆Ω →
          0≤planarQuadraticEnergy (fun p => jacobiPotentialDensity
            (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3)))
              (planeComplex p)) v) ∧
      let X := surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))
      let Ω := {z∈ball (0:ℂ) 1 | Function.Injective (fderiv ℝ X z)}
      IsOpen Ω ∧ Ω.Nonempty ∧
      (∀ K : Set ℂ,IsCompact K → K⊆ball (0:ℂ) 1 →
        {z∈K | ¬Function.Injective (fderiv ℝ X z)}.Finite) ∧
      ∀ v : ℝ × ℝ → ℝ,ContDiff ℝ ∞ v → HasCompactSupport v →
        tsupport (scalarComplexLift v)⊆Ω →
        0≤planarQuadraticEnergy (fun p => jacobiPotentialDensity X (planeComplex p)) v := by
  obtain ⟨q,Q,hq,hQ,core,data⟩ := canonical_domain_barrier_morrey hδ U hU
    finrank_euclideanSpace_fin compact atMostOne collar meanConvex γU hγ onCore finite
  have patches : ∀ Ω : Set ℂ,IsOpen Ω → Ω⊆ball (0:ℂ) 1 →
      (∀ z∈Ω,Function.Injective
        (fderiv ℝ (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z)) →
      ∀ v : ℝ × ℝ → ℝ,ContDiff ℝ ∞ v → HasCompactSupport v →
        tsupport (scalarComplexLift v)⊆Ω →
        0≤planarQuadraticEnergy (fun p => jacobiPotentialDensity
          (surfaceCartesianEquiv ∘ fun w => (Q w : EuclideanSpace ℝ (Fin 3)))
            (planeComplex p)) v :=
    fun Ω openΩ insideΩ regular v smooth compactv support =>
      canonical_domain_morrey_regular_patch_stable hδ U hU flat hq hQ core
        (fun z hz => (data z hz).1) openΩ insideΩ regular smooth compactv support
  refine ⟨q,Q,hq,hQ,core,data,patches,?_⟩
  intro X Ω
  have coordinate (z : ℂ) (hz : z∈ball (0:ℂ) 1) :=
    euclidean_coordinate_data_of_harmonic_conformal (data z hz).1 (data z hz).2
  have varied := canonical_domain_morrey_coordinates_nonconstant hδ U hU hq hQ
    (smooth_embedded_open_loop_nonconstant hγ)
  have connected : IsConnected (ball (0:ℂ) 1) :=
    ⟨⟨0,mem_ball_self zero_lt_one⟩,(convex_ball (0:ℂ) 1).isPreconnected⟩
  have openNonempty := harmonic_conformal_regular_locus_open_nonempty isOpen_ball
    connected.isPreconnected (fun z hz => (coordinate z hz).1) (fun z hz => (coordinate z hz).2)
    varied
  refine ⟨openNonempty.1,openNonempty.2,fun K compactK inside =>
    harmonic_conformal_finite_branch_points isOpen_ball connected
      (fun z hz => (coordinate z hz).1) (fun z hz => (coordinate z hz).2) varied compactK inside,?_⟩
  intro v smooth compactv support
  exact patches Ω openNonempty.1 (fun _ h => h.1) (fun _ h => h.2) v smooth compactv support

end Domain

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.euclidean_coordinate_data_of_harmonic_conformal
#print axioms TwoAxisHelicoid.euclidean_almost_minimal_patch_stable
#print axioms TwoAxisHelicoid.smooth_embedded_open_loop_nonconstant
#print axioms TwoAxisHelicoid.canonical_domain_morrey_regular_patch_stable
#print axioms TwoAxisHelicoid.canonical_domain_morrey_coordinates_nonconstant
#print axioms TwoAxisHelicoid.canonical_domain_barrier_morrey_stable
