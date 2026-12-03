import TwoAxisHelicoid.PaperCoverPhysicalInducedMetric
import TwoAxisHelicoid.PaperInducedCompleteHalfstableDisk
import TwoAxisHelicoid.PaperPlaneStabilityInProductCoordinates
import TwoAxisHelicoid.PaperActualCompleteStableLeafCurvature
import TwoAxisHelicoid.PaperActualLeafCoverParameter
import TwoAxisHelicoid.PaperHalfspaceParameterGeometry

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace Matrix MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

private local instance (U:TopologicalSpace.Opens ℂ) : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
private local instance (U:TopologicalSpace.Opens ℂ) : SigmaCompactSpace U := by infer_instance

/-- Every intrinsically complete half-stable actual blowdown leaf lies
in one affine plane. Completeness refers to the actual first fundamental
form. Neither the origin nor a containing halfspace enters the conclusion. -/
theorem BlowdownRegularAtlas.complete_halfstable_intrinsicLeaf_planar
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L\S) {c:ℝ} (half:1/2≤c) :
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    letI:=A.intrinsicLeaf_isManifold reg
    letI:=A.intrinsicLeaf_hausdorff reg
    letI:=(A.intrinsicLeaf_countability reg).1
    let g:=A.intrinsicLeafInducedMetric reg
    DifferentialGeometry.RiemannianMetricComplete g →
    (∀ f:IntrinsicBlowdownLeaf A x→ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g (fun p=>c*(-2*surfaceGaussianCurvature g p)) f) →
    ∃ (N:Fin 3→ℝ) (b:ℝ),N ⬝ᵥ N=1 ∧ ∀ y∈A.leaf x,N ⬝ᵥ WithLp.ofLp y=b := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_hausdorff reg
  let _:=(A.intrinsicLeaf_countability reg).1
  let _:=A.intrinsicLeaf_pathConnected reg
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  let Y:=IntrinsicBlowdownLeaf.cartesian A (x:=x)
  let g:=A.intrinsicLeafInducedMetric reg
  dsimp only
  intro complete stable
  let p0:IntrinsicBlowdownLeaf A x:=⟨x,A.mem_leaf_self x⟩
  let F:=framedExpMap g p0
  obtain ⟨cov,loc⟩:=complete_nonpositive_leaf_plane_cover g complete p0 (A.intrinsicLeaf_sectional_nonpositive reg)
  obtain ⟨e,src,tar,real,spec⟩:=A.real_plane_cover_harmonic_parameter reg F loc
  let W:ℂ→Fin 3→ℝ:=(Y ∘ F) ∘ e.symm
  let Z:=coordinateToEuclidean ∘ W
  have geom (z:ℂ) (hz:z∈e.target):HarmonicAt Z z ∧
      (⟪fderiv ℝ Z z 1,fderiv ℝ Z z I⟫=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Function.Injective (fderiv ℝ Z z) :=
    physical_geometry_of_harmonic_immersion_chart e spec hz
  have sm (z:ℂ) (hz:z∈e.target):ContDiffAt ℝ ∞ Z z:=
    coordinateToEuclidean.contDiff.contDiffAt.comp z
      (contDiffAt_pi.mpr (fun j=>(_root_.HarmonicAt.analyticAt ((spec z hz).1 j)).contDiffAt))
  have onOpen (U:TopologicalSpace.Opens ℂ) (tar:e.target=(U:Set ℂ)) :
      let smU:ContDiffOn ℝ ∞ Z U:=fun z hz=>(sm z (tar ▸ hz)).contDiffWithinAt
      let regU:∀ z∈U,Function.Injective (fderiv ℝ Z z):=fun z hz=>(geom z (tar ▸ hz)).2.2
      let K:=euclideanChartMetric U Z smU regU
      DifferentialGeometry.RiemannianMetricComplete K ∧
      ∀ f:U→ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
        0 ≤ intrinsicJacobiEnergy K (fun p=>c*(-2*surfaceGaussianCurvature K p)) f := by
    let D:=fullParameterDiffeomorph e src U tar real
    let P:U→IntrinsicBlowdownLeaf A x:=F ∘ D
    have cp:IsCoveringMap P:=cov.comp_homeomorph D.toHomeomorph
    have lp:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ P:=fun w=>IsLocalDiffeomorphAt.comp (K:=𝓘(ℝ,ℂ)) (P:=IntrinsicBlowdownLeaf A x) (D.isLocalDiffeomorph w) (loc (D w))
    let smU:ContDiffOn ℝ ∞ Z U:=fun z hz=>(sm z (tar ▸ hz)).contDiffWithinAt
    let regU:∀ z∈U,Function.Injective (fderiv ℝ Z z):=fun z hz=>(geom z (tar ▸ hz)).2.2
    let K:=euclideanChartMetric U Z smU regU
    have eq:localPullMetric g P lp=K:=covering_open_physical_induced_metric U X
      (A.intrinsicLeaf_position_immersion reg).1 g (fun _ _ _=>rfl) P lp Z
      (fun _=>(surfaceEuclidean_toCartesian _).symm) smU regU
    constructor
    · let _ : PreconnectedSpace U:=D.toHomeomorph.symm.surjective.denseRange.preconnectedSpace D.toHomeomorph.symm.continuous
      exact (congrArg (fun k=>DifferentialGeometry.RiemannianMetricComplete k) eq).mp
        (riemannian_covering_pullback_complete g complete lp cp)
    · exact covering_open_physical_induced_stability U g P lp K eq c stable
  rcases tar with entire|disk
  · let U:TopologicalSpace.Opens ℂ:=⊤
    have sz:ContDiffOn ℝ ∞ Z U:=fun z _=>(sm z (entire ▸ mem_univ _)).contDiffWithinAt
    have geo (z:ℂ):=geom z (entire ▸ mem_univ _)
    have sk:=(onOpen U entire).2
    have eq:surfaceCartesianEquiv ∘ Z=W:=funext fun z=>surfaceCartesian_toEuclidean _
    have pl:∀ f:ℂ→ℝ,ContDiff ℝ ∞ f → HasCompactSupport f → 0≤∫ z,planeGradientSq f z-c*jacobiPotentialDensity W z*(f z)^2:=by
      intro f sf cf
      rw [←eq]
      exact weighted_intrinsic_stability_plane_test U c sz (fun z _=>(geo z).1) (fun z _=>(geo z).2.1)
        (fun z _=>(geo z).2.2) sk sf cf (subset_univ _)
    have specAll (z:ℂ):=spec z (entire ▸ mem_univ _)
    have flat:=weighted_stable_entire_harmonic_immersion_planar (fun z=>(specAll z).1)
      (fun z=>(specAll z).2.1) (fun z=>(specAll z).2.2) (show 0<c by linarith)
      (product_plane_stability_of_complex_tests (V:=fun z=>c*jacobiPotentialDensity W z) pl)
    let N:=harmonicChartNormal W 0
    refine ⟨N,N ⬝ᵥ W 0,flat.1,?_⟩
    intro y hy
    obtain ⟨γ⟩:=PathConnectedSpace.joined (F 0) (⟨y,hy⟩:IntrinsicBlowdownLeaf A x)
    obtain ⟨η,lifts,_⟩:=cov.exists_path_lifts γ.toContinuousMap 0 γ.source
    let z:=η 1
    have hz:F z=⟨y,hy⟩:=(congrFun lifts 1).trans γ.target
    have h:=flat.2.2 (e z)
    have same:W (e z)=WithLp.ofLp y:=by
      change Y (F (e.symm (e z)))=_
      rw [e.left_inv (src ▸ mem_univ _),hz]
      rfl
    change N ⬝ᵥ (W (e z)-W 0)=0 at h
    rwa [same,dotProduct_sub,sub_eq_zero] at h
  · obtain ⟨cd,sd⟩:=onOpen unitDiskOpen disk
    exact False.elim (induced_halfstable_complete_disk_impossible
      (fun z hz=>(sm z (disk ▸ hz)).contDiffWithinAt) (fun z hz=>(geom z (disk ▸ hz)).1)
      (fun z hz=>(geom z (disk ▸ hz)).2.1) (fun z hz=>(geom z (disk ▸ hz)).2.2) half cd sd)

end TwoAxisHelicoid.Paper
