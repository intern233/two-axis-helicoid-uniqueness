import TwoAxisHelicoid.PaperEveryCompletePositiveSecondaryLeafOfAMovingOriginalZoomWhoseOnlyPossibleSingularAccumulationIsItsOriginHasACompleteIntrinsicInverseSquaredRadiusMetric
import TwoAxisHelicoid.PaperOnEveryGenuineTranslatedSecondaryLeafTheActualRadiallyCompletePositiveHalfspaceGeometryProvidesARealPlaneCoverWithAHarmonicConformalEntirePlaneOrDiskParameter
import TwoAxisHelicoid.PaperEveryContinuousParameterOfAnActualIntrinsicSecondaryLeafFollowsItsTrueTranslatedOriginalDiskGermsAndTheirActualLocalCurvatureWindows
import TwoAxisHelicoid.PaperIsolatedHalfspaceLeafPlanar

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace MeasureTheory Laplacian
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A nonconstant-height leaf has an actual compact instability witness on its
conformal covering disk when its only possible singular accumulation is the origin.
The genuine material germs, including their curvature bounds, belong to the same zoom. -/
theorem SecondaryBlowdownAtlas.nonconstant_positive_leaf_with_single_singular_accumulation_has_a_negative_compact_test_on_one_actual_conformal_cover
    {s:PaperSurface}{centers:ℕ→s.carrier}{a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {S:Set E3}(A:SecondaryBlowdownAtlas s centers a l S (secondaryMaterialTrace s centers a l))
    {x:E3}(regular:x∈secondaryMaterialTrace s centers a l\S)
    (atOrigin:(0:E3)∈S)(isolated:closure (A.leaf x)∩S⊆{0})
    (bounded:∀z∉S,∃R>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,
      dist (coordinateToEuclidean (centeredCurvatureDilation s.position (centers i) (a i) p)) z<R →
      surfaceCurvatureScale (centeredCurvatureDilation s.position (centers i) (a i)) p≤B)
    (T:E3→L[ℝ]ℝ)(unit:‖T‖≤1)(positive:∀p∈A.leaf x,0<T p)
    (nonconstant:¬∃d:ℝ,∀p∈A.leaf x,T p=d) :
    ∃Z:ℂ→E3, RegularCenteredMaterialTrack centers a l Z unitDiskOpen ∧
      Z '' unitDiskOpen=A.leaf x ∧ ContDiffOn ℝ ∞ Z unitDiskOpen ∧
      (∀z∈unitDiskOpen,HarmonicAt Z z ∧
        (⟪fderiv ℝ Z z 1,fderiv ℝ Z z I⟫=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧
        Function.Injective (fderiv ℝ Z z)) ∧
      (∀z∈unitDiskOpen,(∀j,HarmonicAt (fun w=>(surfaceCartesianEquiv (Z w)) j) z) ∧
        ConformalCoordinateDerivatives (surfaceCartesianEquiv ∘ Z) z ∧ Function.Injective (fderiv ℝ (surfaceCartesianEquiv ∘ Z) z)) ∧
      ∃u:ℂ→ℝ,ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u⊆unitDiskOpen ∧
        (∫ z,planeGradientSq u z-jacobiPotentialDensity (surfaceCartesianEquiv ∘ Z) z*(u z)^2)<0:=by
  let _ := A.intrinsicLeafTopology regular
  let _ := A.intrinsicLeafChartedSpace regular
  let _ := A.intrinsicLeaf_isManifold regular
  let _ := A.intrinsicLeaf_hausdorff regular
  let _ := (A.intrinsicLeaf_countability regular).1
  let _ := A.intrinsicLeaf_pathConnected regular
  let X:=IntrinsicSecondaryLeaf.position (A:=A) (x:=x)
  let Y:=IntrinsicSecondaryLeaf.cartesian A (x:=x)
  let g:=A.intrinsicLeafInducedMetric regular
  obtain ⟨rad,form,complete⟩:=A.single_accumulation_intrinsicLeaf_radial_complete finer regular atOrigin isolated bounded
  have pos (p:IntrinsicSecondaryLeaf A x):0<T p.position:=positive _ p.mem_leaf
  obtain ⟨F,onto,cover,loc⟩:=A.intrinsicLeaf_open_halfspace_plane_cover regular T unit pos rad complete form
  obtain ⟨e,src,tar,real,spec⟩:=A.real_plane_cover_harmonic_parameter regular F loc
  let Z:=coordinateToEuclidean ∘ ((Y ∘ F) ∘ e.symm)
  have position_eq (z:ℂ):X (F (e.symm z))=Z z:=(surfaceEuclidean_toCartesian _).symm
  have geometry (z:ℂ) (hz:z∈e.target):HarmonicAt Z z ∧
      (⟪fderiv ℝ Z z 1,fderiv ℝ Z z I⟫=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Function.Injective (fderiv ℝ Z z) :=
    physical_geometry_of_harmonic_immersion_chart e spec hz
  rcases tar with entire|disk
  · have ontoE:Function.Surjective e.symm:=fun w=>⟨e w,e.left_inv (src ▸ mem_univ _)⟩
    have harm:∀ z,HarmonicAt (X ∘ (F ∘ e.symm)) z:=by
      have common:X ∘ (F ∘ e.symm)=Z:=funext position_eq
      rw [common]
      exact fun z=>(geometry z (entire ▸ mem_univ _)).1
    have flat:=halfspace_entire_cover_height_constant X (F ∘ e.symm) (onto.comp ontoE) T pos harm
    let p:IntrinsicSecondaryLeaf A x:=⟨x,A.mem_leaf_self x⟩
    exact False.elim (nonconstant ⟨T (X p),fun y hy=>flat ⟨y,hy⟩ p⟩)
  · let D:=fullParameterDiffeomorph e src unitDiskOpen disk real
    let P:RiemannUnitDisk→IntrinsicSecondaryLeaf A x:=F ∘ D
    have cp:IsCoveringMap P:=cover.comp_homeomorph D.toHomeomorph
    have lp:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ P:=fun w=>IsLocalDiffeomorphAt.comp (K := 𝓘(ℝ,ℂ)) (P := IntrinsicSecondaryLeaf A x) (D.isLocalDiffeomorph w) (loc (D w))
    have zs:ContDiffOn ℝ ∞ Z unitDiskOpen:=by
      intro z hz
      apply ContDiffAt.contDiffWithinAt
      apply coordinateToEuclidean.contDiff.contDiffAt.comp z
      exact contDiffAt_pi.mpr (fun j=>(_root_.HarmonicAt.analyticAt ((spec z (disk ▸ hz)).1 j)).contDiffAt)
    have dom (z:ℂ) (hz:z∈unitDiskOpen):z∈e.target:=disk ▸ hz
    have harm:=fun z hz=>(geometry z (dom z hz)).1
    have iso:=fun z hz=>(geometry z (dom z hz)).2.1
    have reg:=fun z hz=>(geometry z (dom z hz)).2.2
    have nz (z:ℂ) (_:z∈unitDiskOpen):Z z≠0:=by
      intro eq
      have h:=pos (F (e.symm z))
      change 0<T (X (F (e.symm z))) at h
      rw [position_eq,eq,map_zero] at h
      exact lt_irrefl _ h
    have cont (z:ℂ)(hz:z∈unitDiskOpen):ContinuousAt (F ∘ e.symm) z:=
      loc.contMDiff.continuous.continuousAt.comp (e.continuousAt_symm (dom z hz))
    have track:=A.continuous_leaf_parameter_follows_actual_centered_material regular bounded (F ∘ e.symm) unitDiskOpen cont
    have ident:(fun z=>(F (e.symm z)).position)=Z:=funext position_eq
    change RegularCenteredMaterialTrack centers a l (fun z=>(F (e.symm z)).position) unitDiskOpen at track
    rw [ident] at track
    have imageEq:Z '' unitDiskOpen=A.leaf x:=by
      apply Set.Subset.antisymm
      · rintro _ ⟨z,_,rfl⟩
        rw [←position_eq]
        exact (F (e.symm z)).mem_leaf
      · intro p hp
        obtain ⟨u,hu⟩:=onto ⟨p,hp⟩
        refine ⟨e u, show e u ∈ ball (0:ℂ) 1 by rw [←disk]; exact e.map_source (src ▸ mem_univ _),?_⟩
        rw [←position_eq,e.left_inv (src ▸ mem_univ _),hu]
    have cart:surfaceCartesianEquiv ∘ Z=(Y ∘ F) ∘ e.symm:=funext (fun v=>surfaceCartesianEquiv.apply_symm_apply _)
    refine ⟨Z,track,imageEq,zs,fun z hz=>geometry z (dom z hz),?_,?_⟩
    · intro z hz
      change (∀j,HarmonicAt (fun w=>(surfaceCartesianEquiv ∘ Z) w j) z) ∧ _
      rw [cart]
      exact spec z (dom z hz)
    let _ : PreconnectedSpace RiemannUnitDisk:=Subtype.preconnectedSpace (convex_ball (0:ℂ) 1).isPreconnected
    let k:=localPullMetric rad P lp
    obtain ⟨_,Rform⟩:=covering_disk_physical_metric_identities X (A.intrinsicLeaf_position_immersion regular).1 g rad (fun _ _ _=>rfl) form P lp Z (fun q=>position_eq q) zs reg iso
    have full:=riemannian_covering_pullback_complete rad complete lp cp
    let h:=fun z:ℂ=>‖Z z‖/‖fderiv ℝ Z z 1‖
    have H (z:ℂ) (hz:z∈unitDiskOpen):AnalyticAt ℝ h z ∧ 0<h z:=harmonic_disk_reciprocal_density_analytic unitDiskOpen.isOpen harm iso reg nz hz
    obtain ⟨v,sv,cv,supp,neg⟩:=fcs_negative_test_on_canonical_disk k full H Rform
    obtain ⟨cj,cl⟩:=harmonic_disk_radial_potentials_continuous zs harm iso reg nz
    have bound (z:ℂ)(hz:z∈unitDiskOpen): -(1*jacobiPotentialDensity (surfaceCartesianEquiv ∘ Z) z)≤(Δ (fun w=>Real.log (h w))) z:=
      reciprocal_radius_disk_potential_dominates zs harm iso reg nz (by norm_num : (1:ℝ)/2≤1) ⟨z,hz⟩
    by_contra! all
    have stable (u:ℂ→ℝ)(su:ContDiff ℝ ∞ u)(cu:HasCompactSupport u)(ss:tsupport u⊆unitDiskOpen):
        0≤∫ z,planeGradientSq u z-(1*jacobiPotentialDensity (surfaceCartesianEquiv ∘ Z) z)*(u z)^2:=by
      simpa only [one_mul] using all u su cu ss
    exact neg.not_ge (fcs_transfer_smaller_potential_of_complex_tests unitDiskOpen.isOpen (continuousOn_const.mul cj) cl bound stable sv cv supp)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SecondaryBlowdownAtlas.nonconstant_positive_leaf_with_single_singular_accumulation_has_a_negative_compact_test_on_one_actual_conformal_cover
