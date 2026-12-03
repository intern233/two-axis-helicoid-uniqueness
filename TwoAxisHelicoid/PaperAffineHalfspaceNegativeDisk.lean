import TwoAxisHelicoid.PaperIsolatedHalfspaceLeafPlanar
import TwoAxisHelicoid.PaperLeafAffineHalfspacePlaneCover
import TwoAxisHelicoid.PaperCenterUniformizedDomain
import TwoAxisHelicoid.PaperRadialCoverNegativeJacobiTest

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace MeasureTheory Laplacian
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A radial-complete actual leaf in an open affine halfspace is either already planar or, around any specified physical marking, possesses a full genuine harmonic disk cover with a negative compactly supported Jacobi test. -/
theorem BlowdownRegularAtlas.centered_radial_complete_affine_halfspace_flat_or_negative_parameter
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L\S)
    (T:E3→L[ℝ]ℝ) (o:E3) (unit:‖T‖≤1) (positive:∀ q:IntrinsicBlowdownLeaf A x,0<T (q.position-o))
    (p:IntrinsicBlowdownLeaf A x) :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := A.intrinsicLeaf_isManifold reg
    letI := A.intrinsicLeaf_hausdorff reg
    letI := (A.intrinsicLeaf_countability reg).1
    let g:=A.intrinsicLeafInducedMetric reg
    ∀ rad:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (IntrinsicBlowdownLeaf A x),
      (∀ q v w,rad.inner q v w=(‖q.position-o‖^2)⁻¹*g.inner q v w) →
      DifferentialGeometry.RiemannianMetricComplete rad →
      (∃ d:ℝ,0<d ∧ A.leaf x⊆{q:E3|T (q-o)=d}) ∨
      ∃ F:ℂ→IntrinsicBlowdownLeaf A x,F 0=p ∧ (∀ z∈unitDiskOpen,ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F z) ∧
        let Y:=IntrinsicBlowdownLeaf.cartesian A ∘ F
        (∀ z∈unitDiskOpen,(∀ j,HarmonicAt (fun w=>Y w j) z) ∧ ConformalCoordinateDerivatives Y z ∧ Injective (fderiv ℝ Y z)) ∧
        ∃ φ:ℂ→ℝ,ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ⊆unitDiskOpen ∧
          (∫ z,planeGradientSq φ z-jacobiPotentialDensity Y z*(φ z)^2)<0 := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := A.intrinsicLeaf_isManifold reg
  let _ := A.intrinsicLeaf_hausdorff reg
  let _ := (A.intrinsicLeaf_countability reg).1
  let _ := A.intrinsicLeaf_pathConnected reg
  dsimp only
  intro rad form complete
  let X:=fun q:IntrinsicBlowdownLeaf A x=>q.position-o
  obtain ⟨sX,actual⟩:=A.translated_position_induces_leaf_metric reg o
  let Y:=IntrinsicBlowdownLeaf.cartesian A (x:=x)
  let g:=A.intrinsicLeafInducedMetric reg
  obtain ⟨F,onto,cover,loc⟩:=A.intrinsicLeaf_affine_open_halfspace_plane_cover reg T o unit positive rad complete form
  obtain ⟨e0,src0,tar0,real0,spec0⟩:=A.real_plane_cover_harmonic_parameter reg F loc
  obtain ⟨lift,point⟩:=onto p
  obtain ⟨e,src,tar',center,real,spec⟩:=recenter_actual_full_harmonic_chart e0 src0 tar0 real0 spec0 lift
  have tar:e.target=univ ∨ e.target=ball (0:ℂ) 1:=tar' ▸ tar0
  let Z₀:=coordinateToEuclidean ∘ ((Y ∘ F) ∘ e.symm)
  let Z:=fun w=>Z₀ w-o
  have position_eq (z:ℂ):X (F (e.symm z))=Z z:=congrArg (fun v:E3=>v-o) (surfaceEuclidean_toCartesian _).symm
  have geometry (z:ℂ) (hz:z∈e.target):HarmonicAt Z z ∧
      (⟪fderiv ℝ Z z 1,fderiv ℝ Z z I⟫=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Function.Injective (fderiv ℝ Z z) := by
    have orig:=physical_geometry_of_harmonic_immersion_chart e spec hz
    exact ⟨orig.1.sub (harmonicAt_const o),by simpa only [Z,fderiv_sub_const] using orig.2⟩
  rcases tar with entire|disk
  · left
    have ontoE:Function.Surjective e.symm:=fun w=>⟨e w,e.left_inv (src ▸ mem_univ _)⟩
    have harm:∀ z,HarmonicAt (X ∘ (F ∘ e.symm)) z:=by
      have common:X ∘ (F ∘ e.symm)=Z:=funext position_eq
      rw [common]
      exact fun z=>(geometry z (entire ▸ mem_univ _)).1
    have flat:=halfspace_entire_cover_height_constant X (F ∘ e.symm) (onto.comp ontoE) T positive harm
    exact ⟨T (X p),positive p,fun y hy=>flat ⟨y,hy⟩ p⟩
  · right
    let D:=fullParameterDiffeomorph e src unitDiskOpen disk real
    let P:RiemannUnitDisk→IntrinsicBlowdownLeaf A x:=F ∘ D
    have cp:IsCoveringMap P:=cover.comp_homeomorph D.toHomeomorph
    have lp:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ P:=fun w=>IsLocalDiffeomorphAt.comp (K:=𝓘(ℝ,ℂ)) (P:=IntrinsicBlowdownLeaf A x) (D.isLocalDiffeomorph w) (loc (D w))
    have away (q:IntrinsicBlowdownLeaf A x):X q≠0:=by
      intro h
      have hp:0<T (X q):=positive q
      rw [h,map_zero] at hp
      exact lt_irrefl _ hp
    have dom (z:ℂ) (hz:z∈unitDiskOpen):z∈e.target:=disk ▸ hz
    have zs:ContDiffOn ℝ ∞ Z unitDiskOpen:=by
      intro z hz
      apply ContDiffAt.contDiffWithinAt
      apply ContDiffAt.sub _ contDiffAt_const
      apply coordinateToEuclidean.contDiff.contDiffAt.comp z
      exact contDiffAt_pi.mpr fun j=>(_root_.HarmonicAt.analyticAt ((spec z (dom z hz)).1 j)).contDiffAt
    obtain ⟨φ,sφ,cφ,iφ,neg⟩:=actual_complete_radial_disk_cover_has_unstable_test X
      sX away g rad complete actual form
      (c:=1) (by norm_num) P lp cp Z (fun w=>position_eq w) zs
      (fun z hz=>(geometry z (dom z hz)).1) (fun z hz=>(geometry z (dom z hz)).2.1) (fun z hz=>(geometry z (dom z hz)).2.2)
    refine ⟨F ∘ e.symm,?_,?_,fun z hz=>spec z (dom z hz),φ,sφ,cφ,iφ,?_⟩
    · change F (e.symm 0)=p
      rw [←center,e.left_inv (src ▸ mem_univ _),point]
    · intro z hz
      exact (loc.contMDiff (e.symm z)).comp z ((contMDiffOn_symm_of_mem_maximalAtlas real).contMDiffAt (e.open_target.mem_nhds (dom z hz)))
    · let W:=Y ∘ (F ∘ e.symm)
      have same:surfaceCartesianEquiv ∘ Z=fun z=>W z-surfaceCartesianEquiv o:=by
        funext z
        unfold Z
        change surfaceCartesianEquiv (Z₀ z-o)=W z-surfaceCartesianEquiv o
        rw [map_sub]
        rfl
      have unchanged:jacobiPotentialDensity (surfaceCartesianEquiv ∘ Z)=jacobiPotentialDensity W:=by
        rw [same]
        exact (normal_and_jacobi_density_invariant_under_translation W (surfaceCartesianEquiv o)).2
      simpa only [one_mul,unchanged] using neg

end TwoAxisHelicoid.Paper
