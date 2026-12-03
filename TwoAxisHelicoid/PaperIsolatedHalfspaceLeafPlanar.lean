import TwoAxisHelicoid.PaperActualIsolatedLeafRadialCompleteness
import TwoAxisHelicoid.PaperActualHalfspacePlaneCover
import TwoAxisHelicoid.PaperActualLeafCoverParameter
import TwoAxisHelicoid.PaperHalfspaceParameterGeometry
import TwoAxisHelicoid.PaperActualStableCoverDiskExcluded
import TwoAxisHelicoid.PaperHalfspaceEntireLiouville

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace Laplacian
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A genuine leaf whose induced metric divided by squared position is
complete is planar if it lies in an open halfspace through the origin and
satisfies the half-stability inequality. No restriction on its ambient
singular set is needed for this analytic assertion. -/
theorem BlowdownRegularAtlas.intrinsicLeaf_halfstable_open_halfspace_is_planar
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} 
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) {x:E3} (regular:x∈L\S)
    (T:E3→L[ℝ]ℝ) (unit:‖T‖≤1) (positive:∀ q:IntrinsicBlowdownLeaf A x,0<T q.position)
    {k:ℝ} (half:1/2≤k) :
    letI := A.intrinsicLeafTopology regular
    letI := A.intrinsicLeafChartedSpace regular
    letI := A.intrinsicLeaf_isManifold regular
    letI := A.intrinsicLeaf_hausdorff regular
    letI := (A.intrinsicLeaf_countability regular).1
    let g:=A.intrinsicLeafInducedMetric regular
    ∀ rad:SmoothRiemannianMetric 𝓘(ℝ,ℂ) (IntrinsicBlowdownLeaf A x),
      (∀ p v w,rad.inner p v w=(‖p.position‖^2)⁻¹*g.inner p v w) →
      DifferentialGeometry.RiemannianMetricComplete rad →
    (∀ u:IntrinsicBlowdownLeaf A x→ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ u → HasCompactSupport u →
      0 ≤ intrinsicJacobiEnergy g (fun p=>k*(-2*surfaceGaussianCurvature g p)) u) →
      ∃ d:ℝ,0<d ∧ A.leaf x⊆{p:E3|T p=d} := by
  let _ := A.intrinsicLeafTopology regular
  let _ := A.intrinsicLeafChartedSpace regular
  let _ := A.intrinsicLeaf_isManifold regular
  let _ := A.intrinsicLeaf_hausdorff regular
  let _ := (A.intrinsicLeaf_countability regular).1
  let _ := A.intrinsicLeaf_pathConnected regular
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  let Y:=IntrinsicBlowdownLeaf.cartesian A (x:=x)
  let g:=A.intrinsicLeafInducedMetric regular
  dsimp only
  intro rad form complete stable
  obtain ⟨F,onto,cover,loc⟩:=A.intrinsicLeaf_open_halfspace_plane_cover regular T unit positive rad complete form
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
    have flat:=halfspace_entire_cover_height_constant X (F ∘ e.symm) (onto.comp ontoE) T positive harm
    let p:IntrinsicBlowdownLeaf A x:=⟨x,A.mem_leaf_self x⟩
    exact ⟨T (X p),positive p,fun y hy=>flat ⟨y,hy⟩ p⟩
  · let D:=fullParameterDiffeomorph e src unitDiskOpen disk real
    let P:RiemannUnitDisk→IntrinsicBlowdownLeaf A x:=F ∘ D
    have cp:IsCoveringMap P:=cover.comp_homeomorph D.toHomeomorph
    have lp:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ P:=fun w=>IsLocalDiffeomorphAt.comp (K := 𝓘(ℝ,ℂ)) (P := IntrinsicBlowdownLeaf A x) (D.isLocalDiffeomorph w) (loc (D w))
    have away (p:IntrinsicBlowdownLeaf A x) : X p≠0:=by
      intro eq
      have h : 0<T (X p):=positive p
      rw [eq,map_zero] at h
      exact lt_irrefl _ h
    have zs:ContDiffOn ℝ ∞ Z unitDiskOpen:=by
      intro z hz
      apply ContDiffAt.contDiffWithinAt
      apply coordinateToEuclidean.contDiff.contDiffAt.comp z
      exact contDiffAt_pi.mpr (fun j=>(_root_.HarmonicAt.analyticAt ((spec z (disk ▸ hz)).1 j)).contDiffAt)
    have dom (z:ℂ) (hz:z∈unitDiskOpen):z∈e.target:=disk ▸ hz
    exact False.elim (actual_halfstable_surface_has_no_conformal_disk_cover X
      (A.intrinsicLeaf_position_immersion regular).1 away g rad complete (fun _ _ _=>rfl) form half stable
      P lp cp Z (fun w=>position_eq w) zs (fun z hz=>(geometry z (dom z hz)).1)
      (fun z hz=>(geometry z (dom z hz)).2.1) (fun z hz=>(geometry z (dom z hz)).2.2))

/-- A half-stable regular leaf of an actual blowdown with isolated singular
origin, contained in an open halfspace through the origin, lies in one
affine plane perpendicular to the defining linear functional. -/
theorem BlowdownRegularAtlas.isolated_halfstable_halfspace_leaf_planar
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) {x:E3} (regular:x∈L\S)
    (atOrigin:(0:E3)∈S) (isolated:S⊆{0})
    (bounded:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (T:E3→L[ℝ]ℝ) (unit:‖T‖≤1) (positive:∀ q:IntrinsicBlowdownLeaf A x,0<T q.position)
    {k:ℝ} (half:1/2≤k) :
    letI := A.intrinsicLeafTopology regular
    letI := A.intrinsicLeafChartedSpace regular
    letI := A.intrinsicLeaf_isManifold regular
    letI := A.intrinsicLeaf_hausdorff regular
    letI := (A.intrinsicLeaf_countability regular).1
    let g:=A.intrinsicLeafInducedMetric regular
    (∀ u:IntrinsicBlowdownLeaf A x→ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ u → HasCompactSupport u →
      0 ≤ intrinsicJacobiEnergy g (fun p=>k*(-2*surfaceGaussianCurvature g p)) u) →
      ∃ d:ℝ,0<d ∧ A.leaf x⊆{p:E3|T p=d} := by
  let _ := A.intrinsicLeafTopology regular
  let _ := A.intrinsicLeafChartedSpace regular
  let _ := A.intrinsicLeaf_isManifold regular
  let _ := A.intrinsicLeaf_hausdorff regular
  let _ := (A.intrinsicLeaf_countability regular).1
  dsimp only
  intro stable
  obtain ⟨rad,form,complete⟩:=A.isolated_intrinsicLeaf_radial_complete finer regular atOrigin isolated bounded hits outside
  exact A.intrinsicLeaf_halfstable_open_halfspace_is_planar regular T unit positive half rad form complete stable

end TwoAxisHelicoid.Paper
