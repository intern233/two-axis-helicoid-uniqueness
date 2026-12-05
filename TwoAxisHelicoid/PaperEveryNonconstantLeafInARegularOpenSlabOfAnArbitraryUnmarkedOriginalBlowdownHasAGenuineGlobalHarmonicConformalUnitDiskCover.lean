import TwoAxisHelicoid.PaperEveryRegularOpenSlabLeafInAnArbitraryOriginalSurfaceBlowdownHasAGeodesicPlaneCoverForTheCompleteNormalizedHeightMetric
import TwoAxisHelicoid.PaperIsolatedHalfspaceLeafPlanar
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace MeasureTheory Laplacian
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Every nonconstant regular slab leaf admits a genuine global harmonic
conformal covering from the unit disk. It can accumulate at both true
singular faces, with arbitrary material multiplicity. -/
theorem BlowdownRegularAtlas.every_nonconstant_height_leaf_in_a_regular_slab_of_an_actual_original_blowdown_has_a_genuine_material_harmonic_conformal_unit_disk_cover
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop){S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L){x:E3}(reg:x∈L\S)
    (bounded:∀z∉S,∃V∈𝓝 z,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀z∈L,∀V∈𝓝 z,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀z∉L,∃V∈𝓝 z,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (n:E3)(un:‖n‖=1)(lo hi:ℝ)(inside:∀y∈A.leaf x,inner ℝ n y∈Ioo lo hi)
    (gap:∀y:E3,inner ℝ n y∈Ioo lo hi → y∉S)
    (nonconstant:¬∃d:ℝ,∀z∈A.leaf x,inner ℝ n z=d):
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    letI:=A.intrinsicLeaf_isManifold reg
    letI:=A.intrinsicLeaf_hausdorff reg
    letI:=(A.intrinsicLeaf_countability reg).1
    ∃P:RiemannUnitDisk→IntrinsicBlowdownLeaf A x,IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ P ∧ IsCoveringMap P ∧
    ∃(Z:ℂ→E3)(U:ℂ→IntrinsicBlowdownLeaf A x), (∀z∈unitDiskOpen,ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ U z) ∧ (∀z:ℂ,(U z).position=Z z) ∧
      Z '' unitDiskOpen=A.leaf x ∧ ContDiffOn ℝ ∞ Z unitDiskOpen ∧
      (∀z∈unitDiskOpen,HarmonicAt Z z ∧
        (⟪fderiv ℝ Z z 1,fderiv ℝ Z z I⟫=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧
        Function.Injective (fderiv ℝ Z z)) ∧
      (∀z∈unitDiskOpen,(∀j,HarmonicAt (fun w=>(surfaceCartesianEquiv (Z w)) j) z) ∧
        ConformalCoordinateDerivatives (surfaceCartesianEquiv ∘ Z) z ∧ Function.Injective (fderiv ℝ (surfaceCartesianEquiv ∘ Z) z)) ∧
      ∀q:RiemannUnitDisk,(P q).position=Z q:=by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_hausdorff reg
  let _:=(A.intrinsicLeaf_countability reg).1
  let _:=A.intrinsicLeaf_pathConnected reg
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  let Y:=IntrinsicBlowdownLeaf.cartesian A (x:=x)
  let T:=innerSL ℝ n
  obtain ⟨F,onto,cover,loc⟩:=A.every_true_leaf_in_any_regular_open_height_slab_has_a_smooth_local_diffeomorphic_geodesic_plane_cover finer reg bounded hits outside n un lo hi inside gap
  obtain ⟨e,src,tar,real,spec⟩:=A.real_plane_cover_harmonic_parameter reg F loc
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
    let h:=fun z:ℂ=>T (X (F (e.symm z)))-lo
    have hh(z:ℂ):HarmonicAt h z:=((harm z).comp_CLM T).sub (harmonicAt_const lo)
    have pos(z:ℂ):0≤h z:=(sub_pos.mpr (inside _ (F (e.symm z)).mem_leaf).1).le
    apply False.elim
    apply nonconstant
    refine ⟨T (X (F (e.symm 0))),?_⟩
    intro y hy
    obtain ⟨v,ev⟩:=(onto.comp ontoE) (⟨y,hy⟩:IntrinsicBlowdownLeaf A x)
    have eq:=nonnegative_entire_harmonic_constant hh pos v 0
    change F (e.symm v)=_ at ev
    dsimp only [h] at eq
    rw [ev] at eq
    change T y=T (X (F (e.symm 0)))
    change T y-lo=T (X (F (e.symm 0)))-lo at eq
    linarith only [eq]
  · let D:=fullParameterDiffeomorph e src unitDiskOpen disk real
    let P:RiemannUnitDisk→IntrinsicBlowdownLeaf A x:=F ∘ D
    have cp:IsCoveringMap P:=cover.comp_homeomorph D.toHomeomorph
    have lp:IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ P:=fun w=>IsLocalDiffeomorphAt.comp (K := 𝓘(ℝ,ℂ)) (P := IntrinsicBlowdownLeaf A x) (D.isLocalDiffeomorph w) (loc (D w))
    have zs:ContDiffOn ℝ ∞ Z unitDiskOpen:=by
      intro z hz
      apply ContDiffAt.contDiffWithinAt
      apply coordinateToEuclidean.contDiff.contDiffAt.comp z
      exact contDiffAt_pi.mpr (fun j=>(_root_.HarmonicAt.analyticAt ((spec z (disk ▸ hz)).1 j)).contDiffAt)
    have dom (z:ℂ) (hz:z∈unitDiskOpen):z∈e.target:=disk ▸ hz
    have smoothU(z:ℂ)(hz:z∈unitDiskOpen):ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (F ∘ e.symm) z:=
      (loc.contMDiff (e.symm z)).comp z ((contMDiffOn_symm_of_mem_maximalAtlas real).contMDiffAt (e.open_target.mem_nhds (dom z hz)))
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
    refine ⟨P,lp,cp,Z,F ∘ e.symm,smoothU,position_eq,imageEq,zs,fun z hz=>geometry z (dom z hz),?_,fun q=>position_eq q⟩
    · intro z hz
      change (∀j,HarmonicAt (fun w=>(surfaceCartesianEquiv ∘ Z) w j) z) ∧ _
      rw [cart]
      exact spec z (dom z hz)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.every_nonconstant_height_leaf_in_a_regular_slab_of_an_actual_original_blowdown_has_a_genuine_material_harmonic_conformal_unit_disk_cover
