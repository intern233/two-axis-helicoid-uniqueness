import TwoAxisHelicoid.PaperEveryNonconstantLeafInARegularOpenSlabOfAnArbitraryUnmarkedOriginalBlowdownHasAGenuineGlobalHarmonicConformalUnitDiskCover
import TwoAxisHelicoid.PaperEveryCanonicalCoverOfAGenuineMinimalSurfaceInAnOpenSlabWithUniformIntrinsicDiskBarriersAwayFromTwoFacePuncturesHasACompactNegativeJacobiTest

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology InnerProductSpace MeasureTheory Laplacian
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The actual harmonic covering disk of a nonconstant primary leaf between two
regular face heights admits a negative compact Jacobi variation if there is
only one possible finite curvature boundary point on each face. -/
theorem BlowdownRegularAtlas.every_nonconstant_regular_slab_leaf_with_one_boundary_pole_on_each_face_has_a_true_covering_disk_with_negative_compact_jacobi_variation
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop){S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L){x:E3}(reg:x∈L\S)
    (bounded:∀z∉S,∃V∈𝓝 z,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀z∈L,∀V∈𝓝 z,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀z∉L,∃V∈𝓝 z,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (n:E3)(un:‖n‖=1)(lo hi:ℝ)(inside:∀y∈A.leaf x,inner ℝ n y∈Ioo lo hi)
    (gap:∀y:E3,inner ℝ n y∈Ioo lo hi → y∉S)
    (nonconstant:¬∃d:ℝ,∀z∈A.leaf x,inner ℝ n z=d)
    (p q:E3)(lower:⟪p,n⟫=lo)(upper:⟪q,n⟫=hi)(boundary:closure (A.leaf x)∩S⊆{p,q}):
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    letI:=A.intrinsicLeaf_isManifold reg
    ∃(P:RiemannUnitDisk→IntrinsicBlowdownLeaf A x)(Z:ℂ→E3),
      IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ P ∧ IsCoveringMap P ∧
      (∀u:RiemannUnitDisk,(P u).position=Z u) ∧ Z '' unitDiskOpen=A.leaf x ∧
      ContDiffOn ℝ ∞ Z unitDiskOpen ∧
      (∀z∈unitDiskOpen,HarmonicAt Z z ∧ (⟪fderiv ℝ Z z 1,fderiv ℝ Z z I⟫=0 ∧
        ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Injective (fderiv ℝ Z z)) ∧
      ∃u:ℂ→ℝ,ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u⊆unitDiskOpen ∧
        (∫ z,planeGradientSq u z-jacobiPotentialDensity (surfaceCartesianEquiv ∘ Z) z*(u z)^2)<0:=by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:=A.intrinsicLeaf_hausdorff reg
  let _:=(A.intrinsicLeaf_countability reg).1
  let _:=A.intrinsicLeaf_pathConnected reg
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  let g:=A.intrinsicLeafInducedMetric reg
  obtain ⟨P,loc,cover,Z,U,_,_,img,smooth,phys,_,agrees⟩:=A.every_nonconstant_height_leaf_in_a_regular_slab_of_an_actual_original_blowdown_has_a_genuine_material_harmonic_conformal_unit_disk_cover finer reg bounded hits outside n un lo hi inside gap nonconstant
  have slab(y:IntrinsicBlowdownLeaf A x):⟪X y-p,n⟫∈Ioo 0 (hi-lo):=by
    obtain ⟨low,high⟩:=inside y.position y.mem_leaf
    rw [inner_sub_left,lower,real_inner_comm n (X y)]
    change lo<⟪n,X y⟫ at low
    change ⟪n,X y⟫<hi at high
    constructor <;> linarith
  have width:hi-lo=⟪q-p,n⟫:=by rw [inner_sub_left,upper,lower]
  have wp:0<hi-lo:=sub_pos.mpr (lt_trans (inside x (A.mem_leaf_self x)).1 (inside x (A.mem_leaf_self x)).2)
  have charts:=A.uniform_physical_barriers_outside_the_own_singular_boundary finer reg bounded hits outside boundary
  exact ⟨P,Z,loc,cover,agrees,img,smooth,phys,
    every_regular_two_face_immersed_minimal_slab_leaf_with_a_genuine_harmonic_unit_disk_cover_has_a_negative_compact_physical_jacobi_test
      X (A.intrinsicLeaf_position_immersion reg).1 g (fun _ _ _=>rfl) p q n un (hi-lo) width wp slab
      (fun z hz pn qn=>charts z hz (by simp [pn,qn])) P loc cover Z agrees smooth phys⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.every_nonconstant_regular_slab_leaf_with_one_boundary_pole_on_each_face_has_a_true_covering_disk_with_negative_compact_jacobi_variation
