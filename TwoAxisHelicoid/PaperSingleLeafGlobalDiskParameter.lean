import TwoAxisHelicoid.PaperActualIsolatedLeafRadialCompleteness
import TwoAxisHelicoid.PaperIsolatedHalfspaceLeafPlanar
import TwoAxisHelicoid.PaperSimplyConnectedCoverEquivalence

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology Matrix InnerProductSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A simply connected leaf, strictly on one side of a plane through an isolated
singularity which it accumulates upon, has a single global conformal harmonic
unit-disk parameter. Its position is the original leaf position. -/
theorem BlowdownRegularAtlas.simply_connected_one_sided_leaf_has_global_disk_parameter
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) {x:E3} (regular:x∈L\S)
    (atOrigin:(0:E3)∈S) (isolated:S⊆{0})
    (bounded:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (T:E3→L[ℝ]ℝ) (unit:‖T‖≤1) (positive:∀ q:IntrinsicBlowdownLeaf A x,0<T q.position)
    (contact:(0:E3)∈closure (A.leaf x)) :
    letI := A.intrinsicLeafTopology regular
    SimplyConnectedSpace (IntrinsicBlowdownLeaf A x) →
    ∃ (h:RiemannUnitDisk ≃ₜ IntrinsicBlowdownLeaf A x) (Z:ℂ→E3),
      (∀ w, (h w).position = Z (w:ℂ)) ∧
      ∀ z∈ball (0:ℂ) 1, HarmonicAt Z z ∧
        (⟪fderiv ℝ Z z 1,fderiv ℝ Z z I⟫_ℝ=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧
        Function.Injective (fderiv ℝ Z z) := by
  let _ := A.intrinsicLeafTopology regular
  let _ := A.intrinsicLeafChartedSpace regular
  let _ := A.intrinsicLeaf_isManifold regular
  let _ := A.intrinsicLeaf_hausdorff regular
  let _ := (A.intrinsicLeaf_countability regular).1
  intro sc
  let _:SimplyConnectedSpace (IntrinsicBlowdownLeaf A x) := sc
  let _ : LocallyPathConnectedSpace (IntrinsicBlowdownLeaf A x) := ChartedSpace.locallyPathConnectedSpace ℂ _
  let X := IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  let Y := IntrinsicBlowdownLeaf.cartesian A (x:=x)
  obtain ⟨rad,form,complete⟩ := A.isolated_intrinsicLeaf_radial_complete finer regular atOrigin isolated bounded hits outside
  obtain ⟨F,onto,cover,loc⟩ := A.intrinsicLeaf_open_halfspace_plane_cover regular T unit positive rad complete form
  obtain ⟨home,he⟩ := connected_cover_homeomorph_of_simply_connected F cover 0
  obtain ⟨e,src,tar,real,spec⟩ := A.real_plane_cover_harmonic_parameter regular F loc
  let Z:=coordinateToEuclidean ∘ ((Y ∘ F) ∘ e.symm)
  have posEq (z:ℂ): X (F (e.symm z))=Z z := (surfaceEuclidean_toCartesian _).symm
  have geo (z:ℂ) (hz:z∈e.target) : HarmonicAt Z z ∧
      (⟪fderiv ℝ Z z 1,fderiv ℝ Z z I⟫_ℝ=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧
      Function.Injective (fderiv ℝ Z z) := physical_geometry_of_harmonic_immersion_chart e spec hz
  rcases tar with entire|disk
  · have ontoE:Function.Surjective e.symm := fun w => ⟨e w,e.left_inv (src ▸ mem_univ _)⟩
    have harm:∀ z,HarmonicAt (X ∘ (F ∘ e.symm)) z := by
      rw [show X ∘ (F ∘ e.symm)=Z from funext posEq]
      exact fun z=>(geo z (entire ▸ mem_univ _)).1
    have flat:=halfspace_entire_cover_height_constant X (F ∘ e.symm) (onto.comp ontoE) T positive harm
    let p : IntrinsicBlowdownLeaf A x := ⟨x,A.mem_leaf_self x⟩
    have incl : A.leaf x ⊆ {v | T v = T (X p)} := fun y hy => flat ⟨y,hy⟩ p
    have zero := closure_minimal incl (isClosed_eq T.continuous continuous_const) contact
    have eq : (0:ℝ) = T (X p) := (T.map_zero).symm.trans zero
    exact False.elim ((positive p).ne' eq.symm)
  · let D:=fullParameterDiffeomorph e src unitDiskOpen disk real
    let h := D.toHomeomorph.trans home
    refine ⟨h,Z,?_,fun z hz=>geo z (disk ▸ hz)⟩
    intro w
    change X (home (D w))=Z (w:ℂ)
    rw [he]
    exact posEq w

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.simply_connected_one_sided_leaf_has_global_disk_parameter
