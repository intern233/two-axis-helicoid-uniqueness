import TwoAxisHelicoid.PaperHyperbolicPlaneChartForSimplyConnectedHeightGaps
import TwoAxisHelicoid.PaperSingleLeafGlobalDiskParameter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Filter Metric Topology Matrix InnerProductSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A positive, nonconstant physical height on a simply connected real
blowdown leaf gives one global conformal harmonic disk parameter,
regardless of the location or size of the singular set. -/
theorem BlowdownRegularAtlas.positive_varying_height_leaf_has_global_conformal_disk
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    {x n:E3} (regular:x∈L \ S) (above:∀ y∈A.leaf x,0 < inner ℝ n y)
    (vary:∃ y∈A.leaf x,inner ℝ n y ≠ inner ℝ n x) :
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
  obtain ⟨F,loc⟩ := A.simply_connected_varying_positive_height_has_plane_chart regular above vary sc
  let X := IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  let Y := IntrinsicBlowdownLeaf.cartesian A (x:=x)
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
    have flat:=halfspace_entire_cover_height_constant X (F ∘ e.symm) (F.surjective.comp ontoE) (innerSL ℝ n)
      (fun q=>above _ q.mem_leaf) harm
    obtain ⟨y,yx,neq⟩:=vary
    exact False.elim (neq (flat ⟨y,yx⟩ ⟨x,A.mem_leaf_self x⟩))
  · let D:=fullParameterDiffeomorph e src unitDiskOpen disk real
    exact ⟨D.toHomeomorph.trans F,Z,fun w=>posEq w,fun z hz=>geo z (disk ▸ hz)⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.positive_varying_height_leaf_has_global_conformal_disk
