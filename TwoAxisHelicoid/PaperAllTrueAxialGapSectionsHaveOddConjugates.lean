import TwoAxisHelicoid.PaperTrueAxialDiskConjugateHeightIsOdd
import TwoAxisHelicoid.PaperNonfillableAxialGapLeafHasDiskAndConormal
import TwoAxisHelicoid.PaperOneTrueAxisForAllRawSingularities
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology RealInnerProductSpace Manifold ContDiff

/-- For one true polar axis of the original two-axis surface, in every
raw blowdown and through every nonsingular axial height, the material leaf
has an exact conormal. For every choice of that conormal its normalized
height conjugate changes sign under the physical half-turn on the whole
leaf. The connected horizontal section through the true axis is invariant
and its actual set of conjugate heights is symmetric. -/
theorem no_fill_true_axial_gap_sections_have_odd_conjugate_heights
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position):
    let X:=coordinateToEuclidean ∘ s.position
    ∃m:E3,(m=e1 ∨ m=e3) ∧ originalPlaneNormalLimitAtAllScales X (N ∘ X) m ∧
      ∀(a:ℕ→ℝ) (_shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (_finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (_origin:(0:E3)∈S)
    (_blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (_regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (_hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (_outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V),
      ∀t:ℝ,t • m∉S →
      let x:=t • m
      let D:=A.leaf x
      let H:=trueMaterialAxisHalfTurn m
      let K:=connectedComponentIn {y:E3|y∈D ∧ inner ℝ y m=inner ℝ x m} x
      Nonempty (PhysicalLeafConormalData D) ∧ H '' K=K ∧
      ∀R:PhysicalLeafConormalData D,
        let v:=fun y:E3=>inner ℝ (coordinateToEuclidean (R.primitive y)) m-inner ℝ (coordinateToEuclidean (R.primitive x)) m
        (∀y∈D,R.normal (H y)= -H (R.normal y) ∧ v (H y)= -v y) ∧ (fun b:ℝ=>-b) '' (v '' K)=v '' K:=by
  intro X
  obtain ⟨m,axis,equator,all⟩:=no_fill_one_true_axis_contains_every_raw_blowdown_singularity s hs normal hS no horizontal vertical
  refine ⟨m,axis,equator,?_⟩
  intro a sh l finer P L A org blow reg hits outside t gap x D H K
  obtain ⟨flat,conf⟩:=all a sh finer A org blow reg hits outside
  obtain ⟨inv,near,existsR,W,onto,regular⟩:=raw_nonfillable_axial_gap_leaf_has_disk_and_physical_primitive s horizontal vertical
    finer sh A blow reg hits outside hs normal hS no axis flat conf gap
  refine ⟨existsR,true_axial_half_turn_preserves_connected_height_section axis inv (A.mem_leaf_self x),?_⟩
  intro R v
  obtain ⟨odd,_,symmetric⟩:=true_axial_disk_has_odd_centered_conjugate_height axis R inv near W onto regular
  exact ⟨odd,symmetric⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_fill_true_axial_gap_sections_have_odd_conjugate_heights
