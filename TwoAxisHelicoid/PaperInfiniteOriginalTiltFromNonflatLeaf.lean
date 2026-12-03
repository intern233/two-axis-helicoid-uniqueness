import TwoAxisHelicoid.PaperRadialLeafAffinePlane
import TwoAxisHelicoid.PaperActualRadialTangentFromFiniteEnergy

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology MeasureTheory
open scoped Manifold ENNReal Topology

/-- A single genuinely nonflat leaf of any blowdown forces infinite regularized radial tilt energy of the original surface. -/
theorem infinite_original_radial_energy_of_nonflat_blowdown_leaf
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (shrinks:Tendsto a atTop (𝓝 0))
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) {x:E3} (hx:x∈L \ S)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (nonflat:¬∃ n:E3,‖n‖=1 ∧ ∀ y∈A.leaf x,∀ v∈A.tangentPlane y,inner ℝ (coordinateToEuclidean v) n=0):
    (s.physicalRiemannianArea.withDensity (fun p=>ENNReal.ofReal
      (regularizedPhysicalRadialTilt (coordinateToEuclidean (s.position p)) (N p)))) univ = ⊤ := by
  by_contra finite
  obtain ⟨n,unit,_,plane⟩:=A.radially_tangent_leaf_affine_through_origin hx (fun y hy nz=>
    regular_limit_tangent_contains_radius_of_finite_energy finer shrinks A (A.leaf_subset_regular hx hy) nz regular hits outside N nc unit orth (lt_top_iff_ne_top.mpr finite))
  exact nonflat ⟨n,unit,plane⟩

end TwoAxisHelicoid.Paper
