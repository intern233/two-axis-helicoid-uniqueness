import TwoAxisHelicoid.PaperDoublePointOnEverySphere
import TwoAxisHelicoid.PaperActualDoubleCoordinateBranch
import TwoAxisHelicoid.PaperAffineFlatLeafDoubleBarrier

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology Manifold

/-- Every isolated-origin blowdown of the original two-axis surface has either a genuinely nonplanar double leaf, or a flat coordinate plane through zero. The latter conclusion is the exact flat-plane predicate of the main branch synthesis. -/
theorem isolated_origin_coordinate_plane_or_nonplanar_double_leaf
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (iso:S⊆{0})
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    :
    (∃ x:E3,HasDoubleNormalSheets s N a l S L x ∧
      ¬∃ n:E3,‖n‖=1 ∧ ∀ z∈A.leaf x,∀ v∈A.tangentPlane z,inner ℝ (coordinateToEuclidean v) n=0) ∨
    (IsFlatBlowdownPlane A e1 0 ∨ IsFlatBlowdownPlane A (coordinateToEuclidean ![0,1,0]) 0 ∨ IsFlatBlowdownPlane A e3 0) := by
  exact isolated_origin_coordinate_plane_or_nonplanar_double_leaf_of_spheres s horizontal vertical finer A iso blowup regular hits outside N nc unit orth
    (isolated_origin_forces_double_point_on_every_sphere s horizontal vertical finer shrinks A iso regular hits outside N nc unit orth)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.isolated_origin_coordinate_plane_or_nonplanar_double_leaf
