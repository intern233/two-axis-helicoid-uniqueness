import TwoAxisHelicoid.PaperFilledLeafIntersectionUniqueness
import TwoAxisHelicoid.PaperClosureOfFilledAffineLeaf
import TwoAxisHelicoid.PaperDistinctFlatLeavesParallel
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric InnerProductSpace
open scoped RealInnerProductSpace
variable {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
variable {A : BlowdownRegularAtlas s a l S L}

/-- The actual filled leaf lies in a physical affine plane and covers every
nonzero point of that plane. -/
structure FilledLeafAffinePlane (A : BlowdownRegularAtlas s a l S L) (x : E3) where
  normal : E3
  unit : ‖normal‖ = 1
  flat : ∀ p : RemovableLeafPoint (A.leaf x) S, inner ℝ normal p.position = inner ℝ normal x
  covers : ∀ y : E3, y ≠ 0 → inner ℝ normal y = inner ℝ normal x →
    ∃ p : RemovableLeafPoint (A.leaf x) S, p.position = y

theorem FilledLeafAffinePlane.closure_eq {x : E3} (P : FilledLeafAffinePlane A x) (xr : x ∈ L \ S) :
    closure (A.leaf x) = {y : E3 | inner ℝ P.normal y = inner ℝ P.normal x} :=
  A.regular_leaf_closure_of_punctured_plane_coverage xr P.flat P.covers

/-- All genuine filled planes are parallel, even when their would-be
intersection lies entirely in the singular set. -/
theorem FilledLeafAffinePlane.parallel_to {x y : E3} (P : FilledLeafAffinePlane A x)
    (Q : FilledLeafAffinePlane A y) (xr : x ∈ L \ S) (yr : y ∈ L \ S)
    {v : E3} (orth : inner ℝ P.normal v = 0) : inner ℝ Q.normal v = 0 := by
  by_cases same : A.leaf x = A.leaf y
  · have sets := (P.closure_eq xr).symm.trans ((congrArg closure same).trans (Q.closure_eq yr))
    have toQ (u : E3) (hu : inner ℝ P.normal u = inner ℝ P.normal x) :
        inner ℝ Q.normal u = inner ℝ Q.normal y := (Set.ext_iff.mp sets u).mp hu
    have hx := toQ x rfl
    have hv := toQ (x+v) (by rw [inner_add_right,orth,add_zero])
    rw [inner_add_right,hx] at hv
    linarith
  · have sep (z : E3) (hp : inner ℝ z P.normal = inner ℝ x P.normal)
        (hq : inner ℝ z Q.normal = inner ℝ y Q.normal) : z = 0 := by
      by_contra nz
      obtain ⟨p,ep⟩ := P.covers z nz (by simpa only [real_inner_comm P.normal] using hp)
      obtain ⟨q,eq⟩ := Q.covers z nz (by simpa only [real_inner_comm Q.normal] using hq)
      exact same (A.filled_leaves_sharing_a_spatial_point_coincide xr yr p q (ep.trans eq.symm))
    have h := affine_plane_directions_parallel_of_no_regular_intersection
      P.normal Q.normal x y P.unit sep v (by simpa only [real_inner_comm P.normal] using orth)
    simpa only [real_inner_comm Q.normal] using h
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FilledLeafAffinePlane.parallel_to
