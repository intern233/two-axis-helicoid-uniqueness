import TwoAxisHelicoid.PaperSingularTangentProjection
import TwoAxisHelicoid.PaperProjectedSecantDimension

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Filter Set Metric Topology
open scoped ContDiff Manifold NNReal ENNReal

/-- The nonzero singular set decomposes into countably many subsets with
bi-Lipschitz real projections. Its full Hausdorff dimension, including
the collapsed compact core, is at most one. -/
theorem raw_blowdown_singular_projection_cover (s : PaperSurface)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    : dimH S ≤ 1 ∧ ∃ (U : (ℕ × ℕ × ℕ × ℕ) → Set E3)
        (F : (ℕ × ℕ × ℕ × ℕ) → E3 →L[ℝ] ℝ) (K : (ℕ × ℕ × ℕ × ℕ) → ℝ≥0),
      S \ {0} = ⋃ i, U i ∧ ∀ i, AntilipschitzWith (K i) (fun p : U i => F i p.val) := by
  let R := S \ {(0 : E3)}
  have localProjection (x : E3) (hx : x ∈ R) :
      ∃ (f : E3 →L[ℝ] ℝ) (C : ℝ), 0 < C ∧ ∀ᶠ y in 𝓝 x,
        y ∈ R → ‖y-x‖ ≤ C*|f (y-x)| := by
    obtain ⟨f,C,hC,estimate⟩ := raw_blowdown_singular_secants s a shrinks hfiner A
      blowup regular hits outside hx.1 hx.2
    exact ⟨f,C,hC,estimate.mono fun _ h hy => h hy.1⟩
  refine ⟨?_,countable_secant_projection_cover R localProjection⟩
  have sub : S ⊆ R ∪ {(0 : E3)} := by
    intro x hx
    by_cases zero : x = 0
    · exact Or.inr zero
    · exact Or.inl ⟨hx,zero⟩
  apply (dimH_mono sub).trans
  rw [dimH_union,dimH_singleton]
  exact max_le (hausdorff_dimension_le_one_of_secant_projections R localProjection) (by simp)

/-- Every shrinking sequence on the raw surface admits a subsequence with
a one-dimensional upper bound for the actual curvature-concentration set.
At every singular point curvature becomes unbounded in every neighborhood,
and at every other point the rescalings have uniform local curvature bounds. -/
theorem paper_raw_blowdown_singular_dimension (s : PaperSurface)
    (a : ℕ → ℝ) (positive : ∀ n, 0 < a n) (shrinks : Tendsto a atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (S L : Set E3) (l : Ultrafilter ℕ), StrictMono φ ∧ IsClosed S ∧ IsClosed L ∧
      (0 : E3) ∈ S ∧ S ⊆ L ∧ (l : Filter ℕ) ≤ atTop ∧
      (∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ B : ℝ, ∀ᶠ n in atTop, ∃ q : s.carrier,
        a (φ n) • coordinateToEuclidean (s.position q) ∈ V ∧
          B < surfaceCurvatureScale (fun w => a (φ n) • s.position w) q) ∧
      (∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
        a (φ n) • coordinateToEuclidean (s.position q) ∈ V →
          surfaceCurvatureScale (fun w => a (φ n) • s.position w) q ≤ B) ∧
      (∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
        a (φ n) • coordinateToEuclidean (s.position q) ∈ V) ∧
      (∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
        a (φ n) • coordinateToEuclidean (s.position q) ∉ V) ∧
      Nonempty (BlowdownRegularAtlas s (a ∘ φ) l S L) ∧ dimH S ≤ 1 := by
  obtain ⟨φ,S,L,l,mono,closedS,closedL,zero,subset,finer,blowup,regular,hits,outside,⟨A⟩,_⟩ :=
    paper_raw_blowdown_regular_atlas s a positive shrinks
  refine ⟨φ,S,L,l,mono,closedS,closedL,zero,subset,finer,blowup,regular,hits,outside,⟨A⟩,?_⟩
  exact (raw_blowdown_singular_projection_cover s (a ∘ φ) (shrinks.comp mono.tendsto_atTop)
    finer A blowup regular hits outside).1

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_blowdown_singular_projection_cover
#print axioms TwoAxisHelicoid.Paper.paper_raw_blowdown_singular_dimension
