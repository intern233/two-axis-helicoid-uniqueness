import TwoAxisHelicoid.PaperBlowdownCurvatureSeed
import TwoAxisHelicoid.PaperBlowdownUniformDiskTopology
import TwoAxisHelicoid.CurvatureSingularSetSubsequence

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology
open scoped Topology

/-- Actual homothetic blowdowns of a raw paper surface admit a single
subsequence with a closed curvature singular set. The curvature bounds
on its complement, blowup in every singular neighborhood, and uniform
local disk topology away from the collapsed genus are all derived.
There is no asserted parallel-plane or single-line conclusion here. -/
theorem paper_blowdown_curvature_singular_set (s : PaperSurface)
    (a : ℕ → ℝ) (positive : ∀ n, 0<a n) (shrinks : Tendsto a atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (S : Set E3), StrictMono φ ∧ IsClosed S ∧
      (∀ x∈S, ∀ V∈𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
        ∃ p : s.carrier, a (φ n) • coordinateToEuclidean (s.position p)∈V ∧
          K<surfaceCurvatureScale (fun q => a (φ n) • s.position q) p) ∧
      (∀ x∉S, ∃ V∈𝓝 x, ∃ K : ℝ, ∀ᶠ n in atTop,
        ∀ p : s.carrier, a (φ n) • coordinateToEuclidean (s.position p)∈V →
          surfaceCurvatureScale (fun q => a (φ n) • s.position q) p≤K) ∧
      (∀ K : Set E3, IsCompact K → Disjoint K S →
        ∃ V : Set E3, IsOpen V ∧ K⊆V ∧ ∃ B : ℝ, ∀ᶠ n in atTop,
          ∀ p : s.carrier, a (φ n) • coordinateToEuclidean (s.position p)∈V →
            surfaceCurvatureScale (fun q => a (φ n) • s.position q) p≤B) ∧
      ∀ δ : ℝ, 0<δ → ∀ᶠ n in atTop, ∀ c : E3, δ≤‖c‖ → ∀ r : ℝ, r≤δ/2 →
        ∀ p : s.carrier, a (φ n) • coordinateToEuclidean (s.position p)∈ball c r →
          Nonempty (connectedComponentIn
            ((fun q => a (φ n) • coordinateToEuclidean (s.position q)) ⁻¹' ball c r) p ≃ₜ complexUnitDisk) := by
  obtain ⟨φ,S,mono,closed,blowup,regular⟩ := curvature_singular_set_subsequence
    (fun n p => a n • coordinateToEuclidean (s.position p))
    (fun n p => surfaceCurvatureScale (fun q => a n • s.position q) p)
  refine ⟨φ,S,mono,closed,blowup,regular,?_,?_⟩
  · intro K compact apart
    exact curvature_regular_compact_bound regular compact apart
  · intro δ δp
    exact mono.tendsto_atTop.eventually (paper_blowdowns_uniform_open_disks s a positive shrinks δp)

/-- In the unbounded-curvature branch this singular set contains a
unit-sphere point. In particular it is nonempty away from the collapsed
genus core. The sequence, singular set and all compact regular-region
bounds are obtained from the original surface. -/
theorem paper_unbounded_blowdown_nonzero_singular_set (s : PaperSurface)
    (unbounded : ¬ ∃ K : ℝ, ∀ q : s.carrier, surfaceCurvatureScale s.position q≤K) :
    ∃ (a : ℕ → ℝ) (S : Set E3) (v : E3),
      (∀ n, 0<a n) ∧ Tendsto a atTop (𝓝 0) ∧ IsClosed S ∧ v∈S ∧ ‖v‖=1 ∧
      (∀ x∈S, ∀ V∈𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
        ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p)∈V ∧
          K<surfaceCurvatureScale (fun q => a n • s.position q) p) ∧
      (∀ x∉S, ∃ V∈𝓝 x, ∃ K : ℝ, ∀ᶠ n in atTop,
        ∀ p : s.carrier, a n • coordinateToEuclidean (s.position p)∈V →
          surfaceCurvatureScale (fun q => a n • s.position q) p≤K) ∧
      (∀ K : Set E3, IsCompact K → Disjoint K S →
        ∃ V : Set E3, IsOpen V ∧ K⊆V ∧ ∃ B : ℝ, ∀ᶠ n in atTop,
          ∀ p : s.carrier, a n • coordinateToEuclidean (s.position p)∈V →
            surfaceCurvatureScale (fun q => a n • s.position q) p≤B) ∧
      ∀ δ : ℝ, 0<δ → ∀ᶠ n in atTop, ∀ c : E3, δ≤‖c‖ → ∀ r : ℝ, r≤δ/2 →
        ∀ p : s.carrier, a n • coordinateToEuclidean (s.position p)∈ball c r →
          Nonempty (connectedComponentIn
            ((fun q => a n • coordinateToEuclidean (s.position q)) ⁻¹' ball c r) p ≃ₜ complexUnitDisk) := by
  obtain ⟨a,p,v,positive,shrinks,unit,_,converges,diverges⟩ :=
    paper_unbounded_curvature_blowdown_seed s unbounded
  obtain ⟨φ,S,mono,closed,blowup,regular,compact,disks⟩ :=
    paper_blowdown_curvature_singular_set s a positive shrinks
  refine ⟨a ∘ φ,S,v,fun n => positive (φ n),shrinks.comp mono.tendsto_atTop,
    closed,?_,unit,blowup,regular,compact,disks⟩
  exact curvature_blowup_seed_mem_singular regular (p ∘ φ)
    (converges.comp mono.tendsto_atTop) (diverges.comp mono.tendsto_atTop)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_blowdown_curvature_singular_set
#print axioms TwoAxisHelicoid.Paper.paper_unbounded_blowdown_nonzero_singular_set
