import TwoAxisHelicoid.PaperRegularLimitMinimalSheet
import TwoAxisHelicoid.CurvaturePositionLimitSubsequence
import TwoAxisHelicoid.PaperBlowdownSingularOrigin

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology ContDiff

/-- At every regular point of an actual spatial limit there is an
actual analytic immersed minimal sheet contained in that limit. The
neighborhood curvature bound is the proved regular-set conclusion,
not an additional field on a paper surface. -/
theorem paper_regular_spatial_limit_has_minimal_sheet (s : PaperSurface)
    (a : ℕ → ℝ) (positive : ∀ n, 0<a n) {S L : Set E3}
    (regular : ∀ x∉S, ∃ V∈𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop,
      ∀ q : s.carrier, a n • coordinateToEuclidean (s.position q)∈V →
        surfaceCurvatureScale (fun w => a n • s.position w) q≤B)
    (hits : ∀ x∈L, ∀ V∈𝓝 x, ∀ᶠ n in atTop,
      ∃ q : s.carrier, a n • coordinateToEuclidean (s.position q)∈V)
    (outside : ∀ x∉L, ∃ V∈𝓝 x, ∀ᶠ n in atTop,
      ∀ q : s.carrier, a n • coordinateToEuclidean (s.position q)∉V)
    {x : E3} (inside : x∈L \ S) :
    ∃ (μ : ℝ) (X : ℂ → Fin 3 → ℝ), 0<μ ∧ X 0=0 ∧
      AnalyticOnNhd ℝ X (ball 0 (1/4096)) ∧ HarmonicOnNhd X (ball 0 (1/4096)) ∧
      ∀ z∈ball 0 (1/4096), Injective (fderiv ℝ X z) ∧ coordinateMeanCurvature X z=0 ∧
        x+μ⁻¹ • coordinateToEuclidean (X z)∈L := by
  obtain ⟨φ,p,mono,converges⟩ := local_set_hits_have_converging_points
    (fun n q => a n • coordinateToEuclidean (s.position q)) (hits x inside.1)
  obtain ⟨V,near,B,bound⟩ := regular x inside.2
  apply paper_regular_sequence_minimal_sheet s (a ∘ φ) (fun n => positive (φ n)) p
    converges near B (mono.tendsto_atTop.eventually bound)
  intro y hy
  obtain ⟨U,nearU,miss⟩ := outside y hy
  exact ⟨U,nearU,mono.tendsto_atTop.eventually miss⟩

/-- Raw two-axis blowdowns have a closed nonempty curvature singular
set, a closed spatial limit containing it, uniform local disks off the
collapsed genus core, and genuine analytic minimal sheets through all
regular limit points. All sets and sheets are constructed from the
surface. Parallel-plane foliation, disjoint-sheet lamination charts,
and the single-singular-line conclusion remain separate steps. -/
theorem paper_two_axis_blowdown_regular_minimal_sheets (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t,0,0] : Fin 3 → ℝ)∈range s.position)
    (vertical : ∀ t : ℝ, (![0,0,t] : Fin 3 → ℝ)∈range s.position)
    (a : ℕ → ℝ) (positive : ∀ n, 0<a n) (shrinks : Tendsto a atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (S L : Set E3), StrictMono φ ∧ IsClosed S ∧ IsClosed L ∧
      (0:E3)∈S ∧ S⊆L ∧
      (∀ x∈S, ∀ V∈𝓝 x, ∀ B : ℝ, ∀ᶠ n in atTop,
        ∃ q : s.carrier, a (φ n) • coordinateToEuclidean (s.position q)∈V ∧
          B<surfaceCurvatureScale (fun w => a (φ n) • s.position w) q) ∧
      (∀ x∉S, ∃ V∈𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop,
        ∀ q : s.carrier, a (φ n) • coordinateToEuclidean (s.position q)∈V →
          surfaceCurvatureScale (fun w => a (φ n) • s.position w) q≤B) ∧
      (∀ x∈L, ∀ V∈𝓝 x, ∀ᶠ n in atTop,
        ∃ q : s.carrier, a (φ n) • coordinateToEuclidean (s.position q)∈V) ∧
      (∀ x∉L, ∃ V∈𝓝 x, ∀ᶠ n in atTop,
        ∀ q : s.carrier, a (φ n) • coordinateToEuclidean (s.position q)∉V) ∧
      (∀ x∈L \ S, ∃ (μ : ℝ) (X : ℂ → Fin 3 → ℝ), 0<μ ∧ X 0=0 ∧
        AnalyticOnNhd ℝ X (ball 0 (1/4096)) ∧ HarmonicOnNhd X (ball 0 (1/4096)) ∧
        ∀ z∈ball 0 (1/4096), Injective (fderiv ℝ X z) ∧ coordinateMeanCurvature X z=0 ∧
          x+μ⁻¹ • coordinateToEuclidean (X z)∈L) ∧
      ∀ δ : ℝ, 0<δ → ∀ᶠ n in atTop, ∀ c : E3, δ≤‖c‖ → ∀ r : ℝ, r≤δ/2 →
        ∀ p : s.carrier, a (φ n) • coordinateToEuclidean (s.position p)∈ball c r →
          Nonempty (connectedComponentIn
            ((fun q => a (φ n) • coordinateToEuclidean (s.position q)) ⁻¹' ball c r) p ≃ₜ complexUnitDisk) := by
  obtain ⟨φ,S,L,mono,closedS,closedL,subset,blowup,regular,hits,outside⟩ :=
    curvature_position_limit_subsequence
      (fun n q => a n • coordinateToEuclidean (s.position q))
      (fun n q => surfaceCurvatureScale (fun w => a n • s.position w) q)
  have origin := paper_two_axis_blowdown_singular_origin s horizontal vertical (a ∘ φ)
    (fun n => positive (φ n)) (shrinks.comp mono.tendsto_atTop) regular
  refine ⟨φ,S,L,mono,closedS,closedL,origin,subset,blowup,regular,hits,outside,?_,?_⟩
  · intro x hx
    exact paper_regular_spatial_limit_has_minimal_sheet s (a ∘ φ) (fun n => positive (φ n))
      regular hits outside hx
  · intro δ δp
    exact mono.tendsto_atTop.eventually (paper_blowdowns_uniform_open_disks s a positive shrinks δp)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paper_regular_spatial_limit_has_minimal_sheet
#print axioms TwoAxisHelicoid.Paper.paper_two_axis_blowdown_regular_minimal_sheets
