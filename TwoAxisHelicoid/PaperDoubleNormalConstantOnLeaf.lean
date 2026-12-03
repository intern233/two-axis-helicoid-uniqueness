import TwoAxisHelicoid.TwoAxisLeafDoubleSheet
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Topology Filter
open scoped RealInnerProductSpace Topology ContDiff Manifold

/-- Multiplicity at one regular physical point is equivalent to multiplicity at every point of the same leaf, including for isolated singular sets. -/
theorem BlowdownRegularAtlas.double_sheet_equiv_throughout_actual_leaf
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {u v:E3} (same:v∈A.leaf u) :
    HasDoubleNormalSheets s N a l S L u ↔ HasDoubleNormalSheets s N a l S L v := by
  change A.leafRel u v at same
  induction same with
  | rel u v step => exact double_normal_sheets_iff_of_directStep hN_cont hN_unit hN_perp A hfiner regular hits outside step
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

end TwoAxisHelicoid.Paper
