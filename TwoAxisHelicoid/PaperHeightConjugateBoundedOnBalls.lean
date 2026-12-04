import TwoAxisHelicoid.PaperIsolatedOrderedQuadrantFlux

noncomputable section
namespace TwoAxisHelicoid.Paper
open InnerProductSpace Set Function Filter Metric Topology Complex
open scoped Topology ContDiff RealInnerProductSpace

/-- A conformal disk parameter of a physical leaf presents its harmonic
height and its conjugate, with the latter bounded on every spatial ball. -/
def HasHeightConjugateBoundedOnBalls (W:Set E3) (m:E3):Prop:=
  ∃(Z:ℂ→E3)(F:ℂ→ℂ)(φ:E3→ℝ)(b:ℝ),
    Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)) ∧
    range (fun w:complexUnitDisk=>Z (w:ℂ))=W ∧
    (∀w∈complexUnitDisk,HarmonicAt Z w ∧
      (inner ℝ (fderiv ℝ Z w 1) (fderiv ℝ Z w I)=0 ∧ ‖fderiv ℝ Z w 1‖=‖fderiv ℝ Z w I‖) ∧ Injective (fderiv ℝ Z w)) ∧
    AnalyticOnNhd ℂ F complexUnitDisk ∧
    (∀w∈complexUnitDisk,(F w).re=inner ℝ (Z w) m ∧ (F w).im=φ (Z w)+b) ∧
    ∀D:ℝ,∃M:ℝ,∀y∈W,‖y‖≤D→|φ y|≤M
end TwoAxisHelicoid.Paper
