import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace

noncomputable section
namespace TwoAxisHelicoid.Paper.NormalGraphNorms
abbrev HeightJet := ℝ × (ℂ →L[ℝ] ℝ)
scoped instance : NormedAddCommGroup HeightJet := inferInstanceAs (NormedAddCommGroup (ℝ × (ℂ →L[ℝ] ℝ)))
scoped instance : NormedSpace ℝ HeightJet := inferInstanceAs (NormedSpace ℝ (ℝ × (ℂ →L[ℝ] ℝ)))
abbrev HeightCovector := HeightJet →L[ℝ] ℝ
scoped instance : NormedAddCommGroup HeightCovector := inferInstanceAs (NormedAddCommGroup (HeightJet →L[ℝ] ℝ))
scoped instance : NormedSpace ℝ HeightCovector := inferInstanceAs (NormedSpace ℝ (HeightJet →L[ℝ] ℝ))
end TwoAxisHelicoid.Paper.NormalGraphNorms
