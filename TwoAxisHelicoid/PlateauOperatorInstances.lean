import Mathlib.Analysis.Normed.Operator.NormedSpace

set_option autoImplicit false
namespace TwoAxisHelicoid.PlateauOperators
noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Scoped copies of the existing library instances avoid recursive
elaboration through several alternative topologies on nested operator
spaces. These are the standard operator norm structures, not hypotheses. -/
scoped instance normedAddCommGroup : NormedAddCommGroup (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedAddCommGroup

scoped instance normedSpace : NormedSpace ℝ (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace

scoped instance trilinearSub : Sub (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := by
  letI : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  exact ContinuousLinearMap.sub

end
end TwoAxisHelicoid.PlateauOperators
