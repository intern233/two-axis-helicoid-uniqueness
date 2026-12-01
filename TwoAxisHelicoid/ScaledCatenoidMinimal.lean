import TwoAxisHelicoid.CatenoidImmersion

namespace TwoAxisHelicoid
open Complex Matrix Set Filter Topology InnerProductSpace
open scoped Topology ContDiff

theorem scaled_catenoid_minimal_data {a : ℝ} (nonzero : a≠0) (z : ℂ) :
    HarmonicAt (fun w => a • standardCatenoid w) z ∧
      ConformalCoordinateDerivatives (fun w => a • standardCatenoid w) z ∧
      Function.Injective (fderiv ℝ (fun w => a • standardCatenoid w) z) := by
  have data := standardCatenoid_regular_minimal
  have h : HarmonicAt (fun w => a • standardCatenoid w) z := (data.2.1 z (mem_univ _)).const_smul
  have d := ((data.1 z (mem_univ _)).differentiableAt.hasFDerivAt.const_smul a)
  change HasFDerivAt (fun w => a • standardCatenoid w) (a • fderiv ℝ standardCatenoid z) z at d
  have original := (conformalCoordinateDerivatives_iff_dot
    ((data.1 z (mem_univ _)).differentiableAt)).mp (standardCatenoid_conformal z)
  refine ⟨h,?_,?_⟩
  · apply (conformalCoordinateDerivatives_iff_dot d.differentiableAt).mpr
    rw [d.fderiv]
    simp only [_root_.smul_apply,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    constructor
    · rw [original.1]
    · rw [original.2,mul_zero,mul_zero]
  · rw [d.fderiv]
    intro u v equal
    exact (data.2.2 z).1 ((smul_right_injective _ nonzero) equal)

theorem scaled_catenoid_family_analytic (a : ℝ) (z : ℂ) :
    AnalyticAt ℝ (fun p : ℝ × ℂ => p.1 • standardCatenoid p.2) (a,z) := by
  have second : AnalyticAt ℝ (fun p : ℝ × ℂ => standardCatenoid p.2) (a,z) :=
    (standardCatenoid_regular_minimal.1 z (mem_univ _)).comp
      (x:=(a,z)) (g:=standardCatenoid) (f:=fun p : ℝ × ℂ => p.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℂ).analyticAt (a,z))
  exact ((ContinuousLinearMap.fst ℝ ℝ ℂ).analyticAt (a,z)).smul second

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.scaled_catenoid_minimal_data
