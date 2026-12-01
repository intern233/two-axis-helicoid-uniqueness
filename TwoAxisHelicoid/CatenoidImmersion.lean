import TwoAxisHelicoid.ActualNullDifferentialRegularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace TwoAxisHelicoid
open Complex Matrix Set Filter Topology InnerProductSpace
open scoped Topology ContDiff

noncomputable def catenoidComplexPrimitive (z : ℂ) : Fin 3 → ℂ :=
  ![cosh z,-I*sinh z,z]

noncomputable def catenoidComplexDifferential (z : ℂ) : Fin 3 → ℂ :=
  ![sinh z,-I*cosh z,1]

/-- The actual standard catenoid in conformal cylindrical coordinates. -/
noncomputable def standardCatenoid (z : ℂ) : Fin 3 → ℝ :=
  coordinateRealPart (catenoidComplexPrimitive z)

theorem catenoidComplexPrimitive_hasDerivAt (z : ℂ) :
    HasDerivAt catenoidComplexPrimitive (catenoidComplexDifferential z) z := by
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · exact Complex.hasDerivAt_cosh z
  · exact (Complex.hasDerivAt_sinh z).const_mul (-I)
  · exact hasDerivAt_id z

theorem catenoidComplexDifferential_null (z : ℂ) :
    ComplexNull (catenoidComplexDifferential z) := by
  change (sinh z)^2+(-I*cosh z)^2+(1:ℂ)^2=0
  simp only [mul_pow,neg_sq,I_sq,neg_one_mul,one_pow]
  have h := Complex.cosh_sq_sub_sinh_sq z
  linear_combination -h

theorem catenoidComplexDifferential_ne_zero (z : ℂ) : catenoidComplexDifferential z≠0 := by
  intro equal
  have h := congrFun equal 2
  change (1:ℂ)=0 at h
  exact one_ne_zero h

theorem standardCatenoid_hasFDerivAt (z : ℂ) :
    HasFDerivAt standardCatenoid (nullRealDerivative (catenoidComplexDifferential z)) z :=
  realPart_primitive_hasFDerivAt (catenoidComplexPrimitive_hasDerivAt z)

/-- Smoothness, harmonicity, immersion and vanishing mean curvature
of the comparison catenoid follow from its displayed differential. -/
theorem standardCatenoid_regular_minimal :
    AnalyticOnNhd ℝ standardCatenoid univ ∧ HarmonicOnNhd standardCatenoid univ ∧
      ∀ z, Function.Injective (fderiv ℝ standardCatenoid z) ∧
        coordinateMeanCurvature standardCatenoid z=0 := by
  have analytic : AnalyticOnNhd ℂ catenoidComplexDifferential univ := by
    intro z _
    apply analyticAt_pi_iff.mpr
    intro j
    fin_cases j <;> dsimp [catenoidComplexDifferential] <;> fun_prop
  obtain ⟨a,h,r⟩ := actual_holomorphic_null_primitive_regular isOpen_univ analytic
    (fun z _ => catenoidComplexDifferential_null z)
    (fun z _ => catenoidComplexDifferential_ne_zero z)
    (fun z _ => standardCatenoid_hasFDerivAt z)
  exact ⟨a,h,fun z => r z (mem_univ z)⟩

theorem standardCatenoid_conformal (z : ℂ) : ConformalCoordinateDerivatives standardCatenoid z := by
  have data := nullRealDerivative_conformal
    (catenoidComplexDifferential_null z) (catenoidComplexDifferential_ne_zero z)
  apply (conformalCoordinateDerivatives_iff_dot (standardCatenoid_hasFDerivAt z).differentiableAt).mpr
  rw [(standardCatenoid_hasFDerivAt z).fderiv]
  constructor
  · exact (show _=nullMetric (catenoidComplexDifferential z) from by
      simpa only [dotProduct,pow_two] using data.2.1).trans
      (show _=nullMetric (catenoidComplexDifferential z) from by
        simpa only [dotProduct,pow_two] using data.2.2.1).symm
  · simpa only [dotProduct] using data.2.2.2

theorem standardCatenoid_coordinates (z : ℂ) :
    standardCatenoid z=![Real.cosh z.re*Real.cos z.im,Real.cosh z.re*Real.sin z.im,z.re] := by
  have coshEq : cosh z=cosh (z.re:ℂ)*cos (z.im:ℂ)+sinh (z.re:ℂ)*(sin (z.im:ℂ)*I) := by
    conv_lhs => rw [←Complex.re_add_im z]
    rw [Complex.cosh_add,Complex.cosh_mul_I,Complex.sinh_mul_I]
  have sinhEq : sinh z=sinh (z.re:ℂ)*cos (z.im:ℂ)+cosh (z.re:ℂ)*(sin (z.im:ℂ)*I) := by
    conv_lhs => rw [←Complex.re_add_im z]
    rw [Complex.sinh_add,Complex.cosh_mul_I,Complex.sinh_mul_I]
  ext j
  fin_cases j <;> simp [standardCatenoid,catenoidComplexPrimitive,coordinateRealPart_apply,
    coshEq,sinhEq,Complex.mul_re,Complex.mul_im,Complex.cos_ofReal_re,Complex.sin_ofReal_re]

theorem standardCatenoid_radius_height (z : ℂ) :
    (standardCatenoid z 0)^2+(standardCatenoid z 1)^2=(Real.cosh z.re)^2 ∧
      standardCatenoid z 2=z.re := by
  rw [standardCatenoid_coordinates]
  simp only [cons_val_zero,cons_val_one,cons_val_two]
  constructor
  · linear_combination (Real.cosh z.re)^2*(Real.sin_sq_add_cos_sq z.im)
  · rfl

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.standardCatenoid_regular_minimal
#print axioms TwoAxisHelicoid.standardCatenoid_coordinates
#print axioms TwoAxisHelicoid.standardCatenoid_radius_height
