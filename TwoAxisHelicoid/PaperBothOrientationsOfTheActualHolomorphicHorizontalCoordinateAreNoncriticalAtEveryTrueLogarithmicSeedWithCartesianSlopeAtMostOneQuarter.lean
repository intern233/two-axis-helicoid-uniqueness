import TwoAxisHelicoid.PaperOnTheActualLogarithmicProjectionTheHorizontalConjugateCorrectionAndItsOneTurnDifferenceAreControlledByTheTruePhysicalSlopesAndTrueSeparationGradient
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- If a true small horizontal coordinate is the material logarithmic projection minus one of the holomorphic horizontal components (or its conjugate), its complementary holomorphic component has nonzero derivative there. This follows from the actual quarter-slope, not from an unramified branch assumption. -/
theorem a_true_quarter_slope_log_surface_horizontal_correction_forces_its_complementary_holomorphic_disk_coordinate_to_be_noncritical_in_either_orientation
    (F G U:ℂ→ℂ){z:ℂ}{R:ℝ}(rp:0<R)(p:ℂ)(small:‖p‖≤1/4)
    (a:AnalyticAt ℂ F (G z))(dg:DifferentiableAt ℝ G z)(du:DifferentiableAt ℝ U z)
    (law:fderiv ℝ U z 1=horizontalGraphConjugateError p (materialHorizontalLogProjection R z))
    (identity:((fun t=>F (G t)+U t)=ᶠ[𝓝 z] materialHorizontalLogProjection R) ∨
      ((fun t=>starRingEnd ℂ (F (G t))+U t)=ᶠ[𝓝 z] materialHorizontalLogProjection R)):deriv F (G z)≠0:=by
  let E:=materialHorizontalLogProjection R
  let q:=E z
  have qn:0<‖q‖:=norm_pos_iff.mpr (mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr rp.ne'))
  have ne:‖fderiv ℝ U z 1‖<‖q‖:=by
    rw [law]
    have bd:=the_true_horizontal_graph_conjugate_error_has_quadratic_absolute_bound p q
    have pp:‖p‖^2≤(1/4:ℝ)^2:=pow_le_pow_left₀ (norm_nonneg _) small _
    nlinarith [mul_le_mul_of_nonneg_right pp qn.le]
  intro zero
  have df:=a.differentiableAt.hasDerivAt
  rw [zero] at df
  have flat:HasFDerivAt (F∘G) (0:ℂ→L[ℝ]ℂ) z:=by
    convert ((df.hasFDerivAt.restrictScalars ℝ).comp z dg.hasFDerivAt) using 1
    ext t
    simp
  have e:HasDerivAt E q z:=(Complex.hasDerivAt_exp z).mul_const _
  have de:HasFDerivAt E (fderiv ℝ U z) z:=by
    rcases identity with orig|rev
    · simpa only [zero_add] using (flat.add du.hasFDerivAt).congr_of_eventuallyEq orig.symm
    · have fc:HasFDerivAt (Complex.conjCLE∘F∘G) (0:ℂ→L[ℝ]ℂ) z:=by
        change HasFDerivAt ((Complex.conjCLE.toContinuousLinearMap:ℂ→L[ℝ]ℂ)∘(F∘G)) 0 z
        simpa only [ContinuousLinearMap.comp_zero] using Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z flat
      simpa only [zero_add] using (fc.add du.hasFDerivAt).congr_of_eventuallyEq rev.symm
  have ev:=congrArg (fun D:ℂ→L[ℝ]ℂ=>D 1) (de.unique (e.hasFDerivAt.restrictScalars ℝ))
  change fderiv ℝ U z 1=1*q at ev
  rw [one_mul] at ev
  rw [ev] at ne
  exact ne.false
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_true_quarter_slope_log_surface_horizontal_correction_forces_its_complementary_holomorphic_disk_coordinate_to_be_noncritical_in_either_orientation
