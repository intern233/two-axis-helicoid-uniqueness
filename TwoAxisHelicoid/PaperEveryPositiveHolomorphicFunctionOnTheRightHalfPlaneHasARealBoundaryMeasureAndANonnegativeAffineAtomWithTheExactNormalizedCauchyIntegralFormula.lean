import TwoAxisHelicoid.PaperTheGenuineHerglotzBoundaryProbabilityOnTheRightHalfPlaneSeparatesTheAffineAtomAndTheNormalizedCauchyKernelOnTheActualRealBoundaryLine
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex MeasureTheory InnerProductSpace
open scoped Topology ENNReal BigOperators
/-- The normalized Cauchy kernel equals one at the positive real base point. -/
def normalizedRightCauchy (w:ℂ)(s:ℝ):ℂ:=((1+s^2:ℝ):ℂ)/(w-(s:ℂ)*I)-(s:ℂ)*I
theorem continuous_normalizedRightCauchy {w:ℂ}(hw:0<w.re):Continuous (normalizedRightCauchy w):=by
  have nz(s:ℝ):w-(s:ℂ)*I≠0:=by
    intro e
    have h:=congrArg Complex.re e
    simp [Complex.mul_re] at h
    linarith
  exact ((Complex.continuous_ofReal.comp (continuous_const.add (continuous_id.pow 2))).div (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)) nz).sub (Complex.continuous_ofReal.mul continuous_const)
theorem normalizedRightCauchy_re(w:ℂ)(s:ℝ):(normalizedRightCauchy w s).re=(1+s^2)*w.re/(w.re^2+(w.im-s)^2):=by
  simp only [normalizedRightCauchy,Complex.sub_re,Complex.div_re,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_im,Complex.normSq_apply]
  ring
theorem normalizedRightCauchy_im(w:ℂ)(s:ℝ):(normalizedRightCauchy w s).im= -(1+s^2)*(w.im-s)/(w.re^2+(w.im-s)^2)-s:=by
  simp only [normalizedRightCauchy,Complex.sub_re,Complex.div_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_im,Complex.normSq_apply]
  ring
/-- Pushing the actual boundary probability away from the Cayley pole gives a genuine finite real Borel measure. All normalized complex kernels are integrable against this same measure, even when its second moment diverges. -/
theorem every_positive_holomorphic_right_halfplane_function_has_a_genuine_finite_real_boundary_measure_and_a_nonnegative_affine_atom_giving_its_normalized_cauchy_integrals
    (G:ℂ→ℂ)(an:AnalyticOnNhd ℂ G {w|0<w.re})(pos:∀w,0<w.re→0<(G w).re):
    ∃ (b:ℝ)(ν:Measure ℝ),0≤b ∧ IsFiniteMeasure ν ∧ ∀w,0<w.re→Integrable (normalizedRightCauchy w) ν ∧
      G w=((G 1).im:ℂ)*I+((G 1).re:ℂ)*((b:ℂ)*w+∫s,normalizedRightCauchy w s ∂ν):=by
  obtain ⟨μ,rep⟩:=every_positive_holomorphic_right_halfplane_function_has_one_actual_boundary_probability_recovering_all_its_complex_values G an pos
  let m:Measure HerglotzAngle:=μ
  let C:Set HerglotzAngle:={t|herglotzBoundaryPoint t=1}
  have cp:Continuous herglotzBoundaryPoint:=(continuous_circleMap 0 1).comp continuous_subtype_val
  have mc:MeasurableSet C:=(isClosed_eq cp continuous_const).measurableSet
  have ms:Measurable herglotzBoundaryHeight:=by
    unfold herglotzBoundaryHeight rightHerglotzCayley
    exact Complex.measurable_im.comp ((measurable_const.add cp.measurable).div (measurable_const.sub cp.measurable))
  let ν:Measure ℝ:=Measure.map herglotzBoundaryHeight (m.restrict Cᶜ)
  refine ⟨m.real C,ν,ENNReal.toReal_nonneg,inferInstance,?_⟩
  intro w hw
  let K:=angularHerglotzKernel (diskHerglotzCayley w)
  have ki:Integrable K m:=(continuous_angularHerglotzKernel (diskHerglotzCayley_mem hw)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have kp(t:HerglotzAngle)(ht:t∈C):K t=w:=by
    simpa only [show herglotzBoundaryPoint t=1 from ht,ite_true] using angular_herglotz_kernel_on_the_right_halfplane_is_exactly_the_affine_atom_or_the_normalized_boundary_cauchy_kernel hw t
  have kn(t:HerglotzAngle)(ht:t∈Cᶜ):K t=normalizedRightCauchy w (herglotzBoundaryHeight t):=by
    simpa only [K,normalizedRightCauchy,show ¬herglotzBoundaryPoint t=1 from ht,ite_false] using angular_herglotz_kernel_on_the_right_halfplane_is_exactly_the_affine_atom_or_the_normalized_boundary_cauchy_kernel hw t
  have ae:K=ᵐ[m.restrict Cᶜ] (normalizedRightCauchy w∘herglotzBoundaryHeight):=(ae_restrict_iff' mc.compl).2 (Eventually.of_forall kn)
  have ci:Integrable (normalizedRightCauchy w) ν:=(integrable_map_measure (continuous_normalizedRightCauchy hw).aestronglyMeasurable ms.aemeasurable).2 (ki.restrict.congr ae)
  refine ⟨ci,?_⟩
  rw [rep w hw]
  congr 2
  change (∫t,K t ∂m)=(m.real C:ℂ)*w+∫s,normalizedRightCauchy w s ∂ν
  rw [←integral_add_compl mc ki,setIntegral_congr_fun mc kp,setIntegral_const,Complex.real_smul]
  congr 1
  rw [show ν=Measure.map herglotzBoundaryHeight (m.restrict Cᶜ) from rfl,integral_map ms.aemeasurable (continuous_normalizedRightCauchy hw).aestronglyMeasurable]
  exact integral_congr_ae ae
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.normalizedRightCauchy_re
#print axioms TwoAxisHelicoid.Paper.normalizedRightCauchy_im
#print axioms TwoAxisHelicoid.Paper.every_positive_holomorphic_right_halfplane_function_has_a_genuine_finite_real_boundary_measure_and_a_nonnegative_affine_atom_giving_its_normalized_cauchy_integrals
