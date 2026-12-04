import TwoAxisHelicoid.PaperSeparatedCauchyOperator

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology MeasureTheory Metric
open scoped Topology ContDiff Convolution

variable (K L : Set ℂ) [CompactSpace K] [CompactSpace L]
variable (cut : ℂ → ℂ) (hc : ContDiff ℝ 1 cut) (one : ∀ z∈K,cut =ᶠ[𝓝 z] (fun _=>1))

private theorem spinDbar_vanish_near {z : ℂ} (one : cut =ᶠ[𝓝 z] (fun _=>1)) :
    spinDbar cut =ᶠ[𝓝 z] 0 := by
  filter_upwards [one.eventually_nhds] with y hy
  unfold spinDbar
  change cut =ᶠ[𝓝 y] (fun _=>1) at hy
  rw [hy.fderiv_eq]
  simp

private def spinCutoffErrorKernel : C(K,C(L,ℂ)) := by
  let q (wz : K × L) : ℂ := (Real.pi:ℂ)⁻¹ * spinDbar cut wz.2 * (wz.2.val-wz.1.val)⁻¹
  have c : Continuous (spinDbar cut) := by
    have ct (v : ℂ) := (hc.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y:=v))
    exact ((ct 1).add (continuous_const.mul (ct I))).div_const _
  refine (⟨q,continuous_iff_continuousAt.mpr (fun wz=>?_)⟩ : C(K × L,ℂ)).curry
  by_cases eq : wz.2.val=wz.1.val
  · have zero := spinDbar_vanish_near cut (one _ wz.1.property)
    have tend : Tendsto (fun p : K × L=>p.2.val) (𝓝 wz) (𝓝 wz.1.val) := eq ▸ (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto
    apply (continuousAt_const (y:=(0:ℂ))).congr_of_eventuallyEq
    filter_upwards [zero.comp_tendsto tend] with a ha
    change spinDbar cut a.2.val = 0 at ha
    simp [q,ha]
  · exact ((continuousAt_const.mul ((c.comp (continuous_subtype_val.comp continuous_snd)).continuousAt)).mul
      (((continuous_subtype_val.comp continuous_snd).continuousAt.sub
        (continuous_subtype_val.comp continuous_fst).continuousAt).inv₀ (sub_ne_zero.mpr eq)))

/-- The commutator produced by cutting off the planar inverse is compact on
each target compact set, even if that set intersects the source. The cutoff
is constant near the source, hence the apparent diagonal singularity vanishes. -/
def spinCutoffCauchyError (μ : Measure K) [IsFiniteMeasure μ] : C(K,ℂ) →L[ℂ] C(L,ℂ) :=
  spinCompactKernelOperator μ (spinCutoffErrorKernel K L cut hc one)

theorem spinCutoffCauchyError_compact (μ : Measure K) [IsFiniteMeasure μ] :
    IsCompactOperator (spinCutoffCauchyError K L cut hc one μ) :=
  spinCompactKernelOperator_isCompact _ _

theorem spinCutoffCauchyError_apply (μ : Measure K) [IsFiniteMeasure μ] (f : C(K,ℂ)) (z : L) :
    spinCutoffCauchyError K L cut hc one μ f z =
      spinDbar cut z * ((Real.pi:ℂ)⁻¹ * ∫ w : K,(z.val-w.val)⁻¹*f w ∂μ) := by
  let k := spinCutoffErrorKernel K L cut hc one
  have inte : Integrable (fun w=>f w • k w) μ := (f.continuous.smul k.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  change (ContinuousMap.evalCLM ℂ z) (∫ w,f w • k w ∂μ) = _
  rw [← ContinuousLinearMap.integral_comp_comm _ inte,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with w
  change f w*((Real.pi:ℂ)⁻¹*spinDbar cut z*(z.val-w.val)⁻¹) = _
  ring

/-- Exact local parametrix identity with a proved compact error operator and
canonical plane Lebesgue measure. The input is only the actual supported data. -/
theorem spinCutoffCauchyParametrix_formula (f : ℂ → ℂ) (hf : ContDiff ℝ 1 f)
    (supp : Function.support f ⊆ K) (z : L) :
    let μ := (volume : Measure ℂ).comap ((↑) : K → ℂ)
    letI := spinCauchy_source_measure_finite K
    spinDbar (fun w=>cut w*spinCauchyTransform f w) z =
      f z + spinCutoffCauchyError K L cut hc one μ ⟨fun w : K=>f w,hf.continuous.comp continuous_subtype_val⟩ z := by
  intro μ
  have : IsFiniteMeasure μ := spinCauchy_source_measure_finite K
  have hk : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have compact := HasCompactSupport.of_support_subset_isCompact hk supp
  have fixed : cut z*f z=f z := by
    by_cases az : f z=0
    · simp [az]
    · rw [(one _ (supp az)).self_of_nhds,one_mul]
  rw [spinDbar_product (hc.differentiable one_ne_zero _) ((spinCauchyTransform_contDiff (n:=1) f hf compact).differentiable one_ne_zero _),
    spinCauchyTransform_right_inverse f hf compact,fixed,spinCutoffCauchyError_apply]
  congr 1
  rw [mul_comm]
  congr 1
  unfold spinCauchyTransform
  rw [convolution_eq_swap]
  congr 1
  change (∫ w : ℂ,(z.val-w)⁻¹*f w) = (∫ w : K,(z.val-w.val)⁻¹*f w ∂(volume.comap ((↑) : K → ℂ)))
  rw [integral_subtype_comap hk.measurableSet (fun w=>(z.val-w)⁻¹*f w)]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [Function.notMem_support.mp (fun h=>hx (supp h)),mul_zero]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCutoffCauchyError_compact
#print axioms TwoAxisHelicoid.Paper.spinCutoffCauchyParametrix_formula
