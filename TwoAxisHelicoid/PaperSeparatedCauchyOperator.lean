import TwoAxisHelicoid.PaperSpinCompactIntegralKernel

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology MeasureTheory Metric
open scoped Topology ContDiff Convolution

variable (K L : Set ℂ) [CompactSpace K] [CompactSpace L] (sep : Disjoint K L)

private def separatedSpinCauchyKernel : C(K,C(L,ℂ)) := by
  let q : C(K × L,ℂ) := ⟨fun wz=> (Real.pi:ℂ)⁻¹*((wz.2.val-wz.1.val)⁻¹),by
    apply continuous_const.mul
    apply Continuous.inv₀ (by fun_prop)
    intro wz
    exact sub_ne_zero.mpr (fun e=> Set.disjoint_left.1 sep wz.1.property (e ▸ wz.2.property))⟩
  exact q.curry

/-- The Cauchy transform between two disjoint compact sets is a genuine compact
operator between their supremum-norm spaces, including for arbitrary finite
source measures. -/
def separatedSpinCauchyOperator (μ : Measure K) [IsFiniteMeasure μ] : C(K,ℂ) →L[ℂ] C(L,ℂ) :=
  spinCompactKernelOperator μ (separatedSpinCauchyKernel K L sep)

theorem separatedSpinCauchyOperator_compact (μ : Measure K) [IsFiniteMeasure μ] :
    IsCompactOperator (separatedSpinCauchyOperator K L sep μ) :=
  spinCompactKernelOperator_isCompact μ (separatedSpinCauchyKernel K L sep)

theorem separatedSpinCauchyOperator_apply (μ : Measure K) [IsFiniteMeasure μ] (f : C(K,ℂ)) (z : L) :
    separatedSpinCauchyOperator K L sep μ f z = (Real.pi:ℂ)⁻¹*∫ w : K,(z.val-w.val)⁻¹*f w ∂μ := by
  let k := separatedSpinCauchyKernel K L sep
  have inte : Integrable (fun w=>f w • k w) μ := (f.continuous.smul k.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  change (ContinuousMap.evalCLM ℂ z) (∫ w,f w • k w ∂μ) = _
  rw [← ContinuousLinearMap.integral_comp_comm _ inte,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with w
  change f w*((Real.pi:ℂ)⁻¹*(z.val-w.val)⁻¹) = _
  ring

/-- The canonical finite source measure is plane Lebesgue measure restricted to
the actual compact set and transported to its subtype. -/
theorem spinCauchy_source_measure_finite : IsFiniteMeasure ((volume : Measure ℂ).comap ((↑) : K → ℂ)) := by
  have hk : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have := IsFiniteMeasureOnCompacts.comap' (volume : Measure ℂ) (continuous_subtype_val (p:=fun z=>z∈K))
    (MeasurableEmbedding.subtype_coe hk.measurableSet)
  infer_instance

/-- On compactly supported sources the compact operator is precisely the
restriction of the same planar Cauchy transform that solves d-bar. -/
theorem separatedSpinCauchyOperator_eq_transform (f : ℂ → ℂ) (hf : Continuous f)
    (supp : Function.support f ⊆ K) (z : L) :
    let μ := (volume : Measure ℂ).comap ((↑) : K → ℂ)
    letI := spinCauchy_source_measure_finite K
    separatedSpinCauchyOperator K L sep μ ⟨fun w : K=>f w,hf.comp continuous_subtype_val⟩ z =
      spinCauchyTransform f z := by
  intro μ
  have : IsFiniteMeasure μ := spinCauchy_source_measure_finite K
  have hk : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  rw [separatedSpinCauchyOperator_apply]
  unfold spinCauchyTransform
  rw [convolution_eq_swap]
  congr 1
  change (∫ w : K, (z.val-w.val)⁻¹ * f w ∂(volume.comap ((↑) : K → ℂ))) =
    ∫ w : ℂ,(z.val-w)⁻¹*f w
  rw [integral_subtype_comap hk.measurableSet (fun w=>(z.val-w)⁻¹*f w)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [Function.notMem_support.mp (fun h=>hx (supp h)),mul_zero]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.separatedSpinCauchyOperator_compact
#print axioms TwoAxisHelicoid.Paper.separatedSpinCauchyOperator_apply
#print axioms TwoAxisHelicoid.Paper.separatedSpinCauchyOperator_eq_transform
