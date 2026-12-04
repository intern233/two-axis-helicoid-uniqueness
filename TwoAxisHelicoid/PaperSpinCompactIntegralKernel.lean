import TwoAxisHelicoid.PaperSpinCauchyTransform
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.ContinuousMap.Compact

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology MeasureTheory Metric
open scoped Topology Pointwise

variable {K X : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℂ X] [IsScalarTower ℝ ℂ X] [CompleteSpace X]
variable (μ : Measure K) [IsFiniteMeasure μ] (k : C(K,X))

omit [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X] [CompleteSpace X] in
private theorem spinCompactKernel_integrable (f : C(K,ℂ)) : Integrable (fun w=>f w • k w) μ :=
  (f.continuous.smul k.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Operator f ↦ ∫ f(w)k(w)dμ(w) with a continuous Banach-valued kernel on a
compact space. The target may itself be a space of continuous chart sections. -/
def spinCompactKernelOperator : C(K,ℂ) →L[ℂ] X := by
  let T : C(K,ℂ) →ₗ[ℂ] X := {
    toFun := fun f=>∫ w,f w • k w ∂μ
    map_add' := by
      intro f g
      simp only [ContinuousMap.add_apply,add_smul,integral_add (spinCompactKernel_integrable μ k f)
        (spinCompactKernel_integrable μ k g)]
    map_smul' := by
      intro c f
      simp only [ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply]
      rw [← integral_smul]
      apply integral_congr_ae
      exact ae_of_all _ (fun w=>mul_smul c (f w) (k w)) }
  apply T.mkContinuous (‖k‖*μ.real univ)
  intro f
  have bound : ∀ᵐ w ∂μ,‖f w • k w‖ ≤ ‖f‖*‖k‖ :=
    ae_of_all _ (fun w=>(norm_smul_le _ _).trans (mul_le_mul (f.norm_coe_le_norm w) (k.norm_coe_le_norm w)
      (norm_nonneg _) (norm_nonneg _)))
  exact (norm_integral_le_of_norm_le_const bound).trans_eq (by ring)

/-- The operator with continuous kernel is compact in the operator norm topology.
The integral of every member of the unit ball lies in the scaled closed convex
hull of a single compact subset of the complete target space. -/
theorem spinCompactKernelOperator_isCompact : IsCompactOperator (spinCompactKernelOperator μ k) := by
  by_cases zero : μ=0
  · subst μ
    have eq : spinCompactKernelOperator 0 k = 0 := by
      apply ContinuousLinearMap.ext
      intro f
      change (∫ w, f w • k w ∂(0 : Measure K)) = 0
      simp
    rw [eq]
    exact isCompactOperator_zero
  have : NeZero μ := ⟨zero⟩
  let B := closedBall (0:ℂ) 1 • Set.range k
  have cB : IsCompact B := (isCompact_closedBall _ _).smul_set (isCompact_range k.continuous)
  let C := closure (convexHull ℝ B)
  have comp : IsCompact C := cB.totallyBounded.convexHull.closure.isCompact_of_isClosed isClosed_closure
  apply (isCompactOperator_iff_image_closedBall_subset_compact (spinCompactKernelOperator μ k).toLinearMap zero_lt_one).2
  refine ⟨(μ.real univ) • C,comp.smul _,?_⟩
  rintro _ ⟨f,hf,rfl⟩
  have point (w : K) : f w • k w ∈ B :=
    Set.smul_mem_smul (mem_closedBall_zero_iff.mpr ((f.norm_coe_le_norm w).trans (mem_closedBall_zero_iff.mp hf))) ⟨w,rfl⟩
  have avg : (⨍ w,f w • k w ∂μ) ∈ C := (convex_convexHull ℝ B).closure.average_mem isClosed_closure
    (ae_of_all _ (fun w=>subset_closure (subset_convexHull ℝ B (point w)))) (spinCompactKernel_integrable μ k f)
  exact ⟨_,avg,measure_smul_average μ _⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCompactKernelOperator
#print axioms TwoAxisHelicoid.Paper.spinCompactKernelOperator_isCompact
