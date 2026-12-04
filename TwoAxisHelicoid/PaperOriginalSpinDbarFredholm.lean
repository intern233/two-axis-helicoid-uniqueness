import TwoAxisHelicoid.PaperOriginalSpinDbarRemainder

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Topology Filter Function Bundle
open scoped Topology Manifold ContDiff

private theorem spinApprox_comp {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (A : V →L[ℂ] X) (B : X →L[ℂ] V)
    (approx : ∀ eps : ℝ,0<eps → ∃ F : V →L[ℂ] X,F.toLinearMap.HasFiniteRange ∧ ‖A-F‖<eps)
    (eps : ℝ) (he : 0<eps) :
    ∃ F : X →L[ℂ] X,F.toLinearMap.HasFiniteRange ∧ ‖A.comp B-F‖<eps := by
  have pos : 0<‖B‖+1 := by positivity
  obtain ⟨F,fin,dev⟩ := approx (eps/(‖B‖+1)) (div_pos he pos)
  refine ⟨F.comp B,fin.comp_right B.toLinearMap,?_⟩
  rw [←ContinuousLinearMap.sub_comp]
  apply lt_of_le_of_lt ((A-F).opNorm_comp_le B)
  have bound := (lt_div_iff₀ pos).mp dev
  nlinarith [norm_nonneg (A-F)]

private theorem spinApprox_sum {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (a : I → X →L[ℂ] X)
    (ha : ∀ i,∀ eps : ℝ,0<eps → ∃ F : X →L[ℂ] X,F.toLinearMap.HasFiniteRange ∧ ‖a i-F‖<eps)
    (s : Finset I) (eps : ℝ) (he : 0<eps) :
    ∃ F : X →L[ℂ] X,F.toLinearMap.HasFiniteRange ∧ ‖(∑ i ∈ s,a i)-F‖<eps := by
  classical
  induction s using Finset.induction_on generalizing eps with
  | empty => exact ⟨0,LinearMap.HasFiniteRange.zero,by simpa using he⟩
  | @insert i s hi ih =>
    obtain ⟨F,fin,dev⟩ := ha i (eps/2) (half_pos he)
    obtain ⟨G,gfin,gdev⟩ := ih (eps/2) (half_pos he)
    refine ⟨F+G,fin.add gfin,?_⟩
    rw [Finset.sum_insert hi,add_sub_add_comm]
    exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)

/-- Norm-limit finite rank for the geometrically constructed global surface
remainder, on the closed space of compatible line-valued coefficients. -/
theorem spinDbarGlobalRemainder_approximable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {E : Y → Type*} [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] (P : SpinDbarPatchCover E) (eps : ℝ) (he : 0<eps) :
    ∃ F : spinDbarBanachSections P →L[ℂ] spinDbarBanachSections P,
      F.toLinearMap.HasFiniteRange ∧ ‖spinDbarGlobalRemainder P - F‖ < eps :=
  spinApprox_sum _ (fun i=>spinApprox_comp _ _ (spinCompactKernelOperator_approximable
    (spinDbarPlaneMeasure P i) (spinDbarGlobalRemainderKernel P i))) Finset.univ eps he

theorem originalSpinCurve_dbar_parametrix_fredholm {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {E : Y → Type*} [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] (P : SpinDbarPatchCover E) :
    (ContinuousLinearMap.id ℂ (spinDbarBanachSections P) + spinDbarGlobalRemainder P).IsFredholm :=
  spinFredholm_of_approximable_error _ (spinDbarGlobalRemainder_approximable P)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinDbarGlobalRemainder_approximable
#print axioms TwoAxisHelicoid.Paper.originalSpinCurve_dbar_parametrix_fredholm
