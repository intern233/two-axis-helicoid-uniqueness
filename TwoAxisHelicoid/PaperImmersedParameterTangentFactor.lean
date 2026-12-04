import TwoAxisHelicoid.PaperJointConjugateOperator
import TwoAxisHelicoid.SmoothImmersionLeftInverse
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped Topology ContDiff

/-- A differentiable spatial parameter contained in a regular chart has its actual differential factored through that chart. -/
theorem actual_immersed_parameter_tangent_factors {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : ℂ → RawSpatialCoordinates}
    {p : ℂ} (smooth : ContDiffAt ℝ ∞ Z p) (inj : Injective (fderiv ℝ Z p))
    {X : E → RawSpatialCoordinates} {e : E} {D : E →L[ℝ] RawSpatialCoordinates}
    (dx : HasFDerivAt X D e) (base : X e = Z p)
    (covers : ∀ U ∈ 𝓝 p, ∀ᶠ w in 𝓝 e, X w ∈ Z '' U) :
    ∃ B : E →L[ℝ] ℂ, D = (fderiv ℝ Z p).comp B := by
  obtain ⟨ψ,U,op,pu,sp,left⟩ := smooth_local_left_inverse smooth inj
  have psi : DifferentiableAt ℝ ψ (X e) := base.symm ▸ sp.differentiableAt (by simp)
  let A := (fderiv ℝ ψ (X e)).comp D
  have lift : HasFDerivAt (ψ ∘ X) A e := psi.hasFDerivAt.comp e dx
  have point : (ψ ∘ X) e = p := by rw [comp_apply,base,left p pu]
  have spatial : X =ᶠ[𝓝 e] Z ∘ (ψ ∘ X) := by
    filter_upwards [covers U (op.mem_nhds pu)] with w h
    obtain ⟨z,zu,hz⟩ := h
    simp only [comp_apply,←hz,left z zu]
  have chain := (point.symm ▸ (smooth.differentiableAt (by simp)).hasFDerivAt).comp e lift
  have eq := (chain.congr_of_eventuallyEq spatial).unique dx
  exact ⟨A,by simpa only [point] using eq.symm⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_immersed_parameter_tangent_factors
