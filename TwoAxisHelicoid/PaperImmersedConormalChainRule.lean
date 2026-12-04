import TwoAxisHelicoid.PaperJointConjugateOperator
import TwoAxisHelicoid.SmoothImmersionLeftInverse
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped Topology ContDiff

/-- A differential law on an immersed chart descends to every actual
ambient differentiable parameter whose germ is contained in that chart. -/
theorem immersed_conormal_chain_rule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : ℂ → RawSpatialCoordinates} {F : RawSpatialCoordinates → RawSpatialCoordinates}
    {p : ℂ} (smooth : ContDiffAt ℝ ∞ Z p) (inj : Injective (fderiv ℝ Z p))
    (T : RawSpatialCoordinates →L[ℝ] RawSpatialCoordinates)
    (law : HasFDerivAt (F ∘ Z) (T.comp (fderiv ℝ Z p)) p)
    {X : E → RawSpatialCoordinates} {e : E} {D : E →L[ℝ] RawSpatialCoordinates}
    (dx : HasFDerivAt X D e) (base : X e = Z p)
    (covers : ∀ U ∈ 𝓝 p, ∀ᶠ w in 𝓝 e, X w ∈ Z '' U) :
    HasFDerivAt (F ∘ X) (T.comp D) e := by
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
  have pull := (point.symm ▸ law).comp e lift
  have fdec : F ∘ X =ᶠ[𝓝 e] (F ∘ Z) ∘ (ψ ∘ X) := spatial.fun_comp F
  have cf := pull.congr_of_eventuallyEq fdec
  apply cf.congr_fderiv
  ext1 v
  exact congrArg T (congrArg (fun B : E →L[ℝ] RawSpatialCoordinates => B v) eq)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.immersed_conormal_chain_rule

