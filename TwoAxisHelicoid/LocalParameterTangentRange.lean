import TwoAxisHelicoid.FiniteImmersedGaussChart

set_option autoImplicit false
namespace TwoAxisHelicoid
open Function Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [IsManifold 𝓘(ℝ,ℂ) ∞ M] in
/-- An actual local diffeomorphism spans every original tangent
direction. This uses its manifold differential, not an inverse spatial
embedding. -/
theorem local_parameter_spans_tangent
    {f : M → E} (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E) ∞ f)
    {s : ℂ → M} {z : ℂ} (localMap : IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ s z)
    (v : TangentSpace 𝓘(ℝ,ℂ) (s z)) :
    ∃ w : ℂ,fderiv ℝ (f ∘ s) z w=mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) f (s z) v := by
  obtain ⟨w,hw⟩ := (localMap.mfderivToContinuousLinearEquiv (by simp)).surjective v
  change mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) s z w=v at hw
  refine ⟨w,?_⟩
  have chain := mfderiv_comp z (smooth.mdifferentiable (by simp) _)
    (localMap.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at chain
  change fderiv ℝ (f ∘ s) z=
    (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) f (s z) : ℂ →L[ℝ] E).comp
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) s z : ℂ →L[ℝ] ℂ) at chain
  have along := congrArg (fun D : ℂ →L[ℝ] E => D (w:ℂ)) chain
  change fderiv ℝ (f ∘ s) z (w:ℂ)=
    (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) f (s z) : ℂ →L[ℝ] E)
      ((mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) s z : ℂ →L[ℝ] ℂ) (w:ℂ)) at along
  change (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) s z : ℂ →L[ℝ] ℂ) (w:ℂ)=(v:ℂ) at hw
  rw [hw] at along
  exact along

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.local_parameter_spans_tangent
