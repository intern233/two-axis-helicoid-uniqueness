import TwoAxisHelicoid.SurfacePositiveDilation

set_option autoImplicit false
namespace TwoAxisHelicoid
open Set Function Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- Actual spatial differential under dilation and translation, stated
in the Euclidean vector space to avoid tangent-norm instance ambiguity. -/
theorem positive_surface_dilation_differential
    {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (a : ℝ) (c : Fin 3 → ℝ) (p : M) (v : TangentSpace 𝓘(ℝ,ℂ) p) :
    (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace)
      (coordinateToEuclidean ∘ (fun q => a • (Y q-c))) p v : SurfaceEuclideanSpace)=
      a • (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v : SurfaceEuclideanSpace) := by
  let f := coordinateToEuclidean ∘ Y
  have differentiable := ((coordinateToEuclidean.contMDiff.comp smooth).mdifferentiable (by simp)) p
  have equality : coordinateToEuclidean ∘ (fun q => a • (Y q-c))=
      a • (f-fun _ => coordinateToEuclidean c) := by
    funext q
    simp only [Function.comp_apply,Pi.smul_apply,Pi.sub_apply,map_smul,map_sub,f]
  have differential :
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace)
        (coordinateToEuclidean ∘ (fun q => a • (Y q-c))) p : ℂ →L[ℝ] SurfaceEuclideanSpace)=
      a • (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) f p : ℂ →L[ℝ] SurfaceEuclideanSpace) := by
    rw [equality,const_smul_mfderiv (differentiable.sub mdifferentiableAt_const),
      mfderiv_sub differentiable mdifferentiableAt_const,mfderiv_const]
    change a • ((mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) f p :
      ℂ →L[ℝ] SurfaceEuclideanSpace)-0)=_
    rw [sub_zero]
  exact congrArg (fun D : ℂ →L[ℝ] SurfaceEuclideanSpace => D (v:ℂ)) differential

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.positive_surface_dilation_differential
