import TwoAxisHelicoid.PaperNoncompactPotentialCutoffGreen
import TwoAxisHelicoid.PlaneBilinearLaplacian

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Function MeasureTheory Manifold Complex
open scoped Manifold Topology ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Pullback of the intrinsic Green flux to one actual conformal surface
parameter. The coordinate-area factor compensates the inverse metric. -/
theorem conformal_parameter_weighted_green_flux {M:Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {f h:M→ℝ} (hf:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f) (hh:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ h)
    (q:ℂ→M) (z:ℂ) (dq:MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) q z)
    (onto:Surjective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) q z))
    (scale:ℝ) (metric:∀ u v:ℂ,
      g.inner (q z) ((mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) q z) u) ((mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) q z) v) =
        scale * inner ℝ u v) :
    scale * tangentSectionAction (I:=𝓘(ℝ,ℂ)) (gradG g ⟨_,hh⟩) f (q z) =
      planePartial 1 (f ∘ q) z * planePartial 1 (h ∘ q) z +
      planePartial I (f ∘ q) z * planePartial I (h ∘ q) z := by
  let D := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) q z
  have chain (j:M→ℝ) (sj:ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ j) (v:ℂ):
      planePartial v (j ∘ q) z = mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) j (q z) (D v) := by
    have m := mfderiv_comp z (sj.mdifferentiableAt (by simp)) dq
    rw [mfderiv_eq_fderiv] at m
    exact congrArg (fun B:ℂ→L[ℝ]ℝ=>B v) m
  obtain ⟨w₀,hw⟩:=onto (gradFun g h (q z))
  let w:ℂ:=w₀
  have wi:D w=gradFun g h (q z):=hw
  have coords (v:ℂ):planePartial v (h ∘ q) z = scale * inner ℝ w v := by
    rw [chain h hh,←inner_gradFun g h (q z),←wi]
    exact metric w v
  have act : tangentSectionAction (I:=𝓘(ℝ,ℂ)) (gradG g ⟨_,hh⟩) f (q z) =
      planePartial w (f ∘ q) z := by
    exact (congrArg (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) f (q z)) wi.symm).trans (chain f hf w).symm
  have split : planePartial w (f ∘ q) z =
      w.re * planePartial 1 (f ∘ q) z + w.im * planePartial I (f ∘ q) z := by
    unfold planePartial
    conv_lhs => rw [show w=w.re • (1:ℂ)+w.im • I by simp,map_add,map_smul,map_smul]
    rfl
  rw [act,split,coords,coords]
  simp only [Complex.inner,Complex.mul_re,Complex.one_re,Complex.one_im,
    Complex.I_re,Complex.I_im,Complex.conj_re,Complex.conj_im]
  ring

end TwoAxisHelicoid.Paper
