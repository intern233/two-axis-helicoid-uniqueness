import TwoAxisHelicoid.GaussianCurvatureCoordinates
import TwoAxisHelicoid.IntrinsicJacobiPartialChart
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Curvature.Naturality.Pullback.PartialDiffeomorph

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Bundle Manifold Set
open scoped ContDiff Manifold Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry
  DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M]

/-- The actual two-dimensional curvature tensor is Gaussian curvature
times the metric Gram determinant, in any tangent pair. -/
theorem surface_curvature_pair
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    (v w : TangentSpace 𝓘(ℝ,ℂ) p) :
    metricRm04StandardAt g p v w w v =
      (g.inner p v v*g.inner p w w-(g.inner p v w)^2)*surfaceGaussianCurvature g p := by
  let frame := normalFrame g p
  let a := frame.symm v
  let b := frame.symm w
  let B := fun u v w t : ℂ => metricRm04StandardAt g p (frame u) (frame v) (frame w) (frame t)
  have actualForm : IsAlgCurvForm (metricRm04StandardAt g p) :=
    mem_algebraicCurvatureTensorSubmodule.mp (metricRm04At_mem_algebraicCurvatureTensorSubmodule g p)
  have algebraic : IsAlgCurvForm B := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro u₁ u₂ v w t
      dsimp only [B]
      rw [map_add,actualForm.add_left]
    · intro r u v w t
      dsimp only [B]
      rw [map_smul,actualForm.smul_left]
    · intro u v w t
      exact actualForm.anti_first _ _ _ _
    · intro u v w t
      exact actualForm.anti_last _ _ _ _
    · intro u v w t
      exact actualForm.bianchi _ _ _ _
  have gram (u v : TangentSpace 𝓘(ℝ,ℂ) p) :
      g.inner p u v=inner ℝ (frame.symm u) (frame.symm v) := by
    rw [←normalFrame_inner g p]
    simp only [frame,ContinuousLinearEquiv.apply_symm_apply]
  have numerator := planar_curvature_numerator_determinant algebraic a b
  change metricRm04StandardAt g p (frame a) (frame b) (frame b) (frame a)=
    (a.re*b.im-a.im*b.re)^2*surfaceGaussianCurvature g p at numerator
  have ha : frame a=v := frame.apply_symm_apply v
  have hb : frame b=w := frame.apply_symm_apply w
  rw [ha,hb] at numerator
  rw [gram,gram,gram,complex_inner_gram_determinant]
  exact numerator

/-- Gaussian curvature in a genuine partial chart is the actual
curvature at its image point, with the induced chart metric. -/
theorem partialChartMetric_gaussian_curvature
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    {U : TopologicalSpace.Opens ℂ} (within : (U : Set ℂ) ⊆ Φ.source) (q : U) :
    surfaceGaussianCurvature (partialChartMetric g Φ within) q =
      surfaceGaussianCurvature g (Φ q) := by
  let W : TopologicalSpace.Opens M := ⟨Φ '' (U : Set ℂ),image_opens_isOpen Φ within⟩
  let Ψ := DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo Φ within
  let _ : IsManifold 𝓘(ℝ,ℂ) 1 U := IsManifold.of_le (n := ∞) (by decide)
  let _ : IsManifold 𝓘(ℝ,ℂ) 1 W := IsManifold.of_le (n := ∞) (by decide)
  let h := partialChartMetric g Φ within
  let D : ℂ →L[ℝ] TangentSpace 𝓘(ℝ,ℂ) (Φ q) := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ (q:ℂ)
  let frame := normalFrame h q
  have curvature (v w : ℂ) : metricRm04StandardAt h q v w w v=
      metricRm04StandardAt g (Φ q) (D v) (D w) (D w) (D v) := by
    change metricRm04StandardAt (Diffeomorph.pullbackMetricCross (g.restrictOpen W) Ψ) q v w w v=_
    have first := metricRm04Standard_pullbackCross (g.restrictOpen W) Ψ q v w w v
    have second := metricRm04StandardAt_restrictOpen g W (Ψ q)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Ψ q v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Ψ q w)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Ψ q w) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Ψ q v)
    have combined := first.trans second
    simp only [mfderiv_subtype_val_apply] at combined
    have derivative (u : ℂ) : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Ψ q u=D u :=
      DifferentialGeometry.PartialDiffeomorph.mfderiv_toOpensDiffeo Φ within q u
    erw [derivative,derivative] at combined
    exact combined
  have metric (u v : ℂ) : g.inner (Φ q) (D (frame u)) (D (frame v))=inner ℝ u v := by
    exact (partialChartMetric_inner g Φ within q (frame u) (frame v)).symm.trans
      (normalFrame_inner h q u v)
  change metricRm04StandardAt h q (frame 1) (frame I) (frame I) (frame 1)=_
  erw [curvature,surface_curvature_pair,metric,metric,metric]
  have determinant : inner ℝ (1:ℂ) 1*inner ℝ I I-(inner ℝ (1:ℂ) I)^2=1 := by
    rw [complex_inner_gram_determinant]
    norm_num
  rw [determinant,one_mul]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.partialChartMetric_gaussian_curvature
