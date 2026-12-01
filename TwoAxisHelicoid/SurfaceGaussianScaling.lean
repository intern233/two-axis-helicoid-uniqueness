import TwoAxisHelicoid.GaussianCurvatureCoordinates
import TwoAxisHelicoid.SurfaceJacobiScaling
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Curvature.Metric.Scaling

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M]

/-- The two-dimensional curvature numerator is its actual Gram
determinant times Gaussian curvature, in every tangent frame. -/
theorem surface_curvature_numerator_eq_gram
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    (v w : TangentSpace 𝓘(ℝ,ℂ) p) :
    metricRm04StandardAt g p v w w v=
      (g.inner p v v*g.inner p w w-(g.inner p v w)^2)*surfaceGaussianCurvature g p := by
  let frame := normalFrame g p
  let B := fun a b c d : ℂ => metricRm04StandardAt g p (frame a) (frame b) (frame c) (frame d)
  have actual : IsAlgCurvForm (metricRm04StandardAt g p) :=
    mem_algebraicCurvatureTensorSubmodule.mp (metricRm04At_mem_algebraicCurvatureTensorSubmodule g p)
  have algebraic : IsAlgCurvForm B := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro a₁ a₂ b c d
      dsimp only [B]
      rw [map_add,actual.add_left]
    · intro r a b c d
      dsimp only [B]
      rw [map_smul,actual.smul_left]
    · intro a b c d
      exact actual.anti_first _ _ _ _
    · intro a b c d
      exact actual.anti_last _ _ _ _
    · intro a b c d
      exact actual.bianchi _ _ _ _
  obtain ⟨a,rfl⟩ := frame.surjective v
  obtain ⟨b,rfl⟩ := frame.surjective w
  rw [show g.inner p (frame a) (frame a)=inner ℝ a a from normalFrame_inner g p a a,
    show g.inner p (frame b) (frame b)=inner ℝ b b from normalFrame_inner g p b b,
    show g.inner p (frame a) (frame b)=inner ℝ a b from normalFrame_inner g p a b,
    complex_inner_gram_determinant]
  exact planar_curvature_numerator_determinant algebraic a b

/-- Gaussian curvature has the inverse scaling of the actual metric.
The normal frame is arbitrary and its change is handled by the Gram
identity, rather than assuming compatible choices of orthonormal bases. -/
theorem surface_gaussian_curvature_scale
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {c : ℝ} (positive : 0<c) (p : M) :
    surfaceGaussianCurvature (scaleMetric c positive g) p=c⁻¹*surfaceGaussianCurvature g p := by
  let h := scaleMetric c positive g
  let v := normalFrame h p 1
  let w := normalFrame h p I
  have vv : c*g.inner p v v=1 := by
    change h.inner p v v=1
    rw [normalFrame_inner]
    norm_num [real_inner_eq_re_inner]
  have ww : c*g.inner p w w=1 := by
    change h.inner p w w=1
    rw [normalFrame_inner]
    norm_num [real_inner_eq_re_inner]
  have vw : c*g.inner p v w=0 := by
    change h.inner p v w=0
    rw [normalFrame_inner]
    norm_num [real_inner_eq_re_inner]
  have valueV : g.inner p v v=c⁻¹ := by apply (mul_left_cancel₀ positive.ne'); simpa only [mul_inv_cancel₀ positive.ne'] using vv
  have valueW : g.inner p w w=c⁻¹ := by apply (mul_left_cancel₀ positive.ne'); simpa only [mul_inv_cancel₀ positive.ne'] using ww
  have valueCross : g.inner p v w=0 := (mul_eq_zero.mp vw).resolve_left positive.ne'
  change metricRm04StandardAt (scaleMetric c positive g) p v w w v=_
  rw [metricRmStandard_scale,surface_curvature_numerator_eq_gram,valueV,valueW,valueCross]
  field_simp
  ring

theorem surface_nonpositive_curvature_scale
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {c : ℝ} (positive : 0<c)
    (nonpositive : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      g.inner p (riemannOp (LeviCivita g) p v w w) v≤0)
    (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p) :
    (scaleMetric c positive g).inner p
      (riemannOp (LeviCivita (scaleMetric c positive g)) p v w w) v≤0 := by
  rw [riemannOp_scaleMetric,scaleMetric_inner]
  exact mul_nonpos_of_nonneg_of_nonpos positive.le (nonpositive p v w)

variable [SigmaCompactSpace M]

/-- Actual stability for the geometric Gaussian Jacobi potential is
preserved by a positive metric dilation. -/
theorem surface_gaussian_stability_scale
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {c : ℝ} (positive : 0<c)
    (stable : ∀ f : M → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g (fun p => -2*surfaceGaussianCurvature g p) f)
    {f : M → ℝ} (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f) (compact : HasCompactSupport f) :
    0 ≤ intrinsicJacobiEnergy (scaleMetric c positive g)
      (fun p => -2*surfaceGaussianCurvature (scaleMetric c positive g) p) f := by
  have potential : (fun p => -2*surfaceGaussianCurvature (scaleMetric c positive g) p)=
      (fun p => c⁻¹*(-2*surfaceGaussianCurvature g p)) := by
    funext p
    rw [surface_gaussian_curvature_scale]
    ring
  rw [potential,surface_intrinsicJacobiEnergy_scale]
  exact stable f smooth compact

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.surface_gaussian_stability_scale
