import TwoAxisHelicoid.PlanarCurvatureAlgebra
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Submanifold.Gauss
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Euclidean.Curvature
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Curvature.Algebraic.TensorMetric

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Bundle Manifold Complex
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
  DifferentialGeometry.Geometry.Curvature

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The actual Gauss equation in flat Euclidean space, with the actual
zero trace of the second fundamental form. In an orthonormal frame this
is the minimal-surface identity `K = -|A|²/2`. -/
theorem euclidean_zero_mean_gauss_numerator
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {f : M → E}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E) ∞ f)
    (isometric : ∀ (x : M) (u v : TangentSpace 𝓘(ℝ,ℂ) x),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) f x u)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) f x v)=g.inner x u v)
    (x : M) (u v : TangentSpace 𝓘(ℝ,ℂ) x)
    (zeroMean : secondFundamentalFormAmbientAt g (euclideanMetric (E := E)) f x u u+
      secondFundamentalFormAmbientAt g (euclideanMetric (E := E)) f x v v=0) :
    metricRm04StandardAt g x u v v u=
      -‖secondFundamentalFormAmbientAt g (euclideanMetric (E := E)) f x u u‖^2-
       ‖secondFundamentalFormAmbientAt g (euclideanMetric (E := E)) f x u v‖^2 := by
  have metric : ∀ (a : M) (b c : TangentSpace 𝓘(ℝ,ℂ) a),
      (euclideanMetric (E := E)).inner (f a)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) f a b)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) f a c)=g.inner a b c := isometric
  have equation := gauss_equation_of_inner_map smooth metric x u v v u
  have flat : metricRm04StandardAt (euclideanMetric (E := E)) (f x)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) f x u) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) f x v)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) f x v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) f x u)=0 := by
    rw [metricRm04StandardAt_apply,euclideanMetric_metricRm04At_eq_zero]
    rfl
  have diagonal : secondFundamentalFormAmbientAt g (euclideanMetric (E := E)) f x v v=
      -secondFundamentalFormAmbientAt g (euclideanMetric (E := E)) f x u u :=
    eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using zeroMean)
  have symmetric := secondFundamentalFormAmbientAt_symmetric g (euclideanMetric (E := E))
    (smooth.contMDiffAt.of_le (by norm_num : (2 : ℕ∞ω)≤∞)) v u
  rw [flat,zero_add,diagonal,symmetric] at equation
  simpa only [map_neg,euclideanMetric_inner,real_inner_self_eq_norm_sq] using equation

/-- Zero mean curvature in a spanning two-dimensional frame implies
nonpositive curvature for every actual tangent two-plane. The curvature
tensor and second fundamental form are computed from `g` and `f`. -/
theorem euclidean_zero_mean_nonpositive_curvature
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {f : M → E}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E) ∞ f)
    (isometric : ∀ (x : M) (u v : TangentSpace 𝓘(ℝ,ℂ) x),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) f x u)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) f x v)=g.inner x u v)
    (x : M) (frame : ℂ ≃L[ℝ] TangentSpace 𝓘(ℝ,ℂ) x)
    (zeroMean : secondFundamentalFormAmbientAt g (euclideanMetric (E := E)) f x
        (frame 1) (frame 1)+
      secondFundamentalFormAmbientAt g (euclideanMetric (E := E)) f x
        (frame I) (frame I)=0)
    (v w : TangentSpace 𝓘(ℝ,ℂ) x) : metricRm04StandardAt g x v w w v≤0 := by
  let B := fun a b c d : ℂ => metricRm04StandardAt g x (frame a) (frame b) (frame c) (frame d)
  have actualForm : IsAlgCurvForm (metricRm04StandardAt g x) :=
    mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)
  have algebraic : IsAlgCurvForm B := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro a₁ a₂ c d e
      dsimp only [B]
      rw [map_add,actualForm.add_left]
    · intro r a c d e
      dsimp only [B]
      rw [map_smul,actualForm.smul_left]
    · intro a c d e
      exact actualForm.anti_first _ _ _ _
    · intro a c d e
      exact actualForm.anti_last _ _ _ _
    · intro a c d e
      exact actualForm.bianchi _ _ _ _
  have base : B 1 I I 1≤0 := by
    dsimp only [B]
    rw [euclidean_zero_mean_gauss_numerator g smooth isometric x _ _ zeroMean]
    exact sub_nonpos.mpr (le_trans (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _))
  obtain ⟨a,rfl⟩ := frame.surjective v
  obtain ⟨b,rfl⟩ := frame.surjective w
  change B a b b a≤0
  rw [planar_curvature_numerator_determinant algebraic]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) base

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.euclidean_zero_mean_gauss_numerator
#print axioms TwoAxisHelicoid.euclidean_zero_mean_nonpositive_curvature
