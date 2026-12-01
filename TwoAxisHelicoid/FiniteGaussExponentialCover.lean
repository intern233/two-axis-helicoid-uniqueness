import TwoAxisHelicoid.FiniteExponentialPathLift
import TwoAxisHelicoid.FiniteGaussRadialLength

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

/-- The finite exponential image contains every sufficiently short
finite-Gauss radial patch. Path lifting proves this without a globally
injective exponential chart. -/
theorem finite_gauss_patch_in_exponential_image
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {f : M → EuclideanSpace ℝ (Fin 3)}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞ f)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) f p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) f p w)=g.inner p v w)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    {G : ℂ → ℂ} {X : ℂ → Fin 3 → ℝ} {r B ρ R : ℝ}
    (nonnegativeB : 0≤B) (small : ρ < r) (short : ((1+B^2)/2)*ρ < R)
    (normalDomain : ∀ z∈ball (0:ℂ) R,normalFrame g (Φ 0) z∈expDomain g (Φ 0))
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v≤0)
    (domain : ball (0:ℂ) r ⊆ Φ.source)
    (analytic : AnalyticOnNhd ℂ G (ball (0:ℂ) r))
    (bound : ∀ z∈ball (0:ℂ) r,‖G z‖≤B)
    (derivative : ∀ z∈ball (0:ℂ) r,HasFDerivAt X (nullRealDerivative (finiteGaussTriple (G z) 1)) z)
    (same : ∀ z∈ball (0:ℂ) r,f (Φ z)=coordinateToEuclidean (X z)) :
    Φ '' closedBall (0:ℂ) ρ ⊆ framedExpMap g (Φ 0) '' ball (0:ℂ) R := by
  rintro _ ⟨z,hz,rfl⟩
  have inside : z∈ball (0:ℂ) r := closedBall_subset_ball small hz
  obtain ⟨smoothCurve,length⟩ := finite_gauss_radial_curve_length g smooth isometric Φ
    nonnegativeB domain analytic bound derivative same inside
  let L := ((1+B^2)/2)*‖z‖
  have positiveL : 0≤L := by dsimp [L]; positivity
  have smallL : L<R :=
    (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) (by positivity)).trans_lt short
  obtain ⟨η,_,_,range,equal⟩ := finite_exponential_short_curve_lift g (Φ 0) positiveL smallL
    zero_le_one normalDomain nonpositive smoothCurve (by simp only [zero_smul]) length
  refine ⟨η 1,closedBall_subset_ball smallL (range (right_mem_Icc.mpr zero_le_one)),?_⟩
  simpa only [one_smul] using equal 1 (right_mem_Icc.mpr zero_le_one)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.finite_gauss_patch_in_exponential_image
