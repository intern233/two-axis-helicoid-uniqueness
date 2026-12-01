import TwoAxisHelicoid.EuclideanMorreyNormal
import TwoAxisHelicoid.SurfaceMetricOrthonormalBasis
import TwoAxisHelicoid.IntrinsicJacobiPullback
import TwoAxisHelicoid.Vendor.Plateau.Geometry.MinimalSurface.Variation.ParamStabilityMorreyWS

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Manifold Bundle InnerProductSpace MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Topology ContDiff Manifold BigOperators

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private local instance (N : TopologicalSpace.Opens ℂ) : MeasurableSpace N := borel N
private local instance (N : TopologicalSpace.Opens ℂ) : BorelSpace N := ⟨rfl⟩
private local instance (N : TopologicalSpace.Opens ℂ) : LocallyCompactSpace N :=
  N.isOpen.locallyCompactSpace
private local instance (N : TopologicalSpace.Opens ℂ) : SigmaCompactSpace N := by infer_instance

variable {γ : freeLoop (EuclideanSpace ℝ (Fin 3))}
  {u : C(closedDisk,EuclideanSpace ℝ (Fin 3))} {U : ℂ → EuclideanSpace ℝ (Fin 3)}

/-- The actual induced metric on an open regular part of the Morrey disk. -/
def euclideanMorreyRegularMetric
    (hu : IsMorreyDisk (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) γ u)
    (extension : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) u U)
    (N : TopologicalSpace.Opens ℂ) (inside : (N : Set ℂ)⊆Metric.ball (0:ℂ) 1)
    (regular : ∀ z∈N,Function.Injective (fderiv ℝ (surfaceCartesianEquiv ∘ U) z)) :
    SmoothRiemannianMetric 𝓘(ℝ,ℂ) N :=
  euclideanMetric.pullback (fun q : N => U q)
    (euclidean_morrey_regular_restriction hu extension N inside regular).1
    (euclidean_morrey_regular_restriction hu extension N inside regular).2

/-- Actual intrinsic Jacobi stability on the regular part of the
constructed Euclidean Morrey disk. The normal, ambient curvature term,
and orthonormal frame are all supplied by the preceding proofs. -/
theorem euclidean_morrey_intrinsic_stability
    (embedded : IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γ)
    (hu : IsMorreyDisk (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) γ u)
    (extension : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) u U)
    (N : TopologicalSpace.Opens ℂ) (inside : (N : Set ℂ)⊆Metric.ball (0:ℂ) 1)
    (regular : ∀ z∈N,Function.Injective (fderiv ℝ (surfaceCartesianEquiv ∘ U) z))
    {φ : N → ℝ} (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ φ)
    (compact : HasCompactSupport φ) :
    let g := euclideanMorreyRegularMetric hu extension N inside regular
    0 ≤ intrinsicJacobiEnergy g (euclideanSecondFormNormSq g (fun q : N => U q)) φ := by
  intro g
  have restriction := euclidean_morrey_regular_restriction hu extension N inside regular
  have normal := euclidean_morrey_normal_section hu extension N inside regular
  let ν : ∀ q : N,TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) (U q) :=
    fun q => euclideanMorreyNormal U q
  have stable := hu.stability_inequality_regular_WS (by simp) embedded extension univ
    (subset_univ _) N inside restriction.1 restriction.2 (fun _ _ => by simp)
    ν normal.1 normal.2.1 normal.2.2
    φ smooth compact (surfaceMetricOrthonormalBasis g) (surfaceMetricOrthonormalBasis_inner g)
  have nonnegative := stable.2
  change 0 ≤ intrinsicJacobiEnergy g (euclideanSecondFormNormSq g (fun q : N => U q)) φ
  unfold intrinsicJacobiEnergy
  convert nonnegative using 1
  apply integral_congr_ae
  filter_upwards with q
  change normGradSqFun g φ q-euclideanSecondFormNormSq g (fun q : N => U q) q*φ q^2=
    g.inner q (gradFun g φ q) (gradFun g φ q)-φ q^2*
      ((∑ i : Fin 2,euclideanMetric.inner (U q)
        (riemannOp (Connection.LeviCivita euclideanMetric) (U q) (ν q)
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) U q (surfaceMetricOrthonormalBasis g q i))
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) U q (surfaceMetricOrthonormalBasis g q i)))
        (ν q))+
        ∑ i : Fin 2,∑ j : Fin 2,euclideanMetric.inner (U q)
          (secondFundamentalFormAmbientAt g euclideanMetric (fun p : N => U p) q
            (surfaceMetricOrthonormalBasis g q i) (surfaceMetricOrthonormalBasis g q j))
          (secondFundamentalFormAmbientAt g euclideanMetric (fun p : N => U p) q
            (surfaceMetricOrthonormalBasis g q i) (surfaceMetricOrthonormalBasis g q j)))
  simp only [euclidean_riemann_pairing_zero,Finset.sum_const_zero,zero_add]
  rw [euclideanSecondFormNormSq_eq_frame_sum g (fun q : N => U q) q]
  unfold normGradSqFun
  ring

/-- Harmonicity and conformality of the actual disk give zero mean
curvature for the induced metric, with no minimality parameter. -/
theorem euclidean_morrey_intrinsic_zero_mean
    (hu : IsMorreyDisk (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) γ u)
    (extension : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) u U)
    (N : TopologicalSpace.Opens ℂ) (inside : (N : Set ℂ)⊆Metric.ball (0:ℂ) 1)
    (regular : ∀ z∈N,Function.Injective (fderiv ℝ (surfaceCartesianEquiv ∘ U) z))
    (q : N) :
    let g := euclideanMorreyRegularMetric hu extension N inside regular
    secondFundamentalFormAmbientAt g euclideanMetric (fun p : N => U p) q
        (normalFrame g q 1) (normalFrame g q 1)+
      secondFundamentalFormAmbientAt g euclideanMetric (fun p : N => U p) q
        (normalFrame g q I) (normalFrame g q I)=0 := by
  intro g
  have metric (z : N) (v w : ℂ) :
      euclideanMetric.inner (U z)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) U z v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) U z w)=g.inner z v w := by
    change _=euclideanMetric.inner (U z)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) (fun q : N => U q) z v)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) (fun q : N => U q) z w)
    rw [mfderiv_restrict_open]
    rfl
  have mean := sum_secondFundamentalForm_orthonormal_eq_zero_WS N g euclideanMetric U
    (euclidean_morrey_regular_restriction hu extension N inside regular).1 metric q
    (hu.conformal_of_extension extension q (inside q.property))
    (hu.tension_eq_zero_of_extension extension q (inside q.property))
    (surfaceMetricOrthonormalBasis g q) (surfaceMetricOrthonormalBasis_inner g q)
  simpa only [Fin.sum_univ_two,surfaceMetricOrthonormalBasis_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one] using mean

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.euclidean_morrey_intrinsic_stability
#print axioms TwoAxisHelicoid.euclidean_morrey_intrinsic_zero_mean
