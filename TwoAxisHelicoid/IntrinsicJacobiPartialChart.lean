import TwoAxisHelicoid.IntrinsicJacobiRestriction
import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.PartialDiffeomorph.Opens

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance (U : TopologicalSpace.Opens M) : SigmaCompactSpace U := by
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact ℂ M
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ,ℂ)
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  infer_instance

private local instance (U : TopologicalSpace.Opens ℂ) : SigmaCompactSpace U := by
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  infer_instance

/-- The actual induced metric in a partial smooth coordinate chart. -/
def partialChartMetric (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    {U : TopologicalSpace.Opens ℂ} (within : (U : Set ℂ)⊆Φ.source) :
    SmoothRiemannianMetric 𝓘(ℝ,ℂ) U :=
  Diffeomorph.pullbackMetricCross
    (g.restrictOpen ⟨Φ '' (U : Set ℂ),image_opens_isOpen Φ within⟩)
    (DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo Φ within)

omit [SigmaCompactSpace M] in
/-- Coordinate coefficients are the actual pullback by the derivative;
there is no independent metric supplied as chart data. -/
theorem partialChartMetric_inner (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    {U : TopologicalSpace.Opens ℂ} (within : (U : Set ℂ)⊆Φ.source)
    (x : U) (v w : ℂ) :
    (partialChartMetric g Φ within).inner x v w=
      g.inner (Φ x) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ (x:ℂ) v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ (x:ℂ) w) := by
  let W : TopologicalSpace.Opens M := ⟨Φ '' (U : Set ℂ),image_opens_isOpen Φ within⟩
  let Ψ := DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo Φ within
  exact (Diffeomorph.pullbackMetricCross_inner (g.restrictOpen W) Ψ x v w).trans
    (congrArg₂ (fun a b => g.inner (Φ x) a b)
      (DifferentialGeometry.PartialDiffeomorph.mfderiv_toOpensDiffeo Φ within x v)
      (DifferentialGeometry.PartialDiffeomorph.mfderiv_toOpensDiffeo Φ within x w))

/-- Intrinsic stability supplies stability in every genuine partial
chart. The test is transported and extended by zero on the surface;
chart stability is derived rather than separately assumed. -/
theorem intrinsic_jacobi_stability_partialChart
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (V : M → ℝ)
    (stable : ∀ f : M → ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g V f)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    {U : TopologicalSpace.Opens ℂ} (within : (U : Set ℂ)⊆Φ.source)
    {u : U → ℝ} (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ u)
    (compact : HasCompactSupport u) :
    0 ≤ intrinsicJacobiEnergy (partialChartMetric g Φ within)
      (fun x : U => V (Φ x)) u := by
  let W : TopologicalSpace.Opens M := ⟨Φ '' (U : Set ℂ),image_opens_isOpen Φ within⟩
  let Ψ := DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo Φ within
  exact intrinsic_jacobi_stability_pullback (g.restrictOpen W) Ψ (V ∘ Subtype.val)
    (fun _ hs hc => intrinsic_jacobi_stability_restrictOpen g W V stable hs hc)
    smooth compact

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.intrinsic_jacobi_stability_partialChart
