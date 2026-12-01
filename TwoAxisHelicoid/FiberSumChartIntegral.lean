import TwoAxisHelicoid.FiberSumSingleChart
import TwoAxisHelicoid.PartialLocalIsometryIntegral

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Measure

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace ℂ M] [ChartedSpace ℂ N] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

theorem localDiffeomorphFiberSum_chart_integral
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (h : SmoothRiemannianMetric 𝓘(ℝ,ℂ) N)
    {F : M → N} {u : M → ℝ}
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) M N ∞)
    (same : EqOn F (Φ : M → N) Φ.source)
    (isometric : ∀ x∈Φ.source,∀ v w : TangentSpace 𝓘(ℝ,ℂ) x,g.inner x v w=
      h.inner (Φ x) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ x v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ x w))
    (support : Function.support u⊆Φ.source) :
    (∫ y,localDiffeomorphFiberSum F u y ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := N) h)=
      ∫ x,u x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g := by
  let U : TopologicalSpace.Opens M := ⟨Φ.source,Φ.open_source⟩
  have formula := funext (localDiffeomorphFiberSum_single_chart Φ same support)
  rw [formula,integral_indicator Φ.open_target.measurableSet]
  have transport := partialLocalIsometry_integral g h Φ (U := U) (fun _ hx => hx)
    isometric (fun y => u (Φ.symm y))
  have image : Φ '' (U : Set M)=Φ.target := Φ.toPartialEquiv.image_source_eq_target
  rw [image] at transport
  rw [transport]
  calc
    _ = ∫ x in Φ.source,u x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g := by
      apply setIntegral_congr_fun Φ.open_source.measurableSet
      intro x hx
      exact congrArg u (Φ.left_inv hx)
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      notMem_support.mp (fun hu => hx (support hu))

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.localDiffeomorphFiberSum_chart_integral
