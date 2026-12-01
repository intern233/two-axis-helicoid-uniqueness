import TwoAxisHelicoid.LocalDiffeomorphContinuousPartition
import TwoAxisHelicoid.LocalDiffeomorphFiberContinuous
import TwoAxisHelicoid.LocalDiffeomorphFiberAlgebra
import TwoAxisHelicoid.FiberSumChartIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Manifold ContDiff Topology BigOperators TwoAxisHelicoid.PlateauOperators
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

/-- An arbitrary actual local isometry preserves integrals when all
inverse branches are counted. A finite continuous decomposition of each
compact support proves the formula without global injectivity,
properness, or an assumed change-of-variables identity. -/
theorem localDiffeomorphFiberSum_continuous_integral
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (h : SmoothRiemannianMetric 𝓘(ℝ,ℂ) N)
    {F : M → N} (localF : IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F)
    (isometric : ∀ x,∀ v w : TangentSpace 𝓘(ℝ,ℂ) x,g.inner x v w=
      h.inner (F x) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F x v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F x w))
    {u : M → ℝ} (smooth : Continuous u)
    (compact : HasCompactSupport u) :
    (∫ y,localDiffeomorphFiberSum F u y ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := N) h)=
      ∫ x,u x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g := by
  classical
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := N) h) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts h
  obtain ⟨s,Φ,v,same,data,sum⟩ := local_diffeomorph_continuous_compact_decomposition localF smooth compact
  have branchMetric (i : s) (x : M) (hx : x∈(Φ i).source) (a b : TangentSpace 𝓘(ℝ,ℂ) x) :
      g.inner x a b=h.inner (Φ i x)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ i) x a) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ i) x b) := by
    have germ : F=ᶠ[𝓝 x] (Φ i : M → N) :=
      Filter.eventuallyEq_of_mem ((Φ i).open_source.mem_nhds hx) (same i)
    have derivative := germ.mfderiv_eq (I := 𝓘(ℝ,ℂ)) (I' := 𝓘(ℝ,ℂ))
    have actual := isometric x a b
    rw [derivative,germ.self_of_nhds] at actual
    exact actual
  have integrable (i : s) : Integrable (v i)
      (riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) :=
    (data i).1.integrable_of_hasCompactSupport (data i).2.1
  have integrableFiber (i : s) : Integrable (localDiffeomorphFiberSum F (v i))
      (riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := N) h) :=
    (localDiffeomorphFiberSum_continuous localF (data i).1 (data i).2.1).integrable_of_hasCompactSupport
      (localDiffeomorphFiberSum_compact localF.isLocalHomeomorph.continuous (data i).2.1)
  have split : u=(fun x => ∑ i,v i x) := funext fun x => (sum x).symm
  have fiberSplit : localDiffeomorphFiberSum F u=(fun y => ∑ i,localDiffeomorphFiberSum F (v i) y) := by
    funext y
    rw [split]
    exact localDiffeomorphFiberSum_sum localF.isLocalHomeomorph Finset.univ v (fun i _ => (data i).2.1) y
  rw [fiberSplit,integral_finsetSum Finset.univ (fun i _ => integrableFiber i),split,
    integral_finsetSum Finset.univ (fun i _ => integrable i)]
  apply Finset.sum_congr rfl
  intro i _
  exact localDiffeomorphFiberSum_chart_integral g h (Φ i) (same i) (branchMetric i)
    ((subset_tsupport (v i)).trans (data i).2.2)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.localDiffeomorphFiberSum_continuous_integral
