import TwoAxisHelicoid.PartialChartCurvatureIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A continuous coordinate function on a compact chart patch is
integrable on the actual surface patch for the canonical volume. -/
theorem partialChart_integrableOn_compact_image
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    {A : Set ℂ} (compact : IsCompact A) (inside : A ⊆ Φ.source)
    {f : M → ℝ} (continuous : ContinuousOn (f ∘ Φ) A) :
    IntegrableOn f (Φ '' A) (riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) := by
  let : IsFiniteMeasureOnCompacts
      (riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have imageCompact : IsCompact (Φ '' A) :=
    compact.image_of_continuousOn (Φ.contMDiffOn_toFun.continuousOn.mono inside)
  have target : Φ '' A ⊆ Φ.target := by
    rintro _ ⟨z,hz,rfl⟩
    exact Φ.map_source (inside hz)
  have leftInverse {z : ℂ} (hz : z∈Φ.source) : Φ.symm (Φ z)=z := Φ.left_inv' hz
  have maps : MapsTo (Φ.symm : M → ℂ) (Φ '' A) A := by
    rintro _ ⟨z,hz,rfl⟩
    rwa [leftInverse (inside hz)]
  have transported := continuous.comp (Φ.contMDiffOn_invFun.continuousOn.mono target) maps
  apply ContinuousOn.integrableOn_compact imageCompact
  apply transported.congr
  intro y hy
  dsimp only [Function.comp_apply]
  exact congrArg f (Φ.right_inv' (target hy)).symm

/-- Actual Gaussian curvature is integrable on a compact chart image
as soon as the computed coordinate curvature is continuous there. -/
theorem partialChart_curvature_integrableOn_compact
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    {A : Set ℂ} (compact : IsCompact A) (inside : A ⊆ Φ.source)
    (continuous : ContinuousOn (fun z => coefficientSectional
      (pullbackMetricCoefficients g Φ) z 1 Complex.I) A) :
    IntegrableOn (fun p => -2*surfaceGaussianCurvature g p) (Φ '' A)
      (riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) := by
  apply partialChart_integrableOn_compact_image g Φ compact inside
  apply (continuous.const_mul (-2)).congr
  intro z hz
  dsimp only [Function.comp_apply]
  rw [local_diffeomorph_gaussian_curvature g ⟨Φ,inside hz,fun _ _ => rfl⟩]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.partialChart_curvature_integrableOn_compact
