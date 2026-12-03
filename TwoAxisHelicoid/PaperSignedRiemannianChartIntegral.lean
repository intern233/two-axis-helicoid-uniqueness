import TwoAxisHelicoid.Vendor.Plateau.Analysis.Integration.Measure.Parametric.Evaluation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Function Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
local instance instMeasurableSpace_PaperSignedRiemannianChartIntegral : MeasurableSpace M := borel M
local instance instBorelSpace_PaperSignedRiemannianChartIntegral : BorelSpace M := ⟨rfl⟩

/-- Change of coordinates for an arbitrary signed integrable test in one
actual surface parameter. The Haar normalization is the same on both sides
as for the original Riemannian volume. -/
theorem signed_riemannian_chart_integral (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (q:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M 1) {B:Set ℂ}
    (bm:MeasurableSet B) (bs:B⊆q.source) (f:M→ℝ)
    (i₁:IntegrableOn f (q '' B) (riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) (M:=M) g))
    (i₂:IntegrableOn (fun z=>paramDensity (I:=𝓘(ℝ,ℂ)) g q z*f (q z)) B (modelHaar (E:=ℂ))) :
    ∫ p in q '' B, f p ∂(riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) (M:=M) g) =
      ∫ z in B, paramDensity (I:=𝓘(ℝ,ℂ)) g q z*f (q z) ∂(modelHaar (E:=ℂ)) := by
  let d := paramDensity (I:=𝓘(ℝ,ℂ)) g q
  have dn (z:ℂ) : 0≤d z := Real.sqrt_nonneg _
  have trans (H:M→ℝ) :
      (∫⁻ p in q '' B, ENNReal.ofReal (H p) ∂(riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) (M:=M) g)) =
      ∫⁻ z in B, ENNReal.ofReal (d z*H (q z)) ∂(modelHaar (E:=ℂ)) := by
    rw [riemVol_param_lint (I:=𝓘(ℝ,ℂ)) g q (fun p=>ENNReal.ofReal (H p)) bm bs]
    exact lintegral_congr fun z=>(ENNReal.ofReal_mul (dn z)).symm
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part i₁,integral_eq_lintegral_pos_part_sub_lintegral_neg_part i₂,trans f,trans (fun p=> -f p)]
  simp only [mul_neg,d]

end TwoAxisHelicoid.Paper
