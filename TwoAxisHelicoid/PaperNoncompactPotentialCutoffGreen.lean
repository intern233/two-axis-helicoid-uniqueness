import TwoAxisHelicoid.Vendor.Plateau.Analysis.Integration.DivergenceTheorem.Green.Identities
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold Topology ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
local instance instMeasurableSpace_noncompactGreen : MeasurableSpace M := borel M
local instance instBorelSpace_noncompactGreen : BorelSpace M := ⟨rfl⟩

/-- Green's test identity with an unrestricted potential on the entire
surface. Only the multiplier must have compact support. -/
theorem compact_multiplier_gradient_test (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {f h : M → ℝ} (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f)
    (hh : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ h) (fc : HasCompactSupport f) :
    (∫ x, f x * ΔG (I:=𝓘(ℝ,ℂ)) g ⟨_,hh⟩ x ∂(riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) (M:=M) g)) =
      -(∫ x, tangentSectionAction (I:=𝓘(ℝ,ℂ)) (gradG g ⟨_,hh⟩) f x ∂(riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) (M:=M) g)) := by
  let X := gradG (I:=𝓘(ℝ,ℂ)) g ⟨h,hh⟩
  let Y := smoothSmul (I:=𝓘(ℝ,ℂ)) f hf X
  let μ := riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) (M:=M) g
  have compact : HasCompactSupport Y := by
    change HasCompactSupport (f • (X : (x : M) → TangentSpace 𝓘(ℝ,ℂ) x))
    exact fc.smul_right
  have product : Integrable (fun x => f x * divergenceG g X x) μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) g
      (hf.continuous.mul (divergence_g_contMDiff g X).continuous) fc.mul_right
  have divint : Integrable (divergenceG g Y) μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure (I:=𝓘(ℝ,ℂ)) g
      (divergence_g_contMDiff g Y).continuous (hasCompactSupport_divergence_g g compact)
  have eq (x : M) : tangentSectionAction (I:=𝓘(ℝ,ℂ)) X f x =
      divergenceG g Y x - f x * divergenceG g X x := by
    rw [show divergenceG g Y x = _ from divergence_g_smoothSmul (I:=𝓘(ℝ,ℂ)) g f hf X x]
    ring
  change (∫ x, f x * divergenceG g X x ∂μ) = -(∫ x, tangentSectionAction (I:=𝓘(ℝ,ℂ)) X f x ∂μ)
  simp_rw [eq]
  rw [integral_sub divint product,integral_divergence_eq_zero_of_hasCompactSupport g Y compact]
  ring

end TwoAxisHelicoid.Paper
