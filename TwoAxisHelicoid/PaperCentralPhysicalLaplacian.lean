import TwoAxisHelicoid.LocalMinimumLaplacian
import TwoAxisHelicoid.GaussMultiplierContinuation
import TwoAxisHelicoid.AlignedEndDoublePoles
import Mathlib.Analysis.Complex.Harmonic.Analytic

namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology InnerProductSpace Laplacian
open scoped Topology InnerProductSpace
noncomputable section

/-- Squared horizontal distance to the vertical coordinate axis. -/
def centralHorizontalSquare (X : ℂ→Fin 3→ℝ) (z : ℂ) : ℝ := X z 0*X z 0+X z 1*X z 1

theorem centralHorizontalSquare_analytic {X : ℂ→Fin 3→ℝ} {z : ℂ}
    (h0 : HarmonicAt (fun w=>X w 0) z) (h1 : HarmonicAt (fun w=>X w 1) z) :
    AnalyticAt ℝ (centralHorizontalSquare X) z :=
  ((_root_.HarmonicAt.analyticAt h0).mul (_root_.HarmonicAt.analyticAt h0)).add ((_root_.HarmonicAt.analyticAt h1).mul (_root_.HarmonicAt.analyticAt h1))

private theorem horizontal_coefficient_square (f : ℂ→ℝ) (z : ℂ) :
    ‖scalarComplexCoefficient f z‖^2 =
      planePartial 1 f z*planePartial 1 f z+planePartial I f z*planePartial I f z := by
  rw [Complex.sq_norm]
  simp [scalarComplexCoefficient,planePartial,Complex.normSq_apply]

theorem centralHorizontalSquare_laplacian {X : ℂ→Fin 3→ℝ} {z : ℂ}
    (h0 : HarmonicAt (fun w=>X w 0) z) (h1 : HarmonicAt (fun w=>X w 1) z) :
    (Δ (centralHorizontalSquare X)) z =
      2*(‖immersionComplexCoefficient X z 0‖^2+‖immersionComplexCoefficient X z 1‖^2) := by
  let f := fun w=>X w 0
  let h := fun w=>X w 1
  have af : AnalyticAt ℝ f z := (_root_.HarmonicAt.analyticAt h0)
  have ah : AnalyticAt ℝ h z := (_root_.HarmonicAt.analyticAt h1)
  have hf : (Δ f) z=0 := h0.2.self_of_nhds
  have hh : (Δ h) z=0 := h1.2.self_of_nhds
  change (Δ (f*f+h*h)) z=_
  rw [(af.mul af).contDiffAt.laplacian_add (ah.mul ah).contDiffAt]
  change (Δ (fun w=>f w*f w)) z+(Δ (fun w=>h w*h w)) z=_
  rw [laplacian_mul_plane af af,laplacian_mul_plane ah ah,hf,hh]
  change _=2*(‖scalarComplexCoefficient f z‖^2+‖scalarComplexCoefficient h z‖^2)
  rw [horizontal_coefficient_square,horizontal_coefficient_square]
  ring

/-- The actual horizontal Laplacian dominates each squared stereographic Gauss
modulus in normalized conformal height coordinates. -/
theorem actual_normalized_height_horizontal_laplacian {X : ℂ→Fin 3→ℝ} {z : ℂ} {b : ℝ}
    (h0 : HarmonicAt (fun w=>X w 0) z) (h1 : HarmonicAt (fun w=>X w 1) z)
    (conf : ConformalCoordinateDerivatives X z)
    (height : (fun w=>X w 2) =ᶠ[𝓝 z] fun w=>w.re+b) :
    ‖immersionGaussMap X z‖^2 ≤ (Δ (centralHorizontalSquare X)) z ∧
    ‖(immersionGaussMap X z)⁻¹‖^2 ≤ (Δ (centralHorizontalSquare X)) z := by
  let p:=immersionComplexCoefficient X z
  have dh : fderiv ℝ (fun w=>X w 2) z = reCLM :=
    height.fderiv_eq.trans ((reCLM.hasFDerivAt (x:=z)).add_const b).fderiv
  have h2 : p 2=1 := by simp [p,immersionComplexCoefficient,scalarComplexCoefficient,dh]
  have unit_ : p 2≠0 := by simp [h2]
  obtain ⟨plus,minus⟩:=nullGauss_mul_height (immersionComplexCoefficient_null conf) unit_
  change nullGauss p*p 2 = -nullHorizontalPlus p at plus
  change (nullGauss p)⁻¹*p 2 = nullHorizontalMinus p at minus
  rw [h2,mul_one] at plus minus
  rw [centralHorizontalSquare_laplacian h0 h1]
  change ‖nullGauss p‖^2≤2*(‖p 0‖^2+‖p 1‖^2) ∧
    ‖(nullGauss p)⁻¹‖^2≤2*(‖p 0‖^2+‖p 1‖^2)
  rw [minus,plus,norm_neg]
  have sum : ‖p 0 + I*p 1‖ ≤ ‖p 0‖+‖p 1‖ := by simpa using norm_add_le (p 0) (I*p 1)
  have diff : ‖p 0 - I*p 1‖ ≤ ‖p 0‖+‖p 1‖ := by simpa using norm_sub_le (p 0) (I*p 1)
  have upper : (‖p 0‖+‖p 1‖)^2≤2*(‖p 0‖^2+‖p 1‖^2) := by nlinarith [sq_nonneg (‖p 0‖-‖p 1‖)]
  exact ⟨(pow_le_pow_left₀ (norm_nonneg _) sum 2).trans upper,
    (pow_le_pow_left₀ (norm_nonneg _) diff 2).trans upper⟩
end
end TwoAxisHelicoid.Paper
