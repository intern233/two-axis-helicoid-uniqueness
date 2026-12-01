import TwoAxisHelicoid.GradientResetCM4
import TwoAxisHelicoid.GradientResetApplicationHessian

/-!
# Gradient reset applications, part 2: Theorem GR and Corollary GR-IV with `ρ |Hess u| ≤ α`

Task key `gr2` (gap 2 of the `grlean` report). Theorem GR (`gradient_reset_slit_annulus`) and
Corollary GR-IV (`gradient_reset_cm4`) with their angular hypothesis `|∂_θ v| ≤ α` replaced by
CM's `ρ |Hess u| ≤ α` (CM IV l. 504–512), through the chain-rule lemma
`gradient_reset_app_angular_of_rho_hessian`.

`Hess u` at `ζ` is the Hessian at `0` of the centred Cartesian branch
`u ∘ logarithmicGraphBranch ζ` (the graph over the horizontal disk around `e^ζ`), measured by
its second directional derivatives along unit vectors; `ρ = e^{Re ζ}`.

* `gradient_reset_app_slit_annulus_hessian`: GR with `ρ |Hess u| ≤ α`, bound `270 α`.
* `gradient_reset_app_cm4_hessian`: GR-IV with `ρ |Hess u| ≤ α` and `ρ |∇w|/|w| ≤ α` on the slit
  (`J(s) ≤ α e^{-s} |w(s)|`), bound `|∇u - ∇u(1,0)| ≤ 1710 α`; these are exactly the
  hypotheses quoted at CM IV l. 504–512 (with `w ≠ 0` not needed).
* `gradient_reset_app_slit_annulus_curvature`: GR with the curvature bound
  `7 ρ √(-K) ≤ α` and `|∇u| ≤ 1/2` instead of the angular bound.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Metric MeasureTheory intervalIntegral
open scoped ComplexConjugate Topology ContDiff

/-- **Theorem GR with `ρ |Hess u| ≤ α`.** -/
theorem gradient_reset_app_slit_annulus_hessian {u : ℂ → ℝ} {U : Set ℂ} {L α : ℝ} (hL : 0 ≤ L)
    (hU : ∀ ζ ∈ gradientResetRect L, ball ζ 1 ⊆ U)
    (smooth : ∀ ζ ∈ U, ContDiffAt ℝ ∞ u ζ)
    (minimal : ∀ ζ ∈ U, coordinateMeanCurvature (logarithmicGraph u) ζ = 0)
    (slope : ∀ ζ ∈ gradientResetRect L, ‖gradientResetLogGrad u ζ‖ ≤ 1)
    (hα : 0 < α) (small : α ≤ 1 / 4000)
    (hess : ∀ ζ ∈ gradientResetRect L, ∀ d : ℂ, ‖d‖ ≤ 1 → Real.exp ζ.re *
      |fderiv ℝ (fun y => fderiv ℝ (u ∘ logarithmicGraphBranch ζ) y d) 0 d| ≤ α)
    (jump : ∫ s in (0:ℝ)..L,
      ‖gradientResetLogGrad u ((s : ℂ) + 2 * Real.pi * I) - gradientResetLogGrad u s‖ ≤ α) :
    ∀ ζ ∈ gradientResetRect L, ∀ ζ' ∈ gradientResetRect L,
      ‖gradientResetLogGrad u ζ - gradientResetLogGrad u ζ'‖ ≤ 270 * α :=
  gradient_reset_slit_annulus hL hU smooth minimal slope hα small
    (fun ζ hζ => gradient_reset_app_angular_of_rho_hessian
      ((smooth ζ (hU ζ hζ (mem_ball_self one_pos))).of_le (by norm_num)) (hess ζ hζ)) jump

/-- **Corollary GR-IV with `ρ |Hess u| ≤ α`** (CM IV l. 504–512): `|∇u - ∇u(1,0)| ≤ 1710 α`. -/
theorem gradient_reset_app_cm4_hessian {u : ℂ → ℝ} {U : Set ℂ} {L α : ℝ} (hL : 0 ≤ L)
    (hU : ∀ ζ ∈ gradientResetRect L, ball ζ 1 ⊆ U)
    (smooth : ∀ ζ ∈ U, ContDiffAt ℝ ∞ u ζ)
    (minimal : ∀ ζ ∈ U, coordinateMeanCurvature (logarithmicGraph u) ζ = 0)
    (slope : ∀ ζ ∈ gradientResetRect L, ‖gradientResetLogGrad u ζ‖ ≤ 1)
    (hα : 0 < α) (small : α ≤ 1 / 28000)
    (hess : ∀ ζ ∈ gradientResetRect L, ∀ d : ℂ, ‖d‖ ≤ 1 → Real.exp ζ.re *
      |fderiv ℝ (fun y => fderiv ℝ (u ∘ logarithmicGraphBranch ζ) y d) 0 d| ≤ α)
    (sep : ∀ s ∈ Icc (0:ℝ) L,
      ‖gradientResetLogGrad u ((s : ℂ) + 2 * Real.pi * I) - gradientResetLogGrad u s‖ ≤
        α * Real.exp (-s) * |u ((s : ℂ) + 2 * Real.pi * I) - u s|) :
    ∀ ζ ∈ gradientResetRect L,
      ‖gradientResetLogGrad u ζ - gradientResetLogGrad u 0‖ ≤ 1710 * α :=
  gradient_reset_cm4 hL hU smooth minimal slope hα small
    (fun ζ hζ => gradient_reset_app_angular_of_rho_hessian
      ((smooth ζ (hU ζ hζ (mem_ball_self one_pos))).of_le (by norm_num)) (hess ζ hζ)) sep

/-- **Theorem GR with the curvature bound** `7 ρ √(-K) ≤ α` (`√(-K) = |A|/√2`) and
`|∇u| ≤ 1/2` on `Q_L`. -/
theorem gradient_reset_app_slit_annulus_curvature {u : ℂ → ℝ} {U : Set ℂ} {L α : ℝ}
    (hL : 0 ≤ L) (hU : ∀ ζ ∈ gradientResetRect L, ball ζ 1 ⊆ U)
    (smooth : ∀ ζ ∈ U, ContDiffAt ℝ ∞ u ζ)
    (minimal : ∀ ζ ∈ U, coordinateMeanCurvature (logarithmicGraph u) ζ = 0)
    (slope : ∀ ζ ∈ gradientResetRect L, ‖gradientResetLogGrad u ζ‖ ≤ 1 / 2)
    (hα : 0 < α) (small : α ≤ 1 / 4000)
    (curvature : ∀ ζ ∈ gradientResetRect L,
      7 * (Real.exp ζ.re * chartCurvatureScale (logarithmicGraph u) ζ) ≤ α)
    (jump : ∫ s in (0:ℝ)..L,
      ‖gradientResetLogGrad u ((s : ℂ) + 2 * Real.pi * I) - gradientResetLogGrad u s‖ ≤ α) :
    ∀ ζ ∈ gradientResetRect L, ∀ ζ' ∈ gradientResetRect L,
      ‖gradientResetLogGrad u ζ - gradientResetLogGrad u ζ'‖ ≤ 270 * α :=
  gradient_reset_slit_annulus hL hU smooth minimal
    (fun ζ hζ => (slope ζ hζ).trans (by norm_num)) hα small
    (fun ζ hζ => (gradient_reset_app_angular_of_curvature (fun z hz => smooth z (hU ζ hζ hz))
      (fun z hz => minimal z (hU ζ hζ hz)) (slope ζ hζ)).trans (curvature ζ hζ)) jump

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.gradient_reset_app_slit_annulus_hessian
#print axioms TwoAxisHelicoid.gradient_reset_app_cm4_hessian
#print axioms TwoAxisHelicoid.gradient_reset_app_slit_annulus_curvature
