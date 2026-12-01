import TwoAxisHelicoid.PaperClassStatements
import TwoAxisHelicoid.CertifiedGlobalImmersion
import TwoAxisHelicoid.ActualTorusImmersion
import TwoAxisHelicoid.RhombicGlobalPrimitiveRegularity
import TwoAxisHelicoid.HarmonicAxisIntersectionPoint
import TwoAxisHelicoid.GaussKernelIdentity
import TwoAxisHelicoid.OriginalPeriodBridge
import TwoAxisHelicoid.ThetaScaledDerivative
import TwoAxisHelicoid.EllipticVerticalDomain
import TwoAxisHelicoid.VerticalBranchContinuity
import TwoAxisHelicoid.ZetaHalfPeriod

/-!
# Theorem 1.5 (`thm:class`)(1),(3): the model surface and the parameters (statements)

Definition-Theorem `defthm:model`, Definition-Theorem `defthm:zero`; no proofs.
-/

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology Bornology Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-! ### The model surface `M₀ = X₀(𝕋_{t₀} \ {0})` (Definition-Theorem `defthm:model`) -/

/-- `t₀` (Theorem 1.5 (`thm:class`)(3) identifies it as the unique zero of `𝓗` on `(0,T_*)`). -/
abbrev t0 : ℝ := certifiedClosedParameters.t
/-- `a₀ = a(t₀)`. -/
abbrev a0 : ℝ := certifiedClosedParameters.a

/-- `g₁(z) = i exp{2(a₀-1)ζ(z) + 2η z} σ(z-a₀)/σ(z+a₀)` (`thetaGauss` is `g_m`). -/
def g1 (z : ℂ) : ℂ := thetaGauss t0 a0 1 z

/-- `dh = i(℘_{t₀}(z) - ν(t₀))`, `ν(t) = π/t - η(t)`, `η(t) = ζ_t(1)`. -/
def dh0 (z : ℂ) : ℂ :=
  I * (certifiedPeriodPair.weierstrassP z - (((Real.pi / t0 : ℝ) : ℂ) - thetaZeta t0 1))

/-- `Φ₀ = (½(g₁⁻¹ - g₁), (i/2)(g₁⁻¹ + g₁), 1) dh`. -/
def Phi0 (z : ℂ) : Fin 3 → ℂ :=
  ![((g1 z)⁻¹ - g1 z) / 2 * dh0 z, I * ((g1 z)⁻¹ + g1 z) / 2 * dh0 z, dh0 z]

/-- `X₀(z) = Re ∫₁^z Φ₀` on `ℂ \ Λ_{t₀}`. -/
def X0global (z : ℂ) : Fin 3 → ℝ :=
  actualGlobalImmersion t0 a0 1 certifiedClosedParameters.height_pos z -
    actualGlobalImmersion t0 a0 1 certifiedClosedParameters.height_pos 1

/-- The class of `1` in `𝕋_{t₀} \ {0}`. -/
def onePt : PuncturedPeriodTorus certifiedPeriodPair := rhombicAxisPoint certifiedClosedParameters.height_pos

/-- `X₀ : 𝕋_{t₀} \ {0} → ℝ³` (the Lean model translated so that `X₀(1) = O`). -/
def paperX0 (q : PuncturedPeriodTorus certifiedPeriodPair) : E3 :=
  certifiedTorusImmersion q - certifiedTorusImmersion onePt

/-- `M₀ = X₀(𝕋_{t₀} \ {0})`. -/
def paperM0 : Set E3 := range paperX0

/-- Theorem 1.5 (`thm:class`)(1): `M₀ ∈ 𝓒`, every `M ∈ 𝓒` is similar to `M₀`, and `X₀` is a proper
embedding with image `M₀` (real-analytic, with injective differential); together with the characterization of `X₀ = Re ∫₁^z Φ₀`:
`X₀(1) = O` and `dX₀ = Re Φ₀` (at the points where the displayed formula of `Φ₀` is defined). -/
def Theorem15Part1 : Prop :=
  InClassC paperM0 ∧ (∀ M : Set E3, InClassC M → IsSimilar M paperM0) ∧
    IsClosedEmbedding paperX0 ∧ paperX0 onePt = 0 ∧
    AnalyticOnNhd ℝ X0global certifiedPeriodPair.latticeᶜ ∧
    (∀ z ∉ certifiedPeriodPair.lattice, Function.Injective (fderiv ℝ X0global z)) ∧
    (∀ (z : ℂ) (hz : z ∉ certifiedPeriodPair.lattice),
      paperX0 ⟨periodTorusProjection certifiedPeriodPair z,
        fun h => hz ((periodTorusProjection_eq_zero _ z).mp h)⟩ = coordinateToEuclidean (X0global z)) ∧
    (∀ z : ℂ, z ∉ certifiedPeriodPair.lattice → z - a0 ∉ certifiedPeriodPair.lattice →
      z + a0 ∉ certifiedPeriodPair.lattice → ∀ j : Fin 3,
        HasFDerivAt (fun w => X0global w j) (realCoefficientDerivative (Phi0 z j)) z)

/-- Theorem 1.5 (`thm:class`)(3), with `t₀` the unique zero of the period function `𝓗`
(`originalPeriodAlong`) on `(0, T_*)` (Definition-Theorem `defthm:zero`) and `a₀ ∈ (0,1)` the
unique solution of `℘_{t₀}(a) = ν(t₀) = π/t₀ - ζ_{t₀}(1)` (Definition-Proposition `defprop:root`);
these are the parameters of the model surface of Lean. -/
def Theorem15Part3 : Prop :=
  ∃ (t₀ a₀ : ℝ) (ht₀ : 0 < t₀),
    (∀ t : ℝ, (t ∈ Ioo (0 : ℝ) ellipticVerticalUpper ∧ originalPeriodAlong t = 0) ↔ t = t₀) ∧
    a₀ ∈ Ioo (0 : ℝ) 1 ∧
    (∀ a : ℝ, a ∈ Ioo (0 : ℝ) 1 →
      ((rhombicPeriodPair t₀ ht₀).weierstrassP a = ((Real.pi / t₀ : ℝ) : ℂ) - thetaZeta t₀ 1 ↔ a = a₀)) ∧
    t₀ ∈ Ioo (866227694384 / 10 ^ 12 : ℝ) (866227694385 / 10 ^ 12) ∧
    a₀ ∈ Ioo (5936860965140 / 10 ^ 13 : ℝ) (5936860965150 / 10 ^ 13) ∧
    certifiedClosedParameters.t = t₀ ∧ certifiedClosedParameters.a = a₀

end TwoAxisHelicoid.Paper
