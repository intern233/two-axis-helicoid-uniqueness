import TwoAxisHelicoid.HarmonicPatchAreaVariation
import TwoAxisHelicoid.LocalMinimumLaplacian
import TwoAxisHelicoid.CompactSliceIntegralHessian

/-!
Jacobi stability from almost minimality.

A comparison surface obtained in a conformally changed metric minimizes
the Euclidean area only up to an error of order `s⁴` along a compactly
supported normal variation (the metric agrees with the Euclidean one to
third order on the comparison surface). The area Hessian is still
nonnegative, so the regular patch is Jacobi stable.
-/

set_option autoImplicit false
namespace TwoAxisHelicoid
open Complex Set Matrix Filter MeasureTheory InnerProductSpace
open scoped ContDiff Topology

/-- A quartic almost minimum at the origin has nonnegative second
derivative. -/
theorem second_derivative_nonneg_of_quartic_almost_minimum {g : ℝ → ℝ} {C : ℝ}
    (first : ∀ᶠ s in 𝓝 (0:ℝ), DifferentiableAt ℝ g s)
    (second : DifferentiableAt ℝ (deriv g) 0)
    (almost : ∀ᶠ s in 𝓝 (0:ℝ), g 0-C*s^4≤g s) :
    0≤deriv (deriv g) 0 := by
  have minimum : IsLocalMin (fun s : ℝ => g s+C*s^4) 0 := by
    filter_upwards [almost] with s hs
    norm_num
    linarith
  have cont : ContinuousAt (fun s : ℝ => g s+C*s^4) 0 :=
    (first.self_of_nhds.continuousAt).add
      ((continuous_const.mul (continuous_pow 4)).continuousAt)
  have nonneg := second_derivative_nonnegative_at_minimum cont minimum
  have dh : deriv (fun s : ℝ => g s+C*s^4) =ᶠ[𝓝 0] fun s => deriv g s+4*C*s^3 := by
    filter_upwards [first] with s hs
    have h : HasDerivAt (fun s : ℝ => g s+C*s^4) (deriv g s+C*((4:ℕ)*s^(4-1))) s :=
      hs.hasDerivAt.add ((hasDerivAt_pow 4 s).const_mul C)
    rw [h.deriv]
    norm_num
    ring
  have d2 : deriv (fun s : ℝ => deriv g s+4*C*s^3) 0=deriv (deriv g) 0 := by
    have h : HasDerivAt (fun s : ℝ => deriv g s+4*C*s^3)
        (deriv (deriv g) 0+4*C*((3:ℕ)*(0:ℝ)^(3-1))) 0 :=
      second.hasDerivAt.add ((hasDerivAt_pow 3 (0:ℝ)).const_mul (4*C))
    rw [h.deriv]
    norm_num
  rw [dh.deriv_eq,d2] at nonneg
  exact nonneg

/-- Jacobi stability of a regular harmonic conformal patch whose area is
minimal up to a quartic error along the compact normal variation. -/
theorem almost_minimizing_patch_jacobi_energy_nonnegative
    {X : ℂ → Fin 3 → ℝ} {U : Set ℂ} (openU : IsOpen U)
    (harmonic : ∀ z∈U, ∀ j, HarmonicAt (fun w => X w j) z)
    (conformal : ∀ z∈U, ConformalCoordinateDerivatives X z)
    (regular : ∀ z∈U, Function.Injective (fderiv ℝ X z))
    {v : ℝ × ℝ → ℝ} (smooth : ContDiff ℝ ∞ v) (compact : HasCompactSupport v)
    (inside : tsupport (scalarComplexLift v)⊆U) {C : ℝ}
    (almost : ∀ᶠ s in 𝓝 (0:ℝ),
      (∫ z in tsupport (scalarComplexLift v),harmonicPlaneVariationDensity X v 0 z)-C*s^4≤
        ∫ z in tsupport (scalarComplexLift v),harmonicPlaneVariationDensity X v s z) :
    0≤planarQuadraticEnergy (fun p => jacobiPotentialDensity X (planeComplex p)) v := by
  have lifted := compact.comp_homeomorph Complex.equivRealProdCLM.toHomeomorph
  have joint (z : ℂ) (hz : z∈tsupport (scalarComplexLift v)) :=
    harmonic_patch_variation_density_joint (harmonic z (inside hz)) (conformal z (inside hz))
      (regular z (inside hz)) smooth
  have slices := compact_slice_integral_hessian lifted.isCompact
    lifted.isCompact.measurableSet (Subset.refl _) joint
  have hessian := harmonic_patch_compact_actual_area_hessian openU harmonic conformal regular
    smooth lifted.isCompact inside (Subset.refl _)
  rw [← hessian.deriv]
  exact second_derivative_nonneg_of_quartic_almost_minimum slices.1 hessian.differentiableAt almost

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.second_derivative_nonneg_of_quartic_almost_minimum
#print axioms TwoAxisHelicoid.almost_minimizing_patch_jacobi_energy_nonnegative
