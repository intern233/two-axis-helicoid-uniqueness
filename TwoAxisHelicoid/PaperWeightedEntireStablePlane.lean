import TwoAxisHelicoid.StableHarmonicPlane

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Matrix Filter InnerProductSpace
open scoped ContDiff Topology

/-- Any positive multiple of the genuine normal energy suffices on an
entire parameter plane; in particular a half-stable leaf is covered. -/
theorem weighted_stable_entire_harmonic_immersion_planar {X:ℂ→Fin 3→ℝ}
    (harmonic:∀ z,∀ j,HarmonicAt (fun w=>X w j) z)
    (conformal:∀ z,ConformalCoordinateDerivatives X z)
    (regular:∀ z,Function.Injective (fderiv ℝ X z)) {c:ℝ} (positive:0<c)
    (stable:∀ v:ℝ×ℝ→ℝ,ContDiff ℝ ∞ v → HasCompactSupport v →
      0≤planarQuadraticEnergy (fun p=>c*jacobiPotentialDensity X (planeComplex p)) v) :
    let N:=harmonicChartNormal X 0
    N ⬝ᵥ N=1 ∧ (∀ z,harmonicChartNormal X z=N) ∧ ∀ z,N ⬝ᵥ (X z-X 0)=0 := by
  obtain ⟨cont,nn⟩ := entire_harmonic_jacobi_potential_properties harmonic conformal regular
  have pc : Continuous planeComplex := by unfold planeComplex;fun_prop
  have zero := stable_nonnegative_planar_potential_zero
    (continuous_const.mul (cont.comp pc)) (fun p=>mul_nonneg positive.le (nn (planeComplex p))) stable
  have eq : (fun p=>jacobiPotentialDensity X (planeComplex p)) =
      (fun p=>c*jacobiPotentialDensity X (planeComplex p)) := by
    funext p
    have h := zero p
    change c*jacobiPotentialDensity X (planeComplex p)=0 at h
    rw [h]
    exact (mul_eq_zero.mp h).resolve_left positive.ne'
  apply stable_entire_harmonic_immersion_planar harmonic conformal regular
  rw [eq]
  exact stable

end TwoAxisHelicoid.Paper
