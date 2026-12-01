import TwoAxisHelicoid.PlanarStablePotentialZero
import TwoAxisHelicoid.HarmonicChartGreenIdentities
import TwoAxisHelicoid.EndCorrectionDecay
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false

namespace TwoAxisHelicoid
open Complex Set Matrix Filter InnerProductSpace
open scoped ContDiff Topology
set_option maxHeartbeats 1000000

/-- The actual normal energy density is continuous and nonnegative
for an entire regular harmonic conformal immersion. This does not
require a stereographic chart avoiding poles of the Gauss map. -/
theorem entire_harmonic_jacobi_potential_properties {X : ℂ → Fin 3 → ℝ}
    (harmonic : ∀ z, ∀ j, HarmonicAt (fun w => X w j) z)
    (conformal : ∀ z, ConformalCoordinateDerivatives X z)
    (regular : ∀ z, Function.Injective (fderiv ℝ X z)) :
    Continuous (jacobiPotentialDensity X) ∧ ∀ z, 0≤jacobiPotentialDensity X z := by
  have normal (z : ℂ) : AnalyticAt ℝ (harmonicChartNormal X) z :=
    (harmonicChartNormal_data (analyticAt_pi_iff.mpr fun j =>
      _root_.HarmonicAt.analyticAt (harmonic z j)) (conformal z) (regular z)).1
  refine ⟨continuous_iff_continuousAt.mpr (fun z => ?_),?_⟩
  · have first := planePartial_analyticAt (normal z) 1
    have second := planePartial_analyticAt (normal z) I
    exact (((spatialDotBilinear.analyticAt_bilinear _).comp₂ first first).add
      ((spatialDotBilinear.analyticAt_bilinear _).comp₂ second second)).continuousAt
  · intro z
    exact add_nonneg (Finset.sum_nonneg fun j _ => mul_self_nonneg _)
      (Finset.sum_nonneg fun j _ => mul_self_nonneg _)

/-- The parabolic case of the stable minimal-surface rigidity argument:
an entire regular harmonic conformal immersion with nonnegative Jacobi
energy for every smooth compact test has constant actual unit normal
and lies in one affine plane. Stability and the entire coordinate are
explicit hypotheses of this auxiliary theorem, not original-candidate
fields or claimed consequences of weak positional asymptotics. -/
theorem stable_entire_harmonic_immersion_planar {X : ℂ → Fin 3 → ℝ}
    (harmonic : ∀ z, ∀ j, HarmonicAt (fun w => X w j) z)
    (conformal : ∀ z, ConformalCoordinateDerivatives X z)
    (regular : ∀ z, Function.Injective (fderiv ℝ X z))
    (stable : ∀ v : ℝ × ℝ → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      0≤planarQuadraticEnergy (fun p => jacobiPotentialDensity X (planeComplex p)) v) :
    let N := harmonicChartNormal X 0
    N ⬝ᵥ N=1 ∧ (∀ z, harmonicChartNormal X z=N) ∧ ∀ z, N ⬝ᵥ (X z-X 0)=0 := by
  intro N
  have analytic (z : ℂ) : AnalyticAt ℝ X z :=
    analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (harmonic z j)
  have data (z : ℂ) := harmonicChartNormal_data (analytic z) (conformal z) (regular z)
  obtain ⟨continuousPotential,nonnegative⟩ :=
    entire_harmonic_jacobi_potential_properties harmonic conformal regular
  have zero := stable_nonnegative_planar_potential_zero
    (continuousPotential.comp (show Continuous planeComplex by unfold planeComplex; fun_prop))
    (fun p => nonnegative (planeComplex p)) stable
  have potentialZero (z : ℂ) : jacobiPotentialDensity X z=0 := by
    have coordinate : planeComplex (z.re,z.im)=z := by
      change (z.re:ℂ)+I*(z.im:ℂ)=z
      rw [mul_comm I,Complex.re_add_im]
    simpa only [Function.comp_def,coordinate] using zero (z.re,z.im)
  have expansion (T : ℂ →L[ℝ] (Fin 3 → ℝ)) (v : ℂ) :
      T v=v.re • T 1+v.im • T I := by
    have split : v=v.re • (1:ℂ)+v.im • I := by
      apply Complex.ext <;> simp [Complex.real_smul]
    conv_lhs => rw [split]
    rw [map_add,map_smul,map_smul]
  have normalDerivative (z : ℂ) : fderiv ℝ (harmonicChartNormal X) z=0 := by
    let nx := planePartial 1 (harmonicChartNormal X) z
    let ny := planePartial I (harmonicChartNormal X) z
    have xnonnegative : 0≤nx ⬝ᵥ nx := Finset.sum_nonneg fun j _ => mul_self_nonneg _
    have ynonnegative : 0≤ny ⬝ᵥ ny := Finset.sum_nonneg fun j _ => mul_self_nonneg _
    have sumZero : nx ⬝ᵥ nx+ny ⬝ᵥ ny=0 := potentialZero z
    have xzero : nx=0 := dotProduct_self_eq_zero.mp (by linarith)
    have yzero : ny=0 := dotProduct_self_eq_zero.mp (by linarith)
    apply ContinuousLinearMap.ext
    intro v
    rw [expansion (fderiv ℝ (harmonicChartNormal X) z) v]
    change v.re • nx+v.im • ny=0
    rw [xzero,yzero,smul_zero,smul_zero,add_zero]
  have constantNormal (z : ℂ) : harmonicChartNormal X z=N :=
    is_const_of_fderiv_eq_zero (fun w => (data w).1.differentiableAt) normalDerivative z 0
  have tangent (z v : ℂ) : N ⬝ᵥ planePartial v X z=0 := by
    rw [←constantNormal z]
    obtain ⟨_,_,_,_,_,_,first,second⟩ := data z
    change harmonicChartNormal X z ⬝ᵥ (fderiv ℝ X z v)=0
    rw [expansion (fderiv ℝ X z) v,dotProduct_add,
      dotProduct_smul,dotProduct_smul]
    change v.re*(harmonicChartNormal X z ⬝ᵥ planePartial 1 X z)+
      v.im*(harmonicChartNormal X z ⬝ᵥ planePartial I X z)=0
    rw [first,second,mul_zero,mul_zero,add_zero]
  let f := fun z : ℂ => N ⬝ᵥ X z
  have differentiable : Differentiable ℝ f := fun z =>
    ((spatialDotBilinear.analyticAt_bilinear _).comp₂ analyticAt_const (analytic z)).differentiableAt
  have derivative (z : ℂ) : fderiv ℝ f z=0 := by
    ext v
    change planePartial v f z=0
    rw [planePartial_dot (differentiableAt_const N) (analytic z).differentiableAt v]
    have constant : planePartial v (fun _ : ℂ => N) z=0 := by simp [planePartial]
    rw [constant,zero_dotProduct,add_zero]
    exact tangent z v
  refine ⟨(data 0).2.2.2.2.2.1,constantNormal,?_⟩
  intro z
  rw [dotProduct_sub]
  exact sub_eq_zero.mpr (is_const_of_fderiv_eq_zero differentiable derivative z 0)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.stable_entire_harmonic_immersion_planar
