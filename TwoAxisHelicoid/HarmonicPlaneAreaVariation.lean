import TwoAxisHelicoid.StableHarmonicPlane
import TwoAxisHelicoid.HarmonicChartNormalAreaGeometry
import TwoAxisHelicoid.CompactSliceIntegralHessian
import TwoAxisHelicoid.LocalMinimumLaplacian

set_option autoImplicit false

namespace TwoAxisHelicoid
open Complex Set Matrix Filter MeasureTheory InnerProductSpace
open scoped ContDiff Topology

/-- Area density of the actual spatial normal variation of a harmonic
conformal immersion. The normal is computed from its two derivatives. -/
noncomputable def harmonicPlaneVariationDensity (X : ℂ → Fin 3 → ℝ)
    (v : ℝ × ℝ → ℝ) (s : ℝ) (z : ℂ) : ℝ :=
  coordinateAreaDensity
    (fun w => X w+s • (scalarComplexLift v w • harmonicChartNormal X w)) z

theorem harmonic_plane_variation_density_joint {X : ℂ → Fin 3 → ℝ}
    (harmonic : ∀ z, ∀ j, HarmonicAt (fun w => X w j) z)
    (conformal : ∀ z, ConformalCoordinateDerivatives X z)
    (regular : ∀ z, Function.Injective (fderiv ℝ X z))
    {v : ℝ × ℝ → ℝ} (smooth : ContDiff ℝ ∞ v) (z : ℂ) :
    ContDiffAt ℝ 2 (fun q : ℝ × ℂ => harmonicPlaneVariationDensity X v q.1 q.2) (0,z) := by
  have analytic : AnalyticAt ℝ X z :=
    analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (harmonic z j)
  have data := harmonicChartNormal_data analytic (conformal z) (regular z)
  have smoothU : ContDiff ℝ ∞ (scalarComplexLift v) :=
    smooth.comp Complex.equivRealProdCLM.contDiff
  have positive : 0<(planePartial 1 X z ⬝ᵥ planePartial 1 X z)*
      (planePartial I X z ⬝ᵥ planePartial I X z)-(planePartial 1 X z ⬝ᵥ planePartial I X z)^2 := by
    rw [←data.2.2.1,data.2.2.2.1,zero_pow (by decide : 2≠0),sub_zero]
    exact mul_self_pos.mpr data.2.1.ne'
  exact coordinate_normal_variation_density_smooth analytic.contDiffAt
    data.1.contDiffAt smoothU.contDiffAt positive

theorem harmonic_plane_compact_area_differentiable {X : ℂ → Fin 3 → ℝ}
    (harmonic : ∀ z, ∀ j, HarmonicAt (fun w => X w j) z)
    (conformal : ∀ z, ConformalCoordinateDerivatives X z)
    (regular : ∀ z, Function.Injective (fderiv ℝ X z))
    {v : ℝ × ℝ → ℝ} (smooth : ContDiff ℝ ∞ v)
    {K : Set ℂ} (compact : IsCompact K) :
    DifferentiableAt ℝ (fun s => ∫ z in K, harmonicPlaneVariationDensity X v s z) 0 :=
  (compact_slice_integral_hessian compact compact.measurableSet (Subset.refl K)
    (fun z _ => harmonic_plane_variation_density_joint harmonic conformal regular smooth z)).1.self_of_nhds

/-- Twice differentiating a finite patch of the actual normal variation
gives the planar Jacobi energy, with no omitted Gauss poles and no extra
joint differentiability or domination hypothesis. -/
theorem harmonic_plane_compact_actual_area_hessian {X : ℂ → Fin 3 → ℝ}
    (harmonic : ∀ z, ∀ j, HarmonicAt (fun w => X w j) z)
    (conformal : ∀ z, ConformalCoordinateDerivatives X z)
    (regular : ∀ z, Function.Injective (fderiv ℝ X z))
    {v : ℝ × ℝ → ℝ} (smooth : ContDiff ℝ ∞ v)
    {K : Set ℂ} (compact : IsCompact K) (support : tsupport (scalarComplexLift v)⊆K) :
    HasDerivAt (deriv (fun s => ∫ z in K, harmonicPlaneVariationDensity X v s z))
      (planarQuadraticEnergy (fun p => jacobiPotentialDensity X (planeComplex p)) v) 0 := by
  let u := scalarComplexLift v
  let F := fun q : ℝ × ℂ => harmonicPlaneVariationDensity X v q.1 q.2
  have smoothU : ContDiff ℝ ∞ u := smooth.comp Complex.equivRealProdCLM.contDiff
  have joint (z : ℂ) : ContDiffAt ℝ 2 F (0,z) :=
    harmonic_plane_variation_density_joint harmonic conformal regular smooth z
  have differentiated := (compact_slice_integral_hessian compact compact.measurableSet
    (Subset.refl K) (fun z _ => joint z)).2
  let E := fun z : ℂ => planePartial 1 u z^2+planePartial I u z^2-
    jacobiPotentialDensity X z*u z^2
  have pointwise (z : ℂ) :
      deriv (deriv (fun s => F (s,z))) 0=E z :=
    (coordinateAreaDensity_harmonic_normal_hessian
      (Filter.Eventually.of_forall (fun w => ⟨harmonic w,conformal w,regular w⟩))
      ((smoothU.differentiable (by simp)) z)).deriv
  have compactIntegral : (∫ z in K, E z)=∫ z, E z := by
    rw [←integral_indicator compact.measurableSet]
    congr 1
    funext z
    by_cases inside : z∈K
    · exact indicator_of_mem inside _
    · rw [indicator_of_notMem inside]
      have outside : z∉tsupport u := fun h => inside (support h)
      have germ := notMem_tsupport_iff_eventuallyEq.mp outside
      have zeroValue : u z=0 := germ.self_of_nhds
      have zeroDerivative : fderiv ℝ u z=0 := by simpa using germ.fderiv_eq
      simp only [E,planePartial,zeroValue,zeroDerivative,_root_.zero_apply,
        zero_pow (by decide : 2≠0),zero_add,mul_zero,sub_zero]
  have derivativeU (z : ℂ) : fderiv ℝ u z=
      (fderiv ℝ v (z.re,z.im)).comp Complex.equivRealProdCLM.toContinuousLinearMap := by
    exact (((smooth.differentiable (by simp)) (z.re,z.im)).hasFDerivAt.comp z
      Complex.equivRealProdCLM.hasFDerivAt).fderiv
  let P := fun p : ℝ × ℝ => (fderiv ℝ v p (1,0))^2+(fderiv ℝ v p (0,1))^2-
    jacobiPotentialDensity X (planeComplex p)*v p^2
  have energyPoint (z : ℂ) : E z=P (Complex.measurableEquivRealProd z) := by
    have first : planePartial 1 u z=fderiv ℝ v (z.re,z.im) (1,0) := by
      change fderiv ℝ u z 1=_
      rw [derivativeU,ContinuousLinearMap.comp_apply]
      rfl
    have second : planePartial I u z=fderiv ℝ v (z.re,z.im) (0,1) := by
      change fderiv ℝ u z I=_
      rw [derivativeU,ContinuousLinearMap.comp_apply]
      rfl
    simp only [E,P,first,second,Complex.measurableEquivRealProd_apply,
      u,scalarComplexLift,planeComplex,mul_comm I,Complex.re_add_im]
  have integralEnergy : (∫ z, E z)=planarQuadraticEnergy
      (fun p => jacobiPotentialDensity X (planeComplex p)) v := by
    simp_rw [energyPoint]
    exact Complex.volume_preserving_equiv_real_prod.integral_comp' P
  have integralHessian : (∫ z in K, deriv (deriv (fun s => F (s,z))) 0)=
      planarQuadraticEnergy (fun p => jacobiPotentialDensity X (planeComplex p)) v := by
    simp_rw [pointwise]
    exact compactIntegral.trans integralEnergy
  rw [integralHessian] at differentiated
  exact differentiated

/-- Planarity follows from nonnegativity of the second derivative of
actual areas of all compact normal deformations. The second-variation
formula is derived above, rather than supplied as an external input. -/
theorem stable_entire_harmonic_immersion_planar_of_actual_area {X : ℂ → Fin 3 → ℝ}
    (harmonic : ∀ z, ∀ j, HarmonicAt (fun w => X w j) z)
    (conformal : ∀ z, ConformalCoordinateDerivatives X z)
    (regular : ∀ z, Function.Injective (fderiv ℝ X z))
    (stable : ∀ v : ℝ × ℝ → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      0≤deriv (deriv (fun s => ∫ z in tsupport (scalarComplexLift v),
        harmonicPlaneVariationDensity X v s z)) 0) :
    let N := harmonicChartNormal X 0
    N ⬝ᵥ N=1 ∧ (∀ z, harmonicChartNormal X z=N) ∧ ∀ z, N ⬝ᵥ (X z-X 0)=0 := by
  apply stable_entire_harmonic_immersion_planar harmonic conformal regular
  intro v smooth compact
  have lifted : HasCompactSupport (scalarComplexLift v) :=
    compact.comp_homeomorph Complex.equivRealProdCLM.toHomeomorph
  have identity := (harmonic_plane_compact_actual_area_hessian harmonic conformal regular
    smooth lifted.isCompact (Subset.refl _)).deriv
  exact identity ▸ stable v smooth compact

/-- Actual local area minimizers in the entire harmonic coordinate are
planar. The area inequality is converted to stability using differentiability
proved from the geometric normal deformation. -/
theorem locally_area_minimizing_entire_harmonic_immersion_planar {X : ℂ → Fin 3 → ℝ}
    (harmonic : ∀ z, ∀ j, HarmonicAt (fun w => X w j) z)
    (conformal : ∀ z, ConformalCoordinateDerivatives X z)
    (regular : ∀ z, Function.Injective (fderiv ℝ X z))
    (minimizing : ∀ v : ℝ × ℝ → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      IsLocalMin (fun s => ∫ z in tsupport (scalarComplexLift v),
        harmonicPlaneVariationDensity X v s z) 0) :
    let N := harmonicChartNormal X 0
    N ⬝ᵥ N=1 ∧ (∀ z, harmonicChartNormal X z=N) ∧ ∀ z, N ⬝ᵥ (X z-X 0)=0 := by
  apply stable_entire_harmonic_immersion_planar_of_actual_area harmonic conformal regular
  intro v smooth compact
  have lifted : HasCompactSupport (scalarComplexLift v) :=
    compact.comp_homeomorph Complex.equivRealProdCLM.toHomeomorph
  exact second_derivative_nonnegative_at_minimum
    (harmonic_plane_compact_area_differentiable harmonic conformal regular smooth lifted.isCompact).continuousAt
    (minimizing v smooth compact)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.harmonic_plane_compact_actual_area_hessian
#print axioms TwoAxisHelicoid.stable_entire_harmonic_immersion_planar_of_actual_area
#print axioms TwoAxisHelicoid.locally_area_minimizing_entire_harmonic_immersion_planar
