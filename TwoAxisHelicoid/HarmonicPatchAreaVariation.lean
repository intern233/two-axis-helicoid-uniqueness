import TwoAxisHelicoid.HarmonicPlaneAreaVariation

set_option autoImplicit false
namespace TwoAxisHelicoid
open Complex Set Matrix Filter MeasureTheory InnerProductSpace
open scoped ContDiff Topology

/-- Smoothness of the actual normal deformation at a single regular
harmonic conformal point. No global parameter domain is required. -/
theorem harmonic_patch_variation_density_joint {X : ℂ → Fin 3 → ℝ} {z : ℂ}
    (harmonic : ∀ j, HarmonicAt (fun w => X w j) z)
    (conformal : ConformalCoordinateDerivatives X z)
    (regular : Function.Injective (fderiv ℝ X z))
    {v : ℝ × ℝ → ℝ} (smooth : ContDiff ℝ ∞ v) :
    ContDiffAt ℝ 2 (fun q : ℝ × ℂ => harmonicPlaneVariationDensity X v q.1 q.2) (0,z) := by
  have analytic : AnalyticAt ℝ X z :=
    analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (harmonic j)
  have data := harmonicChartNormal_data analytic conformal regular
  have smoothU : ContDiff ℝ ∞ (scalarComplexLift v) :=
    smooth.comp Complex.equivRealProdCLM.contDiff
  have positive : 0<(planePartial 1 X z ⬝ᵥ planePartial 1 X z)*
      (planePartial I X z ⬝ᵥ planePartial I X z)-(planePartial 1 X z ⬝ᵥ planePartial I X z)^2 := by
    rw [←data.2.2.1,data.2.2.2.1,zero_pow (by decide : 2≠0),sub_zero]
    exact mul_self_pos.mpr data.2.1.ne'
  exact coordinate_normal_variation_density_smooth analytic.contDiffAt
    data.1.contDiffAt smoothU.contDiffAt positive

/-- The actual compact normal area Hessian on any regular harmonic
patch. Harmonicity and regularity are required only on the open patch
containing the support, not on the entire plane. -/
theorem harmonic_patch_compact_actual_area_hessian {X : ℂ → Fin 3 → ℝ}
    {U : Set ℂ} (openU : IsOpen U)
    (harmonic : ∀ z∈U, ∀ j, HarmonicAt (fun w => X w j) z)
    (conformal : ∀ z∈U, ConformalCoordinateDerivatives X z)
    (regular : ∀ z∈U, Function.Injective (fderiv ℝ X z))
    {v : ℝ × ℝ → ℝ} (smooth : ContDiff ℝ ∞ v)
    {K : Set ℂ} (compact : IsCompact K) (inside : K⊆U) (support : tsupport (scalarComplexLift v)⊆K) :
    HasDerivAt (deriv (fun s => ∫ z in K, harmonicPlaneVariationDensity X v s z))
      (planarQuadraticEnergy (fun p => jacobiPotentialDensity X (planeComplex p)) v) 0 := by
  let u := scalarComplexLift v
  let F := fun q : ℝ × ℂ => harmonicPlaneVariationDensity X v q.1 q.2
  have smoothU : ContDiff ℝ ∞ u := smooth.comp Complex.equivRealProdCLM.contDiff
  have joint (z : ℂ) (hz : z∈K) : ContDiffAt ℝ 2 F (0,z) :=
    harmonic_patch_variation_density_joint (harmonic z (inside hz)) (conformal z (inside hz))
      (regular z (inside hz)) smooth
  have differentiated := (compact_slice_integral_hessian compact compact.measurableSet
    (Subset.refl K) joint).2
  let E := fun z : ℂ => planePartial 1 u z^2+planePartial I u z^2-
    jacobiPotentialDensity X z*u z^2
  have pointwise (z : ℂ) (hz : z∈K) :
      deriv (deriv (fun s => F (s,z))) 0=E z :=
    (coordinateAreaDensity_harmonic_normal_hessian
      (Filter.Eventually.mono (openU.mem_nhds (inside hz)) fun w hw =>
        ⟨harmonic w hw,conformal w hw,regular w hw⟩)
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
    calc
      _ = ∫ z in K, E z := setIntegral_congr_fun compact.measurableSet pointwise
      _ = _ := compactIntegral.trans integralEnergy
  rw [integralHessian] at differentiated
  exact differentiated

/-- Local minimality of the actual deformed patch areas supplies the
Jacobi inequality for every smooth test supported inside that patch. -/
theorem locally_minimizing_patch_jacobi_energy_nonnegative
    {X : ℂ → Fin 3 → ℝ} {U : Set ℂ} (openU : IsOpen U)
    (harmonic : ∀ z∈U, ∀ j, HarmonicAt (fun w => X w j) z)
    (conformal : ∀ z∈U, ConformalCoordinateDerivatives X z)
    (regular : ∀ z∈U, Function.Injective (fderiv ℝ X z))
    {v : ℝ × ℝ → ℝ} (smooth : ContDiff ℝ ∞ v) (compact : HasCompactSupport v)
    (inside : tsupport (scalarComplexLift v)⊆U)
    (minimizing : IsLocalMin (fun s => ∫ z in tsupport (scalarComplexLift v),
      harmonicPlaneVariationDensity X v s z) 0) :
    0≤planarQuadraticEnergy (fun p => jacobiPotentialDensity X (planeComplex p)) v := by
  have lifted := compact.comp_homeomorph Complex.equivRealProdCLM.toHomeomorph
  have joint (z : ℂ) (hz : z∈tsupport (scalarComplexLift v)) :=
    harmonic_patch_variation_density_joint (harmonic z (inside hz)) (conformal z (inside hz))
      (regular z (inside hz)) smooth
  have differentiable := (compact_slice_integral_hessian lifted.isCompact
    lifted.isCompact.measurableSet (Subset.refl _) joint).1.self_of_nhds
  have hessian := harmonic_patch_compact_actual_area_hessian openU harmonic conformal regular
    smooth lifted.isCompact inside (Subset.refl _)
  rw [←hessian.deriv]
  exact second_derivative_nonnegative_at_minimum differentiable.continuousAt minimizing

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.harmonic_patch_compact_actual_area_hessian
#print axioms TwoAxisHelicoid.locally_minimizing_patch_jacobi_energy_nonnegative
