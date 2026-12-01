import TwoAxisHelicoid.SmoothCompactApproximation
import TwoAxisHelicoid.CompactWeightedIntegralLimit

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [HasContDiffBump E]
  [MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure E)]
  {ι : Type*} [Fintype ι]

/-- A coordinate quadratic form with the actual Frechet derivatives.
The coefficients can subsequently be chosen from a pulled-back metric. -/
def coordinateQuadraticEnergy (a : ι → ι → E → ℝ) (V : E → ℝ)
    (directions : ι → E) (f : E → ℝ) : ℝ :=
  ∫ x, (∑ i, ∑ j, a i j x*fderiv ℝ f x (directions i)*fderiv ℝ f x (directions j))-
    V x*f x*f x

omit [FiniteDimensional ℝ E] [BorelSpace E] [HasContDiffBump E]
  [MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem coordinate_energy_restrict_support
    (a : ι → ι → E → ℝ) (V : E → ℝ) (directions : ι → E) (f : E → ℝ)
    {K : Set E} (measurableK : MeasurableSet K) (support : tsupport f⊆K) :
    coordinateQuadraticEnergy a V directions f=
      ∫ x in K, (∑ i, ∑ j, a i j x*fderiv ℝ f x (directions i)*
        fderiv ℝ f x (directions j))-V x*f x*f x := by
  rw [coordinateQuadraticEnergy,←integral_indicator measurableK]
  congr 1
  funext x
  by_cases hx : x∈K
  · simp only [indicator_of_mem hx]
  · rw [indicator_of_notMem hx]
    have outside : x∉tsupport f := fun h => hx (support h)
    have germ := notMem_tsupport_iff_eventuallyEq.mp outside
    have value : f x=0 := germ.self_of_nhds
    have derivative : fderiv ℝ f x=0 := by simpa using germ.fderiv_eq
    simp only [value,derivative,_root_.zero_apply,mul_zero,Finset.sum_const_zero,sub_zero]

omit [FiniteDimensional ℝ E] [HasContDiffBump E] in
theorem coordinate_energy_split_on_compact
    {a : ι → ι → E → ℝ} {V : E → ℝ} (directions : ι → E)
    (continuousA : ∀ i j,Continuous (a i j)) (continuousV : Continuous V)
    {f : E → ℝ} (smooth : ContDiff ℝ 1 f)
    {K : Set E} (compact : IsCompact K) :
    (∫ x in K, (∑ i, ∑ j, a i j x*fderiv ℝ f x (directions i)*
      fderiv ℝ f x (directions j))-V x*f x*f x)=
      (∑ i,∑ j,∫ x in K,a i j x*fderiv ℝ f x (directions i)*
        fderiv ℝ f x (directions j))-(∫ x in K,V x*f x*f x) := by
  have cd (i : ι) : Continuous (fun x => fderiv ℝ f x (directions i)) :=
    (smooth.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have integrableTerm (i j : ι) : IntegrableOn
      (fun x => a i j x*fderiv ℝ f x (directions i)*fderiv ℝ f x (directions j)) K :=
    (((continuousA i j).mul (cd i)).mul (cd j)).continuousOn.integrableOn_compact compact
  have integrablePotential : IntegrableOn (fun x => V x*f x*f x) K :=
    ((continuousV.mul smooth.continuous).mul smooth.continuous).continuousOn.integrableOn_compact compact
  rw [integral_sub (integrable_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j _ => integrableTerm i j))) integrablePotential]
  congr 1
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => integrableTerm i j))]
  apply Finset.sum_congr rfl
  intro i _
  exact integral_finsetSum _ (fun j _ => integrableTerm i j)

/-- C1 convergence of the constructed compact convolutions gives
convergence of the genuine coordinate quadratic energy. -/
theorem coordinate_energy_smooth_approx_tendsto
    {a : ι → ι → E → ℝ} {V : E → ℝ} (directions : ι → E)
    (continuousA : ∀ i j,Continuous (a i j)) (continuousV : Continuous V)
    {f : E → ℝ} (smooth : ContDiff ℝ 1 f) (compact : HasCompactSupport f) :
    Tendsto (fun n => coordinateQuadraticEnergy a V directions (smoothCompactApprox f n))
      atTop (𝓝 (coordinateQuadraticEnergy a V directions f)) := by
  obtain ⟨K,compactK,supportK⟩ := smoothCompactApprox_common_support compact
  let S := K∪tsupport f
  have compactS : IsCompact S := compactK.union compact.isCompact
  have supportF : tsupport f⊆S := subset_union_right
  have supportApprox (n : ℕ) : tsupport (smoothCompactApprox f n)⊆S :=
    (supportK n).trans subset_union_left
  have cd (i : ι) : Continuous (fun x => fderiv ℝ f x (directions i)) :=
    (smooth.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have smoothApprox (n : ℕ) : ContDiff ℝ 1 (smoothCompactApprox f n) :=
    (smoothCompactApprox_smooth smooth.continuous n).of_le (by simp)
  have cda (n : ℕ) (i : ι) : Continuous
      (fun x => fderiv ℝ (smoothCompactApprox f n) x (directions i)) :=
    ((smoothApprox n).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have termLimit (i j : ι) := compact_weighted_product_integral_tendsto (μ := volume) compactS
    (continuousA i j) (cd i) (cd j) (fun n => cda n i) (fun n => cda n j)
    (smoothCompactApprox_directional_uniform smooth compact (directions i)).tendstoUniformlyOn
    (smoothCompactApprox_directional_uniform smooth compact (directions j)).tendstoUniformlyOn
  have uniformF := smoothCompactApprox_uniform (compact.uniformContinuous_of_continuous smooth.continuous)
  have potentialLimit := compact_weighted_product_integral_tendsto (μ := volume) compactS
    continuousV smooth.continuous smooth.continuous
    (fun n => (smoothApprox n).continuous) (fun n => (smoothApprox n).continuous)
    uniformF.tendstoUniformlyOn uniformF.tendstoUniformlyOn
  have splitF := (coordinate_energy_restrict_support a V directions f compactS.measurableSet supportF).trans
    (coordinate_energy_split_on_compact directions continuousA continuousV smooth compactS)
  have splitApprox (n : ℕ) :=
    (coordinate_energy_restrict_support a V directions (smoothCompactApprox f n)
      compactS.measurableSet (supportApprox n)).trans
    (coordinate_energy_split_on_compact directions continuousA continuousV (smoothApprox n) compactS)
  simp_rw [splitApprox,splitF]
  exact (tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ => termLimit i j))).sub
    potentialLimit

/-- Smooth compact stability implies C1 compact stability; the smooth
approximants and convergence of every term have been constructed. -/
theorem coordinate_stability_extends_to_c1
    {a : ι → ι → E → ℝ} {V : E → ℝ} (directions : ι → E)
    (continuousA : ∀ i j,Continuous (a i j)) (continuousV : Continuous V)
    (stable : ∀ f : E → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f →
      0≤coordinateQuadraticEnergy a V directions f)
    {f : E → ℝ} (smooth : ContDiff ℝ 1 f) (compact : HasCompactSupport f) :
    0≤coordinateQuadraticEnergy a V directions f :=
  ge_of_tendsto (coordinate_energy_smooth_approx_tendsto directions continuousA continuousV smooth compact)
    (Filter.Eventually.of_forall fun n => stable _
      (smoothCompactApprox_smooth smooth.continuous n) (smoothCompactApprox_compact compact n))

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.coordinate_stability_extends_to_c1
