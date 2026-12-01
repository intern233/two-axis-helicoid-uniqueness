import TwoAxisHelicoid.CoordinateEnergyApproximation
import TwoAxisHelicoid.LocalCompactApproximation

set_option autoImplicit false
namespace TwoAxisHelicoid
open Set Filter MeasureTheory
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [HasContDiffBump E]
  [MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure E)]
  {ι : Type*} [Fintype ι]

/-- Local smooth stability extends to C1 tests with compact support
inside the same open patch. The approximants eventually remain there. -/
theorem coordinate_local_stability_extends_to_c1
    {a : ι → ι → E → ℝ} {V : E → ℝ} (directions : ι → E)
    (continuousA : ∀ i j,Continuous (a i j)) (continuousV : Continuous V)
    {U : Set E} (openU : IsOpen U)
    (stable : ∀ f : E → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f⊆U →
      0≤coordinateQuadraticEnergy a V directions f)
    {f : E → ℝ} (smooth : ContDiff ℝ 1 f) (compact : HasCompactSupport f)
    (inside : tsupport f⊆U) :
    0≤coordinateQuadraticEnergy a V directions f := by
  apply ge_of_tendsto
    (coordinate_energy_smooth_approx_tendsto directions continuousA continuousV smooth compact)
  filter_upwards [smoothCompactApprox_support_eventually compact openU inside] with n support
  exact stable _ (smoothCompactApprox_smooth smooth.continuous n)
    (smoothCompactApprox_compact compact n) support

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.coordinate_local_stability_extends_to_c1
