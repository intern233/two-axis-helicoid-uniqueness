import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.UniformSpace.HeineCantor

set_option autoImplicit false
namespace TwoAxisHelicoid
open Set Filter MeasureTheory
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsLocallyFiniteMeasure μ]

/-- Uniform convergence on a fixed compact set gives the weighted
product integral limit, with its domination proved from compactness. -/
theorem compact_weighted_product_integral_tendsto
    {K : Set E} (compact : IsCompact K) {a u v : E → ℝ}
    (continuousA : Continuous a) (continuousU : Continuous u) (continuousV : Continuous v)
    {un vn : ℕ → E → ℝ} (continuousUn : ∀ n, Continuous (un n))
    (continuousVn : ∀ n, Continuous (vn n))
    (convergesU : TendstoUniformlyOn un u atTop K)
    (convergesV : TendstoUniformlyOn vn v atTop K) :
    Tendsto (fun n => ∫ x in K,a x*un n x*vn n x ∂μ) atTop
      (𝓝 (∫ x in K,a x*u x*v x ∂μ)) := by
  obtain ⟨A,boundA⟩ := compact.bddAbove_image continuousA.norm.continuousOn
  obtain ⟨U,boundU⟩ := compact.bddAbove_image continuousU.norm.continuousOn
  obtain ⟨V,boundV⟩ := compact.bddAbove_image continuousV.norm.continuousOn
  let C := max A 0+1
  let D := max U 0+1
  let F := max V 0+1
  have hC : 0≤C := by dsimp [C]; positivity
  have hD : 0≤D := by dsimp [D]; positivity
  have hF : 0≤F := by dsimp [F]; positivity
  have aBound : ∀ x∈K, ‖a x‖≤C := fun x hx =>
    (boundA (mem_image_of_mem _ hx)).trans (by dsimp [C]; linarith [le_max_left A 0])
  have eventualU : ∀ᶠ n in atTop,∀ x∈K, ‖un n x‖≤D :=
    (uniformContinuous_norm.comp_tendstoUniformlyOn convergesU).eventually_forall_le
      (by dsimp [D]; linarith [le_max_left U 0])
      (fun x hx => boundU (mem_image_of_mem _ hx))
  have eventualV : ∀ᶠ n in atTop,∀ x∈K, ‖vn n x‖≤F :=
    (uniformContinuous_norm.comp_tendstoUniformlyOn convergesV).eventually_forall_le
      (by dsimp [F]; linarith [le_max_left V 0])
      (fun x hx => boundV (mem_image_of_mem _ hx))
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ : E => C*D*F)
  · exact Filter.Eventually.of_forall fun n =>
      ((continuousA.mul (continuousUn n)).mul (continuousVn n)).aestronglyMeasurable
  · filter_upwards [eventualU,eventualV] with n hu hv
    filter_upwards [ae_restrict_mem compact.measurableSet] with x hx
    rw [norm_mul,norm_mul]
    exact mul_le_mul (mul_le_mul (aBound x hx) (hu x hx) (norm_nonneg _) hC)
      (hv x hx) (norm_nonneg _) (mul_nonneg hC hD)
  · exact continuous_const.continuousOn.integrableOn_compact compact
  · filter_upwards [ae_restrict_mem compact.measurableSet] with x hx
    exact (tendsto_const_nhds.mul (convergesU.tendsto_at hx)).mul (convergesV.tendsto_at hx)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.compact_weighted_product_integral_tendsto
