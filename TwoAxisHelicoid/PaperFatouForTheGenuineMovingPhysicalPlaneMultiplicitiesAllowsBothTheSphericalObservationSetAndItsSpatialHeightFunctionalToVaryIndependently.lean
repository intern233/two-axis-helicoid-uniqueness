import TwoAxisHelicoid.PaperTheCountingMeasureOfActualCompactPhysicalHeightFibersIsMeasurableAndIsExactlyTheSupremumOfItsFiniteSeparatedMultiplicityTests
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric MeasureTheory
open scoped Topology ENNReal
theorem eventually_persistent_moving_plane_multiplicities_pay_their_true_lower_average_cost_on_any_sequence_of_compact_physical_observations
    {X:Type*}[MetricSpace X][MeasurableSpace X][BorelSpace X](h:ℕ→X→ℝ)(hc:∀i,Continuous (h i))
    (K:ℕ→Set X)(ck:∀n,IsCompact (K n))(μ:Measure ℝ)(m:ℕ)
    (hit:∀ᵐc∂μ,∀ᶠ n in atTop,c∈physicalLevelsWithManyCrossings (h n) (K n) m):
    (m:ℝ≥0∞)*μ univ≤liminf (fun n=>∫⁻ c,physicalLevelCrossingMass (h n) (K n) c ∂μ) atTop:=by
  let f(n:ℕ):ℝ→ℝ≥0∞:=physicalLevelCrossingMass (h n) (K n)
  have inf:∀ᵐc∂μ,(m:ℝ≥0∞)≤liminf (fun n=>f n c) atTop:=by
    filter_upwards [hit] with c events
    exact le_liminf_of_le (by isBoundedDefault) (events.mono fun n hn=>any_prescribed_finite_family_of_distinct_points_counts_toward_the_true_physical_crossing_mass (h n) (K n) hn)
  calc (m:ℝ≥0∞)*μ univ=∫⁻(_c:ℝ),(m:ℝ≥0∞) ∂μ:=by simp
       _ ≤ ∫⁻c,liminf (fun n=>f n c) atTop ∂μ:=lintegral_mono_ae inf
       _ ≤ _:=lintegral_liminf_le fun n=>the_genuine_compact_physical_height_crossing_mass_is_measurable_as_the_supremum_of_its_borel_multiplicity_tests (h n) (hc n) (K n) (ck n)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.eventually_persistent_moving_plane_multiplicities_pay_their_true_lower_average_cost_on_any_sequence_of_compact_physical_observations
