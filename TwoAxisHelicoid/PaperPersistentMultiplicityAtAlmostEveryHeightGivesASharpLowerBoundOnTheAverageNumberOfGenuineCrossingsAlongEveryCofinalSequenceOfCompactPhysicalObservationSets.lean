import TwoAxisHelicoid.PaperTheHeightsWithAnySpecifiedNumberOfDistinctActualCrossingsOfACompactPhysicalObservationSetFormABorelSet
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function MeasureTheory
open scoped Topology ENNReal
/-- This is counting measure of the actual points, including tangencies as single points. -/
def physicalLevelCrossingMass {X:Type*}[MeasurableSpace X](h:X→ℝ)(K:Set X)(c:ℝ):ℝ≥0∞:=
  Measure.count (K∩h ⁻¹' {c})
theorem any_prescribed_finite_family_of_distinct_points_counts_toward_the_true_physical_crossing_mass
    {X:Type*}[MeasurableSpace X][MeasurableSingletonClass X](h:X→ℝ)(K:Set X){c:ℝ}{m:ℕ}
    (many:c∈physicalLevelsWithManyCrossings h K m):(m:ℝ≥0∞)≤physicalLevelCrossingMass h K c:=by
  classical
  obtain ⟨f,inj,ok⟩:=many
  let pts:=Finset.univ.map (⟨f,inj⟩:Fin m↪X)
  have inc:(pts:Set X)⊆K∩h ⁻¹' {c}:=by
    intro p hp
    obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp (show p∈pts from hp)
    exact ok i
  calc (m:ℝ≥0∞)=Measure.count (pts:Set X):=by rw [Measure.count_apply_finset];simp [pts]
       _≤_:=measure_mono inc
/-- The lower bound survives nonuniform thresholds in the physical radius and any countable exceptional set of heights. Fatou is applied to bounded Borel multiplicity events. -/
theorem persistent_true_multiplicity_at_almost_every_height_forces_its_full_average_cost_on_any_sequence_of_compact_observation_sets
    {X:Type*}[MetricSpace X][MeasurableSpace X][BorelSpace X](h:X→ℝ)(hc:Continuous h)
    (K:ℕ→Set X)(ck:∀n,IsCompact (K n))(μ:Measure ℝ)(m:ℕ)
    (hit:∀ᵐc∂μ,∀ᶠ n in atTop,c∈physicalLevelsWithManyCrossings h (K n) m):
    (m:ℝ≥0∞)*μ univ≤liminf (fun n=>∫⁻ c,physicalLevelCrossingMass h (K n) c ∂μ) atTop:=by
  classical
  let levels(n:ℕ):=physicalLevelsWithManyCrossings h (K n) m
  let f(n:ℕ):ℝ→ℝ≥0∞:=(levels n).indicator (fun _=>(m:ℝ≥0∞))
  have mf(n:ℕ):Measurable (f n):=measurable_const.indicator (the_heights_with_a_prescribed_number_of_distinct_points_on_a_compact_physical_observation_set_are_borel h hc _ (ck n) m)
  have eq:(fun _:ℝ=>(m:ℝ≥0∞))=ᵐ[μ]fun c=>liminf (fun n=>f n c) atTop:=by
    filter_upwards [hit] with c good
    have pin:(fun n=>f n c)=ᶠ[atTop] fun _=>(m:ℝ≥0∞):=good.mono (fun n hn=>Set.indicator_of_mem (show c∈levels n from hn) _)
    exact ((tendsto_const_nhds.congr' pin.symm).liminf_eq).symm
  have cost(n:ℕ):∫⁻c,f n c ∂μ≤∫⁻c,physicalLevelCrossingMass h (K n) c ∂μ:=by
    apply lintegral_mono
    intro c
    by_cases yes:c∈levels n
    · rw [show f n c=(m:ℝ≥0∞) from Set.indicator_of_mem yes _]
      exact any_prescribed_finite_family_of_distinct_points_counts_toward_the_true_physical_crossing_mass h (K n) yes
    · simp [f,Set.indicator_of_notMem yes]
  calc (m:ℝ≥0∞)*μ univ=∫⁻(_:ℝ),(m:ℝ≥0∞) ∂μ:=by simp
       _=∫⁻c,liminf (fun n=>f n c) atTop ∂μ:=lintegral_congr_ae eq
       _≤liminf (fun n=>∫⁻c,f n c ∂μ) atTop:=lintegral_liminf_le mf
       _≤_:=liminf_le_liminf (Eventually.of_forall cost)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.persistent_true_multiplicity_at_almost_every_height_forces_its_full_average_cost_on_any_sequence_of_compact_observation_sets
