import TwoAxisHelicoid.PaperPersistentMultiplicityAtAlmostEveryHeightGivesASharpLowerBoundOnTheAverageNumberOfGenuineCrossingsAlongEveryCofinalSequenceOfCompactPhysicalObservationSets
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric MeasureTheory
open scoped Topology ENNReal
theorem physicalLevelCrossingMass_le_iff_finite_multiplicity_tests {X:Type*}[MeasurableSpace X][MeasurableSingletonClass X]
    (h:X→ℝ)(K:Set X)(c:ℝ)(B:ℝ≥0∞):
    physicalLevelCrossingMass h K c≤B ↔ ∀m:ℕ,c∈physicalLevelsWithManyCrossings h K m → (m:ℝ≥0∞)≤B:=by
  constructor
  · exact fun bd m many=>(any_prescribed_finite_family_of_distinct_points_counts_toward_the_true_physical_crossing_mass h K many).trans bd
  intro test
  let s:=K∩h ⁻¹' {c}
  have fin(m:ℕ)(card:(m:ℕ∞)≤ s.encard):c∈physicalLevelsWithManyCrossings h K m:=by
    obtain ⟨f,ok,inj⟩:=(s.le_encard_iff_exists_fin_injective m).mp card
    exact ⟨f,inj,ok⟩
  change Measure.count s≤B
  rcases s.finite_or_infinite with small|inf
  · let n:=small.toFinset.card
    have eq:s.encard=(n:ℕ∞):=small.encard_eq_coe_toFinset_card
    rw [Measure.count_apply_finite s small]
    exact test n (fin n eq.ge)
  · rw [Measure.count_apply_infinite inf]
    exact le_of_tendsto' ENNReal.tendsto_nat_nhds_top (fun m=>test m (fin m (by rw [inf.encard_eq];exact le_top)))
theorem the_genuine_compact_physical_height_crossing_mass_is_measurable_as_the_supremum_of_its_borel_multiplicity_tests
    {X:Type*}[MetricSpace X][MeasurableSpace X][BorelSpace X](h:X→ℝ)(hc:Continuous h)(K:Set X)(ck:IsCompact K):
    Measurable (physicalLevelCrossingMass h K):=by
  classical
  let f(m:ℕ):ℝ→ℝ≥0∞:=(physicalLevelsWithManyCrossings h K m).indicator (fun _=>(m:ℝ≥0∞))
  have eq(c:ℝ):physicalLevelCrossingMass h K c=⨆m:ℕ,f m c:=by
    apply le_antisymm
    · apply (physicalLevelCrossingMass_le_iff_finite_multiplicity_tests h K c _).mpr
      intro m yes
      exact (show (m:ℝ≥0∞)=f m c by simp [f,yes]).trans_le (le_iSup (fun j=>f j c) m)
    · apply iSup_le
      intro m
      by_cases yes:c∈physicalLevelsWithManyCrossings h K m
      · simpa only [f,Set.indicator_of_mem yes] using any_prescribed_finite_family_of_distinct_points_counts_toward_the_true_physical_crossing_mass h K yes
      · simp [f,yes]
  rw [show physicalLevelCrossingMass h K=(fun c=>⨆m:ℕ,f m c) from funext eq]
  exact Measurable.iSup (fun m=>measurable_const.indicator (the_heights_with_a_prescribed_number_of_distinct_points_on_a_compact_physical_observation_set_are_borel h hc K ck m))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_genuine_compact_physical_height_crossing_mass_is_measurable_as_the_supremum_of_its_borel_multiplicity_tests
