import TwoAxisHelicoid.PaperForEveryContinuousActualScalarHeightAlongACompactArcTheIntegralOfItsTrueLevelMultiplicityOnAnyWindowIsBoundedByItsClippedTotalVariation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric MeasureTheory
open scoped Topology ENNReal BigOperators
theorem the_counting_measure_of_an_arbitrary_image_never_exceeds_the_counting_measure_of_its_actual_source
    {X Y:Type*}[MeasurableSpace X][MeasurableSingletonClass X][MeasurableSpace Y][MeasurableSingletonClass Y](f:X→Y)(s:Set X):
    Measure.count (f '' s)≤Measure.count s:=by
  classical
  rcases s.finite_or_infinite with fin|inf
  · lift s to Finset X using fin
    rw [←Finset.coe_image,Measure.count_apply_finset,Measure.count_apply_finset]
    exact_mod_cast Finset.card_image_le
  · rw [Measure.count_apply_infinite inf];exact le_top
/-- The arcs need cover only the tested height window; repeated coverings, tangencies, and arbitrary behavior outside it are permitted. -/
theorem genuine_physical_crossing_mass_integrated_in_one_window_is_paid_by_the_total_clipped_height_variation_of_any_finite_cover_by_actual_arcs
    {X:Type*}[MetricSpace X][MeasurableSpace X][BorelSpace X](h:X→ℝ)(hc:Continuous h)(K:Set X)(l u:ℝ)
    {ι:Type*}[Fintype ι](γ:ι→C(ℝ,X))
    (cover:∀p∈K,h p∈Ioo l u→∃i:ι,∃t∈Icc (0:ℝ) 1,γ i t=p):
    ∫⁻c in Ioo l u,physicalLevelCrossingMass h K c≤∑i:ι,eVariationOn (physicalHeightClippedToWindow l u ∘ h ∘ γ i) (Icc (0:ℝ) 1):=by
  classical
  let μ:=volume.restrict (Ioo l u)
  let P(i:ι)(c:ℝ):Set ℝ:=Icc 0 1∩(h∘γ i) ⁻¹' {c}
  let f(i:ι):ℝ→ℝ≥0∞:=physicalLevelCrossingMass (h∘γ i) (Icc (0:ℝ) 1)
  have mf(i:ι):Measurable (f i):=the_genuine_compact_physical_height_crossing_mass_is_measurable_as_the_supremum_of_its_borel_multiplicity_tests _ (hc.comp (γ i).continuous) _ isCompact_Icc
  have per(c:ℝ)(cc:c∈Ioo l u):physicalLevelCrossingMass h K c≤∑i:ι,f i c:=by
    have inc:K∩h ⁻¹' {c}⊆⋃i:ι,(γ i) '' P i c:=by
      intro q hq
      obtain ⟨i,t,ht,eq⟩:=cover q hq.1 (show h q∈Ioo l u by rw [show h q=c from hq.2];exact cc)
      exact mem_iUnion.mpr ⟨i,t,⟨ht,show h (γ i t)=c by rw [eq];exact hq.2⟩,eq⟩
    calc _≤Measure.count (⋃i:ι,(γ i) '' P i c):=measure_mono inc
         _≤∑'i:ι,Measure.count ((γ i) '' P i c):=measure_iUnion_le _
         _≤∑'i:ι,f i c:=ENNReal.tsum_le_tsum (fun i=>the_counting_measure_of_an_arbitrary_image_never_exceeds_the_counting_measure_of_its_actual_source (γ i) (P i c))
         _=_:=tsum_fintype _
  calc _≤∫⁻c,∑i:ι,f i c ∂μ:=lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono (fun c hc=>per c hc))
       _=∑i:ι,∫⁻c,f i c ∂μ:=lintegral_finsetSum _ (fun i _=>mf i)
       _≤_:=Finset.sum_le_sum (fun i _=>the_integral_of_actual_level_multiplicity_of_a_continuous_material_height_on_any_window_is_bounded_by_its_clipped_total_variation _ ((hc.comp (γ i).continuous).continuousOn) l u)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.genuine_physical_crossing_mass_integrated_in_one_window_is_paid_by_the_total_clipped_height_variation_of_any_finite_cover_by_actual_arcs
