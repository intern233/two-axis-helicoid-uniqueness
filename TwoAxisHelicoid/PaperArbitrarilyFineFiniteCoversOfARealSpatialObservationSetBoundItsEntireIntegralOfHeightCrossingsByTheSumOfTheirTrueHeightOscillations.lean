import TwoAxisHelicoid.PaperTheCountingMeasureOfActualCompactPhysicalHeightFibersIsMeasurableAndIsExactlyTheSupremumOfItsFiniteSeparatedMultiplicityTests
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric MeasureTheory
open scoped Topology ENNReal BigOperators
/-- Compact, curved observation arcs may overlap. Every distinct finite family of physical crossing points is eventually separated by the covering pieces. Thus the actual counting integral is paid once by the ranges swept in height by those pieces. -/
theorem arbitrarily_fine_finite_physical_covers_control_the_integrated_count_of_all_true_height_crossings_by_the_sum_of_the_height_ranges
    {X:Type*}[MetricSpace X][MeasurableSpace X][BorelSpace X](h:X→ℝ)(K:Set X)(μ:Measure ℝ)
    (k:ℕ→ℕ)(V:(n:ℕ)→Fin (k n)→Set X)(J:(n:ℕ)→Fin (k n)→Set ℝ)
    (cover:∀n,∀x∈K,∃i,x∈V n i)(width:∀n i,∀x∈V n i,∀y∈V n i,dist x y≤1/((n:ℝ)+1))
    (range:∀n i,∀x∈V n i,h x∈J n i)(meas:∀n i,MeasurableSet (J n i)):
    ∫⁻c,physicalLevelCrossingMass h K c ∂μ≤liminf (fun n=>∑i,μ (J n i)) atTop:=by
  classical
  let g(n:ℕ)(c:ℝ):ℝ≥0∞:=∑i:Fin (k n),(J n i).indicator (fun _=>(1:ℝ≥0∞)) c
  have mg(n:ℕ):Measurable (g n):=Finset.measurable_sum _ (fun i _=>measurable_const.indicator (meas n i))
  have finite(c:ℝ)(m:ℕ)(many:c∈physicalLevelsWithManyCrossings h K m):∀ᶠ n in atTop,(m:ℝ≥0∞)≤g n c:=by
    obtain ⟨p,inj,ok⟩:=many
    have step(i j:Fin m):∀ᶠn:ℕ in atTop,i≠j→1/((n:ℝ)+1)<dist (p i) (p j):=by
      by_cases eq:i=j
      · exact Eventually.of_forall (fun _ ne=>(ne eq).elim)
      · exact ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually_lt_const (dist_pos.mpr (inj.ne eq))).mono (fun _ x _=>x)
    filter_upwards [eventually_all.mpr (fun i=>eventually_all.mpr (step i))] with n sep
    choose idx loc using fun i:Fin m=>cover n (p i) (ok i).1
    let ids:=Finset.univ.filter (fun j:Fin (k n)=>c∈J n j)
    have val(i:Fin m):c∈J n (idx i):=by rw [←(ok i).2];exact range n _ _ (loc i)
    let ix(i:Fin m):↥ids:=⟨idx i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,val i⟩⟩
    have one:Injective ix:=by
      intro i j eq
      by_contra ne
      have idxEq:idx i=idx j:=congrArg Subtype.val eq
      exact (sep i j ne).not_ge (width n _ _ (loc i) _ (idxEq.symm ▸ loc j))
    have card:m ≤ ids.card:=by simpa using Fintype.card_le_of_injective ix one
    have id: g n c=(ids.card:ℝ≥0∞):=by simp [g,ids,Set.indicator_apply,Finset.sum_boole]
    rw [id];exact_mod_cast card
  have bound(c:ℝ):physicalLevelCrossingMass h K c≤liminf (fun n=>g n c) atTop:=by
    apply (physicalLevelCrossingMass_le_iff_finite_multiplicity_tests h K c _).mpr
    intro m hm
    exact le_liminf_of_le (by isBoundedDefault) (finite c m hm)
  have mass(n:ℕ):∫⁻c,g n c ∂μ=∑i,μ (J n i):=by
    dsimp only [g]
    rw [lintegral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [lintegral_indicator (meas n i)]
      simp
    · exact fun i _=>measurable_const.indicator (meas n i)
  calc _≤∫⁻c,liminf (fun n=>g n c) atTop ∂μ:=lintegral_mono bound
       _≤liminf (fun n=>∫⁻c,g n c ∂μ) atTop:=lintegral_liminf_le mg
       _=_:=by simp only [mass]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.arbitrarily_fine_finite_physical_covers_control_the_integrated_count_of_all_true_height_crossings_by_the_sum_of_the_height_ranges
