import TwoAxisHelicoid.PaperInfinitelyManyDistinctProperPhysicalLinesInOneHeightForceArbitraryTrueSphereCrossingMultiplicityEventually
import TwoAxisHelicoid.PaperPersistentMultiplicityAtAlmostEveryHeightGivesASharpLowerBoundOnTheAverageNumberOfGenuineCrossingsAlongEveryCofinalSequenceOfCompactPhysicalObservationSets
import TwoAxisHelicoid.PaperEveryNonfillableOriginalSurfaceHasInfinitelyManyWholeProperPlaneSectionsAtEveryRegularHeightThroughEachIdealWindow
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex MeasureTheory
open scoped Topology ENNReal Manifold ContDiff RealInnerProductSpace
/-- Every exact physical sphere eventually carries any prescribed finite number of true crossings of almost every height if the given conformal structure fails to fill. -/
theorem a_nonfillable_ordinary_original_surface_has_all_finite_actual_sphere_multiplicities_eventually_at_each_generic_height_in_every_spatial_direction
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (m:E3)(hm:‖m‖=1):
    ∃A:Set ℝ,A.Countable ∧ ∀c∉A,∀n:ℕ,∀ᶠ R:ℝ in atTop,
      c∈physicalLevelsWithManyCrossings (fun p:E3=>inner ℝ p m) (M∩sphere 0 R) n:=by
  let _:=S
  obtain ⟨s,hs⟩:=raw
  obtain ⟨d,r,R,t,F,rp,_,_,_,_,_,_,_,_,lines⟩:=every_nonfillable_original_surface_has_infinitely_many_whole_proper_plane_lines_through_each_ideal_window_at_each_regular_height s hs normal hS no
  obtain ⟨A,ac,levels⟩:=lines m hm
  refine ⟨A,ac,?_⟩
  intro c hc
  obtain ⟨G,_,den,points⟩:=levels c hc
  obtain ⟨y,hy⟩:=den.nonempty
  have ru:‖(r:ℂ)‖=r:=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
  have many:=points y hy (r:ℂ) ru univ univ_mem (r+1) (by linarith) 0
  apply infinitely_many_distinct_whole_proper_components_at_one_physical_height_force_every_prescribed_number_of_distinct_points_on_all_large_spheres
  apply many.mono
  rintro C ⟨p,_,_,_,_,_,eq,_,k,_,pr⟩
  exact ⟨⟨p,eq⟩,k,pr⟩
/-- No filling or coordinate at the puncture is an input. The interval need not be far from the core and the spatial direction and sequence of radii can be chosen freely. -/
theorem any_original_surface_with_finite_lower_limit_of_mean_actual_sphere_crossing_multiplicity_in_one_bounded_nonempty_height_interval_admits_a_conformal_one_point_filling
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (m:E3)(hm:‖m‖=1){l u:ℝ}(lu:l<u)(r:ℕ→ℝ)(far:Tendsto r atTop atTop)
    (cost:liminf (fun i=>∫⁻c in Ioo l u,physicalLevelCrossingMass (fun p:E3=>inner ℝ p m) (M∩sphere 0 (r i)) c) atTop < ⊤):
    letI:=S
    ∃T:ChartedSpace ℂ (OnePoint M),letI:=T
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M):=by
  let _:=S
  by_contra no
  obtain ⟨A,ac,all⟩:=a_nonfillable_ordinary_original_surface_has_all_finite_actual_sphere_multiplicities_eventually_at_each_generic_height_in_every_spatial_direction raw normal hS no m hm
  let μ:=volume.restrict (Ioo l u)
  let K(i:ℕ):Set E3:=M∩sphere 0 (r i)
  let V:=liminf (fun i=>∫⁻c,physicalLevelCrossingMass (fun p:E3=>inner ℝ p m) (K i) c ∂μ) atTop
  have finite:V ≠ ⊤:=cost.ne
  have cm:IsClosed M:=by obtain ⟨s,hs⟩:=raw;exact hs ▸ (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isClosed_range
  have ck(i:ℕ):IsCompact (K i):=by rw [show K i=sphere 0 (r i)∩M by exact inter_comm _ _];exact (isCompact_sphere _ _).inter_right cm
  have reg:∀ᵐ c ∂μ,c∉A:=ac.ae_notMem _
  have width:μ univ=ENNReal.ofReal (u-l):=by simp [μ,Real.volume_Ioo]
  obtain ⟨n,hn⟩:=exists_nat_gt (V.toReal/(u-l))
  have hits:∀ᵐc∂μ,∀ᶠ i in atTop,c∈physicalLevelsWithManyCrossings (fun p:E3=>inner ℝ p m) (K i) n:=reg.mono fun c hc=>far.eventually (all c hc n)
  have expense:=persistent_true_multiplicity_at_almost_every_height_forces_its_full_average_cost_on_any_sequence_of_compact_observation_sets (fun p:E3=>inner ℝ p m) (continuous_id.inner continuous_const) K ck μ n hits
  change (n:ℝ≥0∞)*μ univ ≤ V at expense
  rw [width] at expense
  have bd:=ENNReal.toReal_mono finite expense
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (sub_nonneg.mpr lu.le)] at bd
  exact ((div_lt_iff₀ (sub_pos.mpr lu)).mp hn).not_ge bd
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_original_surface_with_finite_lower_limit_of_mean_actual_sphere_crossing_multiplicity_in_one_bounded_nonempty_height_interval_admits_a_conformal_one_point_filling
