import TwoAxisHelicoid.PaperFailureOfConformalFillingOfAnOriginalSurfaceForcesInfiniteLimitingMeanSphereCrossingMultiplicityInEveryPositiveWidthAffineHeightWindow
import TwoAxisHelicoid.PaperEveryHolomorphicOnePointFillingOfTheActualSurfaceSuppliesAGenuineHolomorphicPuncturedDiskChart
import TwoAxisHelicoid.PaperAnEssentialActualHeightDifferentialHasInfinitelyManyGlobalComponentsInEveryGenericHighPhysicalPlane
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex MeasureTheory
open scoped Topology ENNReal Manifold ContDiff RealInnerProductSpace
theorem finite_mean_sphere_crossing_multiplicities_in_arbitrarily_high_original_height_windows_force_a_genuine_holomorphic_puncture_and_a_meromorphic_height_differential_without_any_input_filling
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (windows:∀D:ℝ,∃l u:ℝ,D<l ∧ l<u ∧ ∃r:ℕ→ℝ,Tendsto r atTop atTop ∧
      liminf (fun i=>∫⁻c in Ioo l u,physicalLevelCrossingMass (fun p:E3=>p 2) (M∩sphere 0 (r i)) c) atTop < ⊤):
    letI:=S
    (∃T:ChartedSpace ℂ (OnePoint M),letI:=T
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M)) ∧
    (∃E:PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M) ∧
    ∀E:PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
      let Y:=(fun p:M=>WithLp.ofLp (p:E3))∘E.coord.symm
      MeromorphicAt (fun z=>immersionComplexCoefficient Y z 2) 0:=by
  let _:=S
  obtain ⟨l,u,_,lu,r,far,cost⟩:=windows 0
  let m:E3:=EuclideanSpace.single 2 (1:ℝ)
  have unit:‖m‖=1:=by simp [m]
  have coord(p:E3):inner ℝ p m=p 2:=by simp [m,EuclideanSpace.inner_single_right]
  have fill:=any_original_surface_with_finite_lower_limit_of_mean_actual_sphere_crossing_multiplicity_in_one_bounded_nonempty_height_interval_admits_a_conformal_one_point_filling raw normal hS m unit lu r far (by simpa only [coord] using cost)
  refine ⟨fill,a_holomorphic_one_point_filling_of_an_original_induced_structure_yields_an_actual_holomorphic_punctured_disk_coordinate raw hS fill,?_⟩
  intro E he Y
  by_contra essential
  obtain ⟨A,ac,H,bad⟩:=an_essential_actual_height_differential_forces_infinitely_many_global_components_in_every_generic_high_physical_plane raw normal hS E he essential
  obtain ⟨B,bc,D,lines⟩:=the_whole_component_of_each_actual_generic_high_horizontal_plane_section_is_a_properly_embedded_real_line raw
  obtain ⟨l,u,dl,lu,r,far,cost⟩:=windows (max H D)
  let μ:=volume.restrict (Ioo l u)
  let K(i:ℕ):Set E3:=M∩sphere 0 (r i)
  let V:=liminf (fun i=>∫⁻c,physicalLevelCrossingMass (fun p:E3=>p 2) (K i) c ∂μ) atTop
  have finite:V ≠ ⊤:=cost.ne
  have cm:IsClosed M:=by obtain ⟨s,hs⟩:=raw;exact hs ▸ (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isClosed_range
  have ck(i:ℕ):IsCompact (K i):=by rw [show K i=sphere 0 (r i)∩M by exact inter_comm _ _];exact (isCompact_sphere _ _).inter_right cm
  have ex:∀ᵐ c ∂μ,c∉A∪B:=(ac.union bc).ae_notMem _
  have side:∀ᵐ c ∂μ,c∈Ioo l u:=ae_restrict_mem measurableSet_Ioo
  have width:μ univ=ENNReal.ofReal (u-l):=by simp [μ,Real.volume_Ioo]
  obtain ⟨n,hn⟩:=exists_nat_gt (V.toReal/(u-l))
  have hits:∀ᵐc∂μ,∀ᶠ i in atTop,c∈physicalLevelsWithManyCrossings (fun p:E3=>p 2) (K i) n:=by
    filter_upwards [side,ex] with c cc clear
    have high:max H D < |c|:=(dl.trans cc.1).trans_le (le_abs_self c)
    have many:=bad c ((le_max_left H D).trans_lt high) (fun a=>clear (Or.inl a))
    apply far.eventually (p:=fun R:ℝ=>c∈physicalLevelsWithManyCrossings (fun p:E3=>p 2) (M∩sphere 0 R) n)
    apply infinitely_many_distinct_whole_proper_components_at_one_physical_height_force_every_prescribed_number_of_distinct_points_on_all_large_spheres
    apply many.mono
    rintro C ⟨p,rfl⟩
    obtain ⟨k,_,pr⟩:=lines c ((le_max_right H D).trans_lt high) (fun b=>clear (Or.inr b)) p
    exact ⟨⟨p,rfl⟩,k,pr⟩
  have expense:=persistent_true_multiplicity_at_almost_every_height_forces_its_full_average_cost_on_any_sequence_of_compact_observation_sets (fun p:E3=>p 2) (_root_.PiLp.continuous_apply 2 _ 2) K ck μ n hits
  change (n:ℝ≥0∞)*μ univ ≤ V at expense
  rw [width] at expense
  have bd:=ENNReal.toReal_mono finite expense
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (sub_nonneg.mpr lu.le)] at bd
  exact ((div_lt_iff₀ (sub_pos.mpr lu)).mp hn).not_ge bd
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_mean_sphere_crossing_multiplicities_in_arbitrarily_high_original_height_windows_force_a_genuine_holomorphic_puncture_and_a_meromorphic_height_differential_without_any_input_filling
