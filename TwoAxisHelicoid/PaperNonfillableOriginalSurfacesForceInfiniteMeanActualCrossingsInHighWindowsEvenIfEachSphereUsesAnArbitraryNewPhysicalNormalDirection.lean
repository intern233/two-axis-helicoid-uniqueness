import TwoAxisHelicoid.PaperForEveryConvergentSequenceOfPhysicalNormalDirectionsAllLargeExactSpheresMeetArbitrarilyManyActualPlaneLinesInEveryGenericHighFiberOfANonfillableEnd
import TwoAxisHelicoid.PaperFatouForTheGenuineMovingPhysicalPlaneMultiplicitiesAllowsBothTheSphericalObservationSetAndItsSpatialHeightFunctionalToVaryIndependently
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric MeasureTheory Complex
open scoped Topology ENNReal Manifold ContDiff RealInnerProductSpace
/-- A one-point collar obstruction valid even for normals that rotate with every physical observation. Compactness is used after selecting a sequence realizing the actual lower limit. -/
theorem on_every_nonfillable_collar_the_mean_count_of_actual_spherical_intersections_with_moving_planes_diverges_on_every_high_fixed_positive_width_window
    {M:Set E3}(B:OriginalSphereCountingCollar M)(closed:IsClosed M)
    {l u:ℝ}(high:B.bound < l)(width:l<u)(r:ℕ→ℝ)(far:Tendsto r atTop atTop)(m:ℕ→E3)(mu:∀i,‖m i‖=1):
    liminf (fun i=>∫⁻c in Ioo l u,physicalLevelCrossingMass (fun p:E3=>inner ℝ p (m i)) (M∩sphere 0 (r i)) c) atTop=⊤:=by
  classical
  let μ:=volume.restrict (Ioo l u)
  let cost(i:ℕ):ℝ≥0∞:=∫⁻c,physicalLevelCrossingMass (fun p:E3=>inner ℝ p (m i)) (M∩sphere 0 (r i)) c ∂μ
  let V:=liminf cost atTop
  change V=⊤
  by_contra finite
  obtain ⟨a,exactCost,esc⟩:=exists_seq_tendsto_liminf (f:=atTop) (u:=cost)
  obtain ⟨d,hd,b,inc,con⟩:=(isCompact_sphere (0:E3) 1).isSeqCompact (fun i=>mem_sphere_zero_iff_norm.mpr (mu (a i)))
  let j:=a ∘ b
  have tends:Tendsto j atTop atTop:=esc.comp inc.tendsto_atTop
  have value:Tendsto (cost ∘ j) atTop (𝓝 V):=exactCost.comp inc.tendsto_atTop
  obtain ⟨A,ac,hits⟩:=B.convergence_of_the_physical_directions_with_no_rate_suffices_for_diverging_actual_sphere_multiplicity_at_each_generic_high_level_of_one_nonfillable_collar closed (m ∘ j) (fun i=>mu _) d (mem_sphere_zero_iff_norm.mp hd) con (r ∘ j) (far.comp tends)
  let K(i:ℕ):Set E3:=M∩sphere 0 (r (j i))
  have ck(i:ℕ):IsCompact (K i):=by rw [show K i=sphere 0 (r (j i))∩M by exact inter_comm _ _];exact (isCompact_sphere _ _).inter_right closed
  have reg:∀ᵐc∂μ,c∉A:=ac.ae_notMem _
  have side:∀ᵐ c ∂μ,c∈Ioo l u:=ae_restrict_mem measurableSet_Ioo
  obtain ⟨n,hn⟩:=exists_nat_gt (V.toReal/(u-l))
  have events:∀ᵐc∂μ,∀ᶠ i in atTop,c∈physicalLevelsWithManyCrossings (fun p:E3=>inner ℝ p (m (j i))) (K i) n:=by
    filter_upwards [reg,side] with c good inside
    exact hits c good (high.trans inside.1) n
  have expense:=eventually_persistent_moving_plane_multiplicities_pay_their_true_lower_average_cost_on_any_sequence_of_compact_physical_observations (fun i (p:E3)=>inner ℝ p (m (j i))) (fun _=>continuous_id.inner continuous_const) K ck μ n events
  change (n:ℝ≥0∞)*μ univ ≤ liminf (cost ∘ j) atTop at expense
  rw [value.liminf_eq,show μ univ=ENNReal.ofReal (u-l) by simp [μ,Real.volume_Ioo]] at expense
  have bd:=ENNReal.toReal_mono finite expense
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (sub_nonneg.mpr width.le)] at bd
  exact ((div_lt_iff₀ (sub_pos.mpr width)).mp hn).not_ge bd
theorem finite_mean_actual_sphere_crossings_in_arbitrarily_high_windows_with_completely_unrestricted_radius_dependent_unit_normal_directions_force_the_original_conformal_one_point_filling
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (windows:∀D:ℝ,∃l u:ℝ,D<l ∧ l<u ∧ ∃(r:ℕ→ℝ)(m:ℕ→E3),Tendsto r atTop atTop ∧ (∀i,‖m i‖=1) ∧
      liminf (fun i=>∫⁻c in Ioo l u,physicalLevelCrossingMass (fun p:E3=>inner ℝ p (m i)) (M∩sphere 0 (r i)) c) atTop<⊤):
    letI:=S
    ∃T:ChartedSpace ℂ (OnePoint M),letI:=T
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M):=by
  let _:=S
  by_contra no
  obtain ⟨B⟩:=a_nonfillable_original_surface_supplies_one_common_holomorphic_linear_height_collar_with_infinite_exact_fibers_in_every_spatial_direction raw normal hS no
  have closed:IsClosed M:=by obtain ⟨s,hs⟩:=raw;exact hs ▸ (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isClosed_range
  obtain ⟨l,u,high,width,r,m,far,mu,finite⟩:=windows B.bound
  exact finite.ne (on_every_nonfillable_collar_the_mean_count_of_actual_spherical_intersections_with_moving_planes_diverges_on_every_high_fixed_positive_width_window B closed high width r far m mu)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_mean_actual_sphere_crossings_in_arbitrarily_high_windows_with_completely_unrestricted_radius_dependent_unit_normal_directions_force_the_original_conformal_one_point_filling
