import TwoAxisHelicoid.PaperOnEveryAffinePhysicalHeightPlaneTheTrueLateralProjectedCylinderIsAnExactMaterialSphereAtThePythagoreanRadiusAndItsBoundedSlabIsCompact
import TwoAxisHelicoid.PaperFatouForTheGenuineMovingPhysicalPlaneMultiplicitiesAllowsBothTheSphericalObservationSetAndItsSpatialHeightFunctionalToVaryIndependently
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric MeasureTheory Complex
open scoped Topology ENNReal Manifold ContDiff RealInnerProductSpace
/-- A one-point collar obstruction valid even for normals that rotate with every physical observation. Compactness is used after selecting a sequence realizing the actual lower limit. -/
theorem on_every_nonfillable_collar_the_mean_count_on_actual_projected_cylinders_with_moving_directions_diverges_on_every_fixed_positive_width_window
    {M:Set E3}(B:OriginalSphereCountingCollar M)(deep:∀m:E3,‖m‖=1 → ∀c Q D:ℝ,∃y>Q,
      {z:ℂ|z∈B.region ∧ D < ‖B.X z‖ ∧ directionalComplexHeightOnOriginalCollar B.W m z=(c:ℂ)+I*(y:ℂ)}.Infinite)(closed:IsClosed M)
    {l u:ℝ}(width:l<u)(r:ℕ→ℝ)(far:Tendsto r atTop atTop)(m:ℕ→E3)(mu:∀i,‖m i‖=1):
    liminf (fun i=>∫⁻c in Ioo l u,physicalLevelCrossingMass (fun p:E3=>inner ℝ p (m i)) (M∩projectedCylinderInHeightWindow (m i) (r i) l u) c) atTop=⊤:=by
  classical
  let μ:=volume.restrict (Ioo l u)
  let cost(i:ℕ):ℝ≥0∞:=∫⁻c,physicalLevelCrossingMass (fun p:E3=>inner ℝ p (m i)) (M∩projectedCylinderInHeightWindow (m i) (r i) l u) c ∂μ
  let V:=liminf cost atTop
  change V=⊤
  by_contra finite
  obtain ⟨a,exactCost,esc⟩:=exists_seq_tendsto_liminf (f:=atTop) (u:=cost)
  obtain ⟨d,hd,b,inc,con⟩:=(isCompact_sphere (0:E3) 1).isSeqCompact (fun i=>mem_sphere_zero_iff_norm.mpr (mu (a i)))
  let j:=a ∘ b
  have tends:Tendsto j atTop atTop:=esc.comp inc.tendsto_atTop
  have value:Tendsto (cost ∘ j) atTop (𝓝 V):=exactCost.comp inc.tendsto_atTop
  obtain ⟨A,ac,hits⟩:=B.outside_one_common_countable_height_set_nonfillable_sphere_multiplicity_diverges_for_every_cofinal_sequence_of_radii_selected_separately_at_each_height deep closed (m ∘ j) (fun i=>mu _) d (mem_sphere_zero_iff_norm.mp hd) con
  let K(i:ℕ):Set E3:=M∩projectedCylinderInHeightWindow (m (j i)) (r (j i)) l u
  have ck(i:ℕ):IsCompact (K i):=by rw [show K i=projectedCylinderInHeightWindow (m (j i)) (r (j i)) l u∩M by exact inter_comm _ _];exact (projectedCylinderInHeightWindow_isCompact _ (mu _) _ _ _).inter_right closed
  have reg:∀ᵐc∂μ,c∉A:=ac.ae_notMem _
  obtain ⟨n,hn⟩:=exists_nat_gt (V.toReal/(u-l))
  have events:∀ᵐc∂μ,∀ᶠ i in atTop,c∈physicalLevelsWithManyCrossings (fun p:E3=>inner ℝ p (m (j i))) (K i) n:=by
    have side:∀ᵐ c ∂μ,c∈Ioo l u:=ae_restrict_mem measurableSet_Ioo
    filter_upwards [reg,side] with c good cc
    let rad(i:ℕ):=Real.sqrt ((r (j i))^2+c^2)
    have edge:Tendsto rad atTop atTop:=by
      apply tendsto_atTop_mono (f:=r ∘ j) _ (far.comp tends)
      intro i
      have sqr:=Real.sq_sqrt (show 0≤(r (j i))^2+c^2 by positivity)
      have pos:=Real.sqrt_nonneg ((r (j i))^2+c^2)
      change r (j i)≤Real.sqrt ((r (j i))^2+c^2)
      nlinarith only [sqr,pos,sq_nonneg c]
    filter_upwards [hits c good rad edge n,(far.comp tends).eventually_gt_atTop 0] with i yes pos
    exact on_an_actual_fixed_height_plane_all_distinct_physical_sphere_crossings_at_its_pythagorean_radius_are_distinct_crossings_of_the_lateral_projected_cylinder (m (j i)) (mu _) pos.le (Ioo_subset_Icc_self cc) n yes
  have expense:=eventually_persistent_moving_plane_multiplicities_pay_their_true_lower_average_cost_on_any_sequence_of_compact_physical_observations (fun i (p:E3)=>inner ℝ p (m (j i))) (fun _=>continuous_id.inner continuous_const) K ck μ n events
  change (n:ℝ≥0∞)*μ univ ≤ liminf (cost ∘ j) atTop at expense
  rw [value.liminf_eq,show μ univ=ENNReal.ofReal (u-l) by simp [μ,Real.volume_Ioo]] at expense
  have bd:=ENNReal.toReal_mono finite expense
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (sub_nonneg.mpr width.le)] at bd
  exact ((div_lt_iff₀ (sub_pos.mpr width)).mp hn).not_ge bd
theorem a_finite_lower_mean_of_true_plane_crossings_on_sparse_lateral_projected_cylinders_in_any_one_height_window_and_any_radius_dependent_frame_forces_actual_conformal_filling
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    {l u:ℝ}(width:l<u)(r:ℕ→ℝ)(far:Tendsto r atTop atTop)(m:ℕ→E3)(mu:∀i,‖m i‖=1)
    (finite:liminf (fun i=>∫⁻c in Ioo l u,physicalLevelCrossingMass (fun p:E3=>inner ℝ p (m i)) (M∩projectedCylinderInHeightWindow (m i) (r i) l u) c) atTop<⊤):
    letI:=S
    ∃T:ChartedSpace ℂ (OnePoint M),letI:=T
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M):=by
  let _:=S
  by_contra no
  obtain ⟨B,deep⟩:=the_same_actual_nonfillable_height_collar_has_arbitrarily_large_common_exact_conjugates_on_every_affine_plane_outside_each_prescribed_physical_ball raw normal hS no
  have closed:IsClosed M:=by obtain ⟨s,hs⟩:=raw;exact hs ▸ (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isClosed_range
  exact finite.ne (on_every_nonfillable_collar_the_mean_count_on_actual_projected_cylinders_with_moving_directions_diverges_on_every_fixed_positive_width_window B deep closed width r far m mu)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_finite_lower_mean_of_true_plane_crossings_on_sparse_lateral_projected_cylinders_in_any_one_height_window_and_any_radius_dependent_frame_forces_actual_conformal_filling
