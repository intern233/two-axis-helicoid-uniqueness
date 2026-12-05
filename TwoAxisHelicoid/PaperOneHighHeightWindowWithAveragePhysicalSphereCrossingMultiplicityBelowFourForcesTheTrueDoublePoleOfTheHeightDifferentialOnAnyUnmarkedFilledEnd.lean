import TwoAxisHelicoid.PaperASeparatedHighHorizontalSliceOnAnyUnmarkedOriginalSurfaceForcesFourDistinctActualCrossingsOfEverySufficientlyLargeSpatialSphere
import TwoAxisHelicoid.PaperPersistentMultiplicityAtAlmostEveryHeightGivesASharpLowerBoundOnTheAverageNumberOfGenuineCrossingsAlongEveryCofinalSequenceOfCompactPhysicalObservationSets
import TwoAxisHelicoid.PaperASingleConnectedGenericHighSectionOfTheActualRawSurfaceForcesTheHeightDoublePole
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex MeasureTheory
open scoped Topology ENNReal Manifold ContDiff
/-- Coarea-type detection of the actual height double pole. The hypothesis asks for an average on one high interval and an arbitrarily sparse sequence of genuine physical spheres. It does not require any one distinguished regular level, monotonicity of a spiral, or transversality of the sphere. -/
theorem a_single_high_height_window_with_average_actual_sphere_crossing_multiplicity_strictly_below_four_forces_the_real_original_height_differential_to_have_its_exact_double_pole
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S):
    letI:=S
    ∀E:PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    let Y:=(fun p:M=>WithLp.ofLp (p:E3))∘E.coord.symm
    ∃D:ℝ,∀l u:ℝ,D<l → l<u → ∀r:ℕ→ℝ,Tendsto r atTop atTop →
      liminf (fun i=>∫⁻ c in Ioo l u,physicalLevelCrossingMass (fun p:E3=>p 2) (M∩sphere 0 (r i)) c) atTop <
        4*ENNReal.ofReal (u-l) →
      MeromorphicAt (fun z=>immersionComplexCoefficient Y z 2) 0 ∧
        meromorphicOrderAt (fun z=>immersionComplexCoefficient Y z 2) 0=((-2:ℤ):WithTop ℤ):=by
  let _:=S
  intro E he Y
  obtain ⟨B,bc,O,lines⟩:=at_every_generic_high_height_of_an_unmarked_original_surface_disconnectedness_forces_four_distinct_actual_points_on_every_large_exact_spatial_sphere raw
  obtain ⟨A,ac,H,poles⟩:=one_connected_high_generic_plane_section_of_the_original_punctured_torus_forces_its_height_double_pole raw normal hS E he
  have cm:IsClosed M:=by obtain ⟨s,hs⟩:=raw;exact hs ▸ (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isClosed_range
  refine ⟨max O H,?_⟩
  intro l u dl _ r far cost
  let K(i:ℕ):Set E3:=M∩sphere 0 (r i)
  have ck(i:ℕ):IsCompact (K i):=by rw [show K i=sphere 0 (r i)∩M by exact inter_comm _ _];exact (isCompact_sphere _ _).inter_right cm
  let μ:=volume.restrict (Ioo l u)
  have side:∀ᵐ c ∂μ,c∈Ioo l u:=ae_restrict_mem measurableSet_Ioo
  have ex:∀ᵐ c ∂μ,c∉A∪B:=(ac.union bc).ae_notMem _
  by_contra bad
  have point:∀ᵐ c ∂μ,∀ᶠ i in atTop,c∈physicalLevelsWithManyCrossings (fun p:E3=>p 2) (K i) 4:=by
    filter_upwards [side,ex] with c inside clear
    have o:O < |c|:=lt_of_lt_of_le ((le_max_left O H).trans_lt (dl.trans inside.1)) (le_abs_self _)
    have a:H < |c|:=lt_of_lt_of_le ((le_max_right O H).trans_lt (dl.trans inside.1)) (le_abs_self _)
    have no:¬IsPreconnected {p:M|(p:E3) 2=c}:=fun connected=>bad (poles c a (fun inA=>clear (Or.inl inA)) connected)
    exact far.eventually (lines c o (fun inB=>clear (Or.inr inB)) no)
  have avg:=persistent_true_multiplicity_at_almost_every_height_forces_its_full_average_cost_on_any_sequence_of_compact_observation_sets (fun p:E3=>p 2) (_root_.PiLp.continuous_apply 2 _ 2) K ck μ 4 point
  have mass:μ univ=ENNReal.ofReal (u-l):=by simp [μ,Real.volume_Ioo]
  rw [mass] at avg
  exact cost.not_ge avg
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_single_high_height_window_with_average_actual_sphere_crossing_multiplicity_strictly_below_four_forces_the_real_original_height_differential_to_have_its_exact_double_pole
