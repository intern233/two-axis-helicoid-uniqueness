import TwoAxisHelicoid.PaperTheAverageNumberOfActualPointsOnACompactSpatialObservationSetIsBoundedByTheSumOfTheTrueClippedHeightVariationsOfAnyFiniteFamilyOfContinuousArcsCoveringItsWindow
import TwoAxisHelicoid.PaperOneHighHeightWindowWithAveragePhysicalSphereCrossingMultiplicityBelowFourForcesTheTrueDoublePoleOfTheHeightDifferentialOnAnyUnmarkedFilledEnd
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex MeasureTheory
open scoped Topology ENNReal Manifold ContDiff BigOperators
/-- A direct physical end test. The number and shape of the arcs may change with each observed sphere, and only their total clipped vertical backtracking is charged. -/
theorem a_subfour_budget_on_actual_clipped_vertical_variations_of_physical_sphere_arcs_in_one_high_window_forces_the_original_height_double_pole_without_any_pointwise_monotonicity
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S):
    letI:=S
    ∀E:PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    let Y:=(fun p:M=>WithLp.ofLp (p:E3))∘E.coord.symm
    ∃D:ℝ,∀l u:ℝ,D<l → l<u → ∀r:ℕ→ℝ,Tendsto r atTop atTop →
      ∀(m:ℕ→ℕ)(γ:(i:ℕ)→Fin (m i)→C(ℝ,E3)),
      (∀i,∀p∈M,‖p‖=r i → p 2∈Ioo l u → ∃j:Fin (m i),∃t∈Icc (0:ℝ) 1,γ i j t=p) →
      liminf (fun i=>∑j:Fin (m i),eVariationOn (fun t:ℝ=>physicalHeightClippedToWindow l u (γ i j t 2)) (Icc (0:ℝ) 1)) atTop <4*ENNReal.ofReal (u-l) →
      MeromorphicAt (fun z=>immersionComplexCoefficient Y z 2) 0 ∧
        meromorphicOrderAt (fun z=>immersionComplexCoefficient Y z 2) 0=((-2:ℤ):WithTop ℤ):=by
  let _:=S
  intro E he
  obtain ⟨D,tr⟩:=a_single_high_height_window_with_average_actual_sphere_crossing_multiplicity_strictly_below_four_forces_the_real_original_height_differential_to_have_its_exact_double_pole raw normal hS E he
  refine ⟨D,?_⟩
  intro l u high window r escape m γ cover budget
  apply tr l u high window r escape
  apply lt_of_le_of_lt _ budget
  apply liminf_le_liminf (Eventually.of_forall ?_)
  intro i
  exact genuine_physical_crossing_mass_integrated_in_one_window_is_paid_by_the_total_clipped_height_variation_of_any_finite_cover_by_actual_arcs (fun p:E3=>p 2) (_root_.PiLp.continuous_apply 2 _ 2) (M∩sphere 0 (r i)) l u (γ i) (fun p hp hc=>cover i p hp.1 (mem_sphere_zero_iff_norm.mp hp.2) hc)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_subfour_budget_on_actual_clipped_vertical_variations_of_physical_sphere_arcs_in_one_high_window_forces_the_original_height_double_pole_without_any_pointwise_monotonicity
