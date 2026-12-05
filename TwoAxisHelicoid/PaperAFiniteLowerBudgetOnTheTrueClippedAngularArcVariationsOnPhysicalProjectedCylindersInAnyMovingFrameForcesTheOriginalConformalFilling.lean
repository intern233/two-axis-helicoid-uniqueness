import TwoAxisHelicoid.PaperOneFiniteMeanCrossingWindowOnAnyCofinalSequenceOfActualProjectedCylindersInCompletelyArbitraryMovingFramesAlreadyForcesTheOrdinaryConformalFilling
import TwoAxisHelicoid.PaperTheAverageNumberOfActualPointsOnACompactSpatialObservationSetIsBoundedByTheSumOfTheTrueClippedHeightVariationsOfAnyFiniteFamilyOfContinuousArcsCoveringItsWindow
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric MeasureTheory Complex
open scoped Topology ENNReal Manifold ContDiff RealInnerProductSpace BigOperators
theorem a_finite_lower_limit_of_clipped_physical_height_variations_on_lateral_cylinder_arc_covers_in_arbitrary_moving_frames_forces_the_original_conformal_one_point_filling
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    {l u:ℝ}(width:l<u)(r:ℕ→ℝ)(far:Tendsto r atTop atTop)(m:ℕ→E3)(mu:∀i,‖m i‖=1)
    (b:ℕ→ℕ)(γ:(i:ℕ)→Fin (b i)→C(ℝ,E3))
    (cover:∀i,∀p∈M,‖p-inner ℝ p (m i) • m i‖=r i → inner ℝ p (m i)∈Ioo l u → ∃j:Fin (b i),∃t∈Icc (0:ℝ) 1,γ i j t=p)
    (budget:liminf (fun i=>∑j:Fin (b i),eVariationOn (fun t:ℝ=>physicalHeightClippedToWindow l u (inner ℝ (γ i j t) (m i))) (Icc (0:ℝ) 1)) atTop < ⊤):
    letI:=S
    ∃T:ChartedSpace ℂ (OnePoint M),letI:=T
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M):=by
  apply a_finite_lower_mean_of_true_plane_crossings_on_sparse_lateral_projected_cylinders_in_any_one_height_window_and_any_radius_dependent_frame_forces_actual_conformal_filling raw normal hS width r far m mu
  apply lt_of_le_of_lt _ budget
  apply liminf_le_liminf (Eventually.of_forall ?_)
  intro i
  exact genuine_physical_crossing_mass_integrated_in_one_window_is_paid_by_the_total_clipped_height_variation_of_any_finite_cover_by_actual_arcs (fun p:E3=>inner ℝ p (m i)) (continuous_id.inner continuous_const) (M∩projectedCylinderInHeightWindow (m i) (r i) l u) l u (γ i) (fun p hp hc=>cover i p hp.1 hp.2.1 hc)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_finite_lower_limit_of_clipped_physical_height_variations_on_lateral_cylinder_arc_covers_in_arbitrary_moving_frames_forces_the_original_conformal_one_point_filling
