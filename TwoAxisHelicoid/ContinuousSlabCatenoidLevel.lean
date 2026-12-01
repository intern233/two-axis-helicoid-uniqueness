import TwoAxisHelicoid.CatenoidRadialBounds

namespace TwoAxisHelicoid
open Set Filter Topology
open scoped Topology

/-- A continuous extension of the useful part of the catenoid scale
through the small central region of a thin slab. -/
noncomputable def truncatedCatenoidLevel (r : ℝ) (P : Fin 3 → ℝ) : ℝ :=
  max r (catenoidLeafScale P)

/-- On a thin slab the truncated scalar is continuous everywhere,
including the axis where the foliation coordinates do not apply. -/
theorem continuous_truncated_catenoid_on_slab {M : Type*} [TopologicalSpace M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y) {r : ℝ} (positive : 0<r)
    (thin : ∀ q, |Y q 2|≤r/100) :
    Continuous (fun q => truncatedCatenoidLevel r (Y q)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases cone : Y p∈CatenoidThinCone
  · exact continuousAt_const.max
      ((catenoidLeafScale_analytic cone).continuousAt.comp continuousY.continuousAt)
  · have small : ‖coordinateToEuclidean (Y p)‖<r := by
      by_contra large
      exact cone (thin_slab_outside_ball_in_catenoid_cone positive (thin p) (le_of_not_gt large))
    have near : ∀ᶠ q in 𝓝 p, ‖coordinateToEuclidean (Y q)‖<r :=
      ((coordinateToEuclidean.continuous.comp continuousY).norm.continuousAt).eventually_lt
        continuousAt_const small
    have equal : (fun q => truncatedCatenoidLevel r (Y q)) =ᶠ[𝓝 p] fun _ => r := by
      filter_upwards [near] with q close
      exact max_eq_left ((catenoidLeafScale_le_physical_norm _).trans close.le)
    exact continuousAt_const.congr_of_eventuallyEq equal

theorem truncated_catenoid_sublevel {r B : ℝ} (gap : r<B) (P : Fin 3 → ℝ) :
    truncatedCatenoidLevel r P<B ↔ catenoidLeafScale P<B := by
  exact max_lt_iff.trans (and_iff_right gap)

theorem truncated_catenoid_level_germ {M : Type*} [TopologicalSpace M]
    {Y : M → Fin 3 → ℝ} {p : M} {r : ℝ}
    (continuousY : ContinuousAt Y p) (cone : Y p∈CatenoidThinCone)
    (above : r<catenoidLeafScale (Y p)) :
    (fun q => truncatedCatenoidLevel r (Y q)) =ᶠ[𝓝 p] fun q => catenoidLeafScale (Y q) := by
  have near := continuousAt_const.eventually_lt
    ((catenoidLeafScale_analytic cone).continuousAt.comp continuousY) above
  filter_upwards [near] with q greater
  exact max_eq_right greater.le

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.continuous_truncated_catenoid_on_slab
