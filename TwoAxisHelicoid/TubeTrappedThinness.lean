import TwoAxisHelicoid.CatenoidSublevelSpatialBound
import TwoAxisHelicoid.ContinuousSlabCatenoidLevel

/-!
# Trapped regions between two walls

`trappedRegion U u₁ u₃` is the open region strictly between the graphs of two
functions over a planar domain `U`; `wallMidpoint u₁ u₃ x` is the point over
`x` at mid-height between them. Near an interior midpoint, Lipschitz walls with
a small gap confine the region to a thin slab (`trapped_region_local_thin`),
which is the hypothesis of the catenoid comparison (CM I, Corollary A.9). The
truncated catenoid level is continuous at every thin point
(`truncated_level_continuousAt_of_thin`), so the comparison can be localized.

Used by the pinch-and-sweep argument R1 (audit study, §4.11(D)).
Reuses `physical_norm_catenoid_radius`, `thin_slab_outside_ball_in_catenoid_cone`,
`catenoidLeafScale_le_physical_norm`, `catenoidLeafScale_analytic` and
`truncatedCatenoidLevel`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Metric
open scoped Topology

/-- The open region strictly between the graphs of `u₁` and `u₃` over `U`. -/
def trappedRegion (U : Set ℂ) (u₁ u₃ : ℂ → ℝ) : Set (Fin 3 → ℝ) :=
  {P | spatialGraphProjection 0 1 P ∈ U ∧ u₁ (spatialGraphProjection 0 1 P) < P 2 ∧
    P 2 < u₃ (spatialGraphProjection 0 1 P)}

/-- The point over `x` at mid-height between the two walls. -/
def wallMidpoint (u₁ u₃ : ℂ → ℝ) (x : ℂ) : Fin 3 → ℝ :=
  ![x.re, x.im, (u₁ x + u₃ x) / 2]

theorem spatialGraphProjection_wallMidpoint (u₁ u₃ : ℂ → ℝ) (x : ℂ) :
    spatialGraphProjection 0 1 (wallMidpoint u₁ u₃ x) = x := by
  change Complex.mk x.re x.im = x
  exact Complex.eta x

theorem wallMidpoint_height (u₁ u₃ : ℂ → ℝ) (x : ℂ) :
    wallMidpoint u₁ u₃ x 2 = (u₁ x + u₃ x) / 2 := rfl

theorem spatialGraphProjection_sub_wallMidpoint (u₁ u₃ : ℂ → ℝ) (x : ℂ) (P : Fin 3 → ℝ) :
    spatialGraphProjection 0 1 (P - wallMidpoint u₁ u₃ x) = spatialGraphProjection 0 1 P - x := by
  rw [map_sub, spatialGraphProjection_wallMidpoint]

/-- The horizontal radius is at most the Euclidean norm. -/
theorem catenoidSpatialRadius_le_physical_norm (P : Fin 3 → ℝ) :
    catenoidSpatialRadius P ≤ ‖coordinateToEuclidean P‖ := by
  by_contra larger
  push Not at larger
  nlinarith [physical_norm_catenoid_radius P, sq_nonneg (P 2),
    mul_self_lt_mul_self (norm_nonneg (coordinateToEuclidean P)) larger]

/-- The height is at most the Euclidean norm. -/
theorem abs_height_le_physical_norm (P : Fin 3 → ℝ) :
    |P 2| ≤ ‖coordinateToEuclidean P‖ := by
  by_contra larger
  push Not at larger
  nlinarith [physical_norm_catenoid_radius P, sq_abs (P 2), sq_nonneg (catenoidSpatialRadius P),
    mul_self_lt_mul_self (norm_nonneg (coordinateToEuclidean P)) larger]

/-- The Euclidean norm is at most the horizontal radius plus the height. -/
theorem physical_norm_le_radius_add_height (P : Fin 3 → ℝ) :
    ‖coordinateToEuclidean P‖ ≤ catenoidSpatialRadius P + |P 2| := by
  have radius : 0 ≤ catenoidSpatialRadius P := norm_nonneg _
  by_contra larger
  push Not at larger
  nlinarith [physical_norm_catenoid_radius P, sq_abs (P 2),
    mul_nonneg radius (abs_nonneg (P 2)),
    mul_self_lt_mul_self (add_nonneg radius (abs_nonneg (P 2))) larger]

/-- The trapped region is open when the walls are continuous on the open domain. -/
theorem trappedRegion_isOpen {U : Set ℂ} (openU : IsOpen U) {u₁ u₃ : ℂ → ℝ}
    (continuous₁ : ContinuousOn u₁ U) (continuous₃ : ContinuousOn u₃ U) :
    IsOpen (trappedRegion U u₁ u₃) := by
  rw [isOpen_iff_mem_nhds]
  rintro P ⟨member, lower, upper⟩
  have projection : ContinuousAt (spatialGraphProjection 0 1) P :=
    (spatialGraphProjection 0 1).continuous.continuousAt
  have wall₁ : ContinuousAt (fun Q => u₁ (spatialGraphProjection 0 1 Q)) P :=
    ContinuousAt.comp (f := spatialGraphProjection 0 1) (x := P)
      (continuous₁.continuousAt (openU.mem_nhds member)) projection
  have wall₃ : ContinuousAt (fun Q => u₃ (spatialGraphProjection 0 1 Q)) P :=
    ContinuousAt.comp (f := spatialGraphProjection 0 1) (x := P)
      (continuous₃.continuousAt (openU.mem_nhds member)) projection
  have height : ContinuousAt (fun Q : Fin 3 → ℝ => Q 2) P := (continuous_apply 2).continuousAt
  filter_upwards [projection.preimage_mem_nhds (openU.mem_nhds member),
    wall₁.eventually_lt height lower, height.eventually_lt wall₃ upper] with Q inside low high
  exact ⟨inside, low, high⟩

/-- **Local thinness.** Over the disk of radius `8r` about `x`, walls deviating by
at most `r/200` from their values at `x`, with gap at most `r/100` there, confine the
trapped region to the slab of half-width `r/100` about the midpoint over `x`. -/
theorem trapped_region_local_thin {U : Set ℂ} {u₁ u₃ : ℂ → ℝ} {x : ℂ} {r : ℝ}
    (deviation : ∀ z ∈ closedBall x (8 * r), |u₁ z - u₁ x| ≤ r / 200 ∧ |u₃ z - u₃ x| ≤ r / 200)
    (gap : |u₃ x - u₁ x| ≤ r / 100) {P : Fin 3 → ℝ} (inside : P ∈ trappedRegion U u₁ u₃)
    (near : ‖spatialGraphProjection 0 1 P - x‖ ≤ 8 * r) :
    |(P - wallMidpoint u₁ u₃ x) 2| ≤ r / 100 := by
  obtain ⟨-, lower, upper⟩ := inside
  have member : spatialGraphProjection 0 1 P ∈ closedBall x (8 * r) := by
    rw [mem_closedBall, dist_eq_norm]
    exact near
  obtain ⟨d₁, d₃⟩ := deviation _ member
  rw [Pi.sub_apply, wallMidpoint_height]
  rw [abs_le] at d₁ d₃ gap ⊢
  constructor <;> linarith [d₁.1, d₁.2, d₃.1, d₃.2, gap.1, gap.2]

/-- The truncated catenoid level about `c` is continuous at every point whose height
relative to `c` is at most `r/100`; no global slab is needed. -/
theorem truncated_level_continuousAt_of_thin {M : Type*} [TopologicalSpace M]
    {Y : M → Fin 3 → ℝ} {q : M} (continuousY : ContinuousAt Y q) {c : Fin 3 → ℝ} {r : ℝ}
    (positive : 0 < r) (thin : |(Y q - c) 2| ≤ r / 100) :
    ContinuousAt (fun q' => truncatedCatenoidLevel r (Y q' - c)) q := by
  have shifted : ContinuousAt (fun q' => Y q' - c) q := continuousY.sub continuousAt_const
  by_cases cone : Y q - c ∈ CatenoidThinCone
  · exact continuousAt_const.max (ContinuousAt.comp (f := fun q' => Y q' - c) (x := q)
      (catenoidLeafScale_analytic cone).continuousAt shifted)
  · have small : ‖coordinateToEuclidean (Y q - c)‖ < r := by
      by_contra large
      exact cone (thin_slab_outside_ball_in_catenoid_cone positive thin (le_of_not_gt large))
    have near : ∀ᶠ q' in 𝓝 q, ‖coordinateToEuclidean (Y q' - c)‖ < r :=
      (coordinateToEuclidean.continuous.continuousAt.comp shifted).norm.eventually_lt
        continuousAt_const small
    have equal : (fun q' => truncatedCatenoidLevel r (Y q' - c)) =ᶠ[𝓝 q] fun _ => r := by
      filter_upwards [near] with q' close
      exact max_eq_left ((catenoidLeafScale_le_physical_norm _).trans close.le)
    exact continuousAt_const.congr_of_eventuallyEq equal

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.trapped_region_local_thin
#print axioms TwoAxisHelicoid.truncated_level_continuousAt_of_thin
#print axioms TwoAxisHelicoid.trappedRegion_isOpen
#print axioms TwoAxisHelicoid.physical_norm_le_radius_add_height
