import TwoAxisHelicoid.TubeTrappedPinch

/-!
# The sweep: presence of a trapped surface spreads over a connected domain

R1b of the audit study (§4.11(D)). `TrappedWalls` bundles the standing
hypotheses: a regular minimal surface `Y`, two walls over an open domain `U`,
δ-Lipschitz from the centre of every closed disk in `U` with `δ ≤ 1/1600`, and the
trap condition (the closure of the trapped part never meets the walls over `U`).
`TrappedScale` is a continuous scale `r` on a set `V` with an `8r`-margin inside
`U`, local thinness `|u₃ - u₁| ≤ r/100`, and compact inverse images of the
`8r`-balls about the wall midpoints.

`TrappedPresence Y U u₁ u₃ x r` says that some point of the trapped part lies
within `r` of the midpoint over `x`. By the localized catenoid step it is
locally constant on `V` (`trapped_presence_spreads`, `trapped_absence_spreads`),
hence constant on every preconnected `V` (`trapped_presence_connected`). No
chains of balls or connecting curves are needed.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Metric
open scoped Topology

/-- Standing hypotheses of the pinch-and-sweep argument R1. -/
structure TrappedWalls {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (Y : M → Fin 3 → ℝ) (U : Set ℂ) (u₁ u₃ : ℂ → ℝ) (δ : ℝ) : Prop where
  continuousY : Continuous Y
  regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q)
  minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0
  openU : IsOpen U
  continuous₁ : ContinuousOn u₁ U
  continuous₃ : ContinuousOn u₃ U
  trap : closure (Y ⁻¹' trappedRegion U u₁ u₃) ∩ Y ⁻¹' (spatialGraphProjection 0 1 ⁻¹' U) ⊆
    Y ⁻¹' trappedRegion U u₁ u₃
  small : δ ≤ 1 / 1600
  lipschitz : ∀ x ρ, closedBall x ρ ⊆ U → ∀ z ∈ closedBall x ρ,
    |u₁ z - u₁ x| ≤ δ * ‖z - x‖ ∧ |u₃ z - u₃ x| ≤ δ * ‖z - x‖

/-- An admissible scale for R1 on the set `V`. -/
structure TrappedScale {M : Type*} [TopologicalSpace M] (Y : M → Fin 3 → ℝ) (U : Set ℂ)
    (u₁ u₃ : ℂ → ℝ) (V : Set ℂ) (r : ℂ → ℝ) : Prop where
  continuousR : ContinuousOn r V
  positive : ∀ x ∈ V, 0 < r x
  margin : ∀ x ∈ V, closedBall x (8 * r x) ⊆ U
  thin : ∀ x ∈ V, |u₃ x - u₁ x| ≤ r x / 100
  proper : ∀ x ∈ V,
    IsCompact (Y ⁻¹' {P | ‖coordinateToEuclidean (P - wallMidpoint u₁ u₃ x)‖ ≤ 8 * r x})

/-- Some point of the trapped part lies within `r` of the midpoint over `x`. -/
def TrappedPresence {M : Type*} (Y : M → Fin 3 → ℝ) (U : Set ℂ) (u₁ u₃ : ℂ → ℝ) (x : ℂ)
    (r : ℝ) : Prop :=
  ∃ q, Y q ∈ trappedRegion U u₁ u₃ ∧ ‖coordinateToEuclidean (Y q - wallMidpoint u₁ u₃ x)‖ < r

/-- Lipschitz walls deviate by at most `r/200` over the disk of radius `8r`. -/
theorem trapped_wall_deviation {u₁ u₃ : ℂ → ℝ} {δ : ℝ} (small : δ ≤ 1 / 1600) {x : ℂ} {r : ℝ}
    (lipschitz : ∀ z ∈ closedBall x (8 * r),
      |u₁ z - u₁ x| ≤ δ * ‖z - x‖ ∧ |u₃ z - u₃ x| ≤ δ * ‖z - x‖) :
    ∀ z ∈ closedBall x (8 * r), |u₁ z - u₁ x| ≤ r / 200 ∧ |u₃ z - u₃ x| ≤ r / 200 := by
  intro z hz
  have near : ‖z - x‖ ≤ 8 * r := by
    rw [← dist_eq_norm]
    exact hz
  have scaled : δ * ‖z - x‖ ≤ 1 / 1600 * ‖z - x‖ :=
    mul_le_mul_of_nonneg_right small (norm_nonneg _)
  obtain ⟨l₁, l₃⟩ := lipschitz z hz
  constructor <;> linarith

/-- Wall midpoints over nearby points are close. -/
theorem wallMidpoint_dist_le {u₁ u₃ : ℂ → ℝ} {δ : ℝ} (small : δ ≤ 1) {x z : ℂ}
    (l₁ : |u₁ z - u₁ x| ≤ δ * ‖z - x‖) (l₃ : |u₃ z - u₃ x| ≤ δ * ‖z - x‖) :
    ‖coordinateToEuclidean (wallMidpoint u₁ u₃ z - wallMidpoint u₁ u₃ x)‖ ≤ 2 * ‖z - x‖ := by
  have bound := physical_norm_le_radius_add_height (wallMidpoint u₁ u₃ z - wallMidpoint u₁ u₃ x)
  have radius : catenoidSpatialRadius (wallMidpoint u₁ u₃ z - wallMidpoint u₁ u₃ x) = ‖z - x‖ := by
    change ‖spatialGraphProjection 0 1 (wallMidpoint u₁ u₃ z - wallMidpoint u₁ u₃ x)‖ = ‖z - x‖
    rw [map_sub, spatialGraphProjection_wallMidpoint, spatialGraphProjection_wallMidpoint]
  have height : (wallMidpoint u₁ u₃ z - wallMidpoint u₁ u₃ x) 2 =
      ((u₁ z - u₁ x) + (u₃ z - u₃ x)) / 2 := by
    rw [Pi.sub_apply, wallMidpoint_height, wallMidpoint_height]
    ring
  have scaled : δ * ‖z - x‖ ≤ ‖z - x‖ := mul_le_of_le_one_left (norm_nonneg _) small
  have vertical : |((u₁ z - u₁ x) + (u₃ z - u₃ x)) / 2| ≤ ‖z - x‖ := by
    rw [abs_le] at l₁ l₃ ⊢
    constructor <;> linarith [l₁.1, l₁.2, l₃.1, l₃.2]
  rw [radius, height] at bound
  linarith

/-- The localized catenoid step in the bundled form: a point of the trapped part within
`2 r x` of the midpoint over `x` gives presence at `x`. -/
theorem TrappedWalls.presence_of_near {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} {U : Set ℂ} {u₁ u₃ : ℂ → ℝ} {δ : ℝ}
    (walls : TrappedWalls Y U u₁ u₃ δ) {V : Set ℂ} {r : ℂ → ℝ}
    (scale : TrappedScale Y U u₁ u₃ V r) {x : ℂ} (hx : x ∈ V) {q : M}
    (inside : Y q ∈ trappedRegion U u₁ u₃)
    (near : ‖coordinateToEuclidean (Y q - wallMidpoint u₁ u₃ x)‖ < 2 * r x) :
    TrappedPresence Y U u₁ u₃ x (r x) :=
  trapped_catenoid_step walls.continuousY walls.regular walls.minimal walls.openU
    walls.continuous₁ walls.continuous₃ walls.trap (scale.positive x hx) (scale.margin x hx)
    (trapped_wall_deviation walls.small (walls.lipschitz x (8 * r x) (scale.margin x hx)))
    (scale.thin x hx) (scale.proper x hx) inside near

theorem tendsto_norm_sub_nhdsWithin (V : Set ℂ) (x : ℂ) :
    Tendsto (fun y : ℂ => ‖y - x‖) (𝓝[V] x) (𝓝 0) := by
  have whole : Tendsto (fun y : ℂ => ‖y - x‖) (𝓝 x) (𝓝 ‖x - x‖) :=
    ((continuous_id.sub continuous_const).norm).tendsto x
  rw [sub_self, norm_zero] at whole
  exact whole.mono_left nhdsWithin_le_nhds

/-- **Presence spreads.** -/
theorem trapped_presence_spreads {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {U : Set ℂ} {u₁ u₃ : ℂ → ℝ} {δ : ℝ} (walls : TrappedWalls Y U u₁ u₃ δ)
    {V : Set ℂ} {r : ℂ → ℝ} (scale : TrappedScale Y U u₁ u₃ V r) {x : ℂ} (hx : x ∈ V)
    (present : TrappedPresence Y U u₁ u₃ x (r x)) :
    ∀ᶠ y in 𝓝[V] x, TrappedPresence Y U u₁ u₃ y (r y) := by
  obtain ⟨q, inside, close⟩ := present
  have positive := scale.positive x hx
  have ball : closedBall x (8 * r x) ∈ 𝓝[V] x :=
    mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x (by linarith))
  have left : Tendsto
      (fun y : ℂ => ‖coordinateToEuclidean (Y q - wallMidpoint u₁ u₃ x)‖ + 2 * ‖y - x‖)
      (𝓝[V] x) (𝓝 (‖coordinateToEuclidean (Y q - wallMidpoint u₁ u₃ x)‖ + 2 * 0)) :=
    ((tendsto_norm_sub_nhdsWithin V x).const_mul 2).const_add _
  have right : Tendsto (fun y => 2 * r y) (𝓝[V] x) (𝓝 (2 * r x)) :=
    Filter.Tendsto.const_mul 2 (scale.continuousR x hx)
  have below : ‖coordinateToEuclidean (Y q - wallMidpoint u₁ u₃ x)‖ + 2 * 0 < 2 * r x := by
    linarith
  filter_upwards [self_mem_nhdsWithin, ball, left.eventually_lt right below]
    with y hy inBall closeY
  have bounds := walls.lipschitz x (8 * r x) (scale.margin x hx) y inBall
  have midpoints := wallMidpoint_dist_le (by linarith [walls.small] : δ ≤ 1) bounds.1 bounds.2
  have split : Y q - wallMidpoint u₁ u₃ y =
      (Y q - wallMidpoint u₁ u₃ x) - (wallMidpoint u₁ u₃ y - wallMidpoint u₁ u₃ x) := by abel
  have triangle : ‖coordinateToEuclidean (Y q - wallMidpoint u₁ u₃ y)‖ ≤
      ‖coordinateToEuclidean (Y q - wallMidpoint u₁ u₃ x)‖ +
        ‖coordinateToEuclidean (wallMidpoint u₁ u₃ y - wallMidpoint u₁ u₃ x)‖ := by
    rw [split, map_sub]
    exact norm_sub_le _ _
  exact walls.presence_of_near scale hy inside (by linarith)

/-- **Absence spreads.** -/
theorem trapped_absence_spreads {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {U : Set ℂ} {u₁ u₃ : ℂ → ℝ} {δ : ℝ} (walls : TrappedWalls Y U u₁ u₃ δ)
    {V : Set ℂ} {r : ℂ → ℝ} (scale : TrappedScale Y U u₁ u₃ V r) {x : ℂ} (hx : x ∈ V)
    (absent : ¬ TrappedPresence Y U u₁ u₃ x (r x)) :
    ∀ᶠ y in 𝓝[V] x, ¬ TrappedPresence Y U u₁ u₃ y (r y) := by
  have positive := scale.positive x hx
  have ball : closedBall x (8 * r x) ∈ 𝓝[V] x :=
    mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x (by linarith))
  have left : Tendsto (fun y => r y + 2 * ‖y - x‖) (𝓝[V] x) (𝓝 (r x + 2 * 0)) :=
    Filter.Tendsto.add (scale.continuousR x hx) ((tendsto_norm_sub_nhdsWithin V x).const_mul 2)
  have right : Tendsto (fun _ : ℂ => 2 * r x) (𝓝[V] x) (𝓝 (2 * r x)) := tendsto_const_nhds
  have below : r x + 2 * 0 < 2 * r x := by linarith
  filter_upwards [ball, left.eventually_lt right below] with y inBall closeY
  rintro ⟨q, inside, close⟩
  apply absent
  have bounds := walls.lipschitz x (8 * r x) (scale.margin x hx) y inBall
  have midpoints := wallMidpoint_dist_le (by linarith [walls.small] : δ ≤ 1) bounds.1 bounds.2
  have split : Y q - wallMidpoint u₁ u₃ x =
      (Y q - wallMidpoint u₁ u₃ y) + (wallMidpoint u₁ u₃ y - wallMidpoint u₁ u₃ x) := by abel
  have triangle : ‖coordinateToEuclidean (Y q - wallMidpoint u₁ u₃ x)‖ ≤
      ‖coordinateToEuclidean (Y q - wallMidpoint u₁ u₃ y)‖ +
        ‖coordinateToEuclidean (wallMidpoint u₁ u₃ y - wallMidpoint u₁ u₃ x)‖ := by
    rw [split, map_add]
    exact norm_add_le _ _
  exact walls.presence_of_near scale hx inside (by linarith)

/-- **Sweep** (R1b). Presence of the trapped surface at one point of a preconnected set
gives presence at every point of it. -/
theorem trapped_presence_connected {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} {U : Set ℂ} {u₁ u₃ : ℂ → ℝ} {δ : ℝ}
    (walls : TrappedWalls Y U u₁ u₃ δ) {V : Set ℂ} {r : ℂ → ℝ}
    (scale : TrappedScale Y U u₁ u₃ V r) (connected : IsPreconnected V) {p₀ : ℂ} (hp₀ : p₀ ∈ V)
    (present : TrappedPresence Y U u₁ u₃ p₀ (r p₀)) :
    ∀ x ∈ V, TrappedPresence Y U u₁ u₃ x (r x) := by
  have locally : ∀ a ∈ V, ∀ᶠ b in 𝓝[V] a,
      (TrappedPresence Y U u₁ u₃ a (r a) ↔ TrappedPresence Y U u₁ u₃ b (r b)) := by
    intro a ha
    by_cases pa : TrappedPresence Y U u₁ u₃ a (r a)
    · filter_upwards [trapped_presence_spreads walls scale ha pa] with b pb
      exact iff_of_true pa pb
    · filter_upwards [trapped_absence_spreads walls scale ha pa] with b pb
      exact iff_of_false pa pb
  intro x hx
  exact (connected.induction₂
    (fun a b => TrappedPresence Y U u₁ u₃ a (r a) ↔ TrappedPresence Y U u₁ u₃ b (r b))
    locally (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm) hp₀ hx).mp present

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.trapped_presence_spreads
#print axioms TwoAxisHelicoid.trapped_absence_spreads
#print axioms TwoAxisHelicoid.trapped_presence_connected
