import TwoAxisHelicoid.TubeWallsPinchFree

/-!
# Sector hand-off for multivalued walls

Multivalued walls (sheets of a multi-valued graph over an annulus) are handled
on overlapping simply connected sectors, on each of which both walls are
single-valued graphs; R1 (`f6_walls_pinch_free`) is applied sector by sector.
This file passes the conclusion from one wall configuration to the next across
an overlap where the two configurations agree.

* `trapped_presence_handoff`: presence near the midpoint over `x` transfers to a
  second configuration whose walls agree with the first on a disk about `x`.
* `f6_walls_pinch_free_handoff`: R1 on one sector, plus agreement on a disk about
  a point of the overlap, gives R1 on the next sector.
* `f6_walls_pinch_free_chain`: the same along a finite chain of sectors.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Metric
open scoped Topology

/-- **Presence hand-off.** -/
theorem trapped_presence_handoff {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {U U' : Set ℂ} {u₁ u₃ v₁ v₃ : ℂ → ℝ} {δ' : ℝ}
    (walls' : TrappedWalls Y U' v₁ v₃ δ') {V' : Set ℂ} {r' : ℂ → ℝ}
    (scale' : TrappedScale Y U' v₁ v₃ V' r') {x : ℂ} (hx : x ∈ V') {s ρ : ℝ}
    (agree : ∀ z ∈ ball x ρ, z ∈ U' ∧ u₁ z = v₁ z ∧ u₃ z = v₃ z)
    (within : s ≤ ρ) (comparable : s ≤ 2 * r' x)
    (present : TrappedPresence Y U u₁ u₃ x s) :
    TrappedPresence Y U' v₁ v₃ x (r' x) := by
  obtain ⟨q, inside, close⟩ := present
  have horizontal : ‖spatialGraphProjection 0 1 (Y q) - x‖ < ρ := by
    have bound := catenoidSpatialRadius_le_physical_norm (Y q - wallMidpoint u₁ u₃ x)
    have equal : catenoidSpatialRadius (Y q - wallMidpoint u₁ u₃ x) =
        ‖spatialGraphProjection 0 1 (Y q) - x‖ := by
      change ‖spatialGraphProjection 0 1 (Y q - wallMidpoint u₁ u₃ x)‖ = _
      rw [spatialGraphProjection_sub_wallMidpoint]
    linarith
  have positive : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) horizontal
  obtain ⟨-, same₁, same₃⟩ := agree x (mem_ball_self positive)
  obtain ⟨inU', agree₁, agree₃⟩ := agree (spatialGraphProjection 0 1 (Y q))
    (by rw [mem_ball, dist_eq_norm]; exact horizontal)
  obtain ⟨-, lower, upper⟩ := inside
  have inside' : Y q ∈ trappedRegion U' v₁ v₃ := ⟨inU', agree₁ ▸ lower, agree₃ ▸ upper⟩
  have midpoint : wallMidpoint u₁ u₃ x = wallMidpoint v₁ v₃ x := by
    unfold wallMidpoint
    rw [same₁, same₃]
  rw [midpoint] at close
  exact walls'.presence_of_near scale' hx inside' (by linarith)

/-- **R1 across one sector boundary.** -/
theorem f6_walls_pinch_free_handoff {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} {U U' : Set ℂ} {u₁ u₃ v₁ v₃ : ℂ → ℝ} {δ δ' : ℝ}
    (walls : TrappedWalls Y U u₁ u₃ δ) {V : Set ℂ} {r : ℂ → ℝ}
    (scale : TrappedScale Y U u₁ u₃ V r) (connected : IsPreconnected V) {p₀ : ℂ}
    (hp₀ : p₀ ∈ V) (ordered : u₁ p₀ < u₃ p₀) (present : TrappedPresence Y U u₁ u₃ p₀ (r p₀))
    (walls' : TrappedWalls Y U' v₁ v₃ δ') {V' : Set ℂ} {r' : ℂ → ℝ}
    (scale' : TrappedScale Y U' v₁ v₃ V' r') (connected' : IsPreconnected V') {x : ℂ}
    (hx : x ∈ V) (hx' : x ∈ V') {ρ : ℝ}
    (agree : ∀ z ∈ ball x ρ, z ∈ U' ∧ u₁ z = v₁ z ∧ u₃ z = v₃ z)
    (within : r x ≤ ρ) (comparable : r x ≤ 2 * r' x) :
    ∀ y ∈ V', v₁ y < v₃ y ∧ TrappedPresence Y U' v₁ v₃ y (r' y) := by
  obtain ⟨orderedX, presentX⟩ := f6_walls_pinch_free walls scale connected hp₀ ordered present x hx
  have positive : 0 < ρ := lt_of_lt_of_le (scale.positive x hx) within
  obtain ⟨-, same₁, same₃⟩ := agree x (mem_ball_self positive)
  have presentX' := trapped_presence_handoff walls' scale' hx' agree within comparable presentX
  have orderedX' : v₁ x < v₃ x := by
    rw [← same₁, ← same₃]
    exact orderedX
  exact f6_walls_pinch_free walls' scale' connected' hx' orderedX' presentX'

/-- **R1 along a finite chain of sectors.** Configuration `i + 1` agrees with
configuration `i` on a disk about the hand-off point `x i`. -/
theorem f6_walls_pinch_free_chain {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} {U : ℕ → Set ℂ} {u₁ u₃ : ℕ → ℂ → ℝ} {δ : ℕ → ℝ}
    {V : ℕ → Set ℂ} {r : ℕ → ℂ → ℝ} {n : ℕ}
    (walls : ∀ i ≤ n, TrappedWalls Y (U i) (u₁ i) (u₃ i) (δ i))
    (scale : ∀ i ≤ n, TrappedScale Y (U i) (u₁ i) (u₃ i) (V i) (r i))
    (connected : ∀ i ≤ n, IsPreconnected (V i)) {p₀ : ℂ} (hp₀ : p₀ ∈ V 0)
    (ordered : u₁ 0 p₀ < u₃ 0 p₀)
    (present : TrappedPresence Y (U 0) (u₁ 0) (u₃ 0) p₀ (r 0 p₀)) (x : ℕ → ℂ) (ρ : ℕ → ℝ)
    (handoff : ∀ i < n, x i ∈ V i ∧ x i ∈ V (i + 1) ∧ r i (x i) ≤ ρ i ∧
      r i (x i) ≤ 2 * r (i + 1) (x i) ∧
      ∀ z ∈ ball (x i) (ρ i), z ∈ U (i + 1) ∧ u₁ i z = u₁ (i + 1) z ∧ u₃ i z = u₃ (i + 1) z) :
    ∀ i ≤ n, ∀ y ∈ V i, u₁ i y < u₃ i y ∧ TrappedPresence Y (U i) (u₁ i) (u₃ i) y (r i y) := by
  intro i
  induction i with
  | zero =>
    intro start y hy
    exact f6_walls_pinch_free (walls 0 start) (scale 0 start) (connected 0 start) hp₀ ordered
      present y hy
  | succ i previous =>
    intro next y hy
    have earlier : i ≤ n := Nat.le_of_succ_le next
    obtain ⟨hxi, hxi', within, comparable, agree⟩ := handoff i next
    obtain ⟨orderedX, presentX⟩ := previous earlier (x i) hxi
    have positive : 0 < ρ i := lt_of_lt_of_le ((scale i earlier).positive (x i) hxi) within
    obtain ⟨-, same₁, same₃⟩ := agree (x i) (mem_ball_self positive)
    have presentX' := trapped_presence_handoff (walls (i + 1) next) (scale (i + 1) next) hxi'
      agree within comparable presentX
    have orderedX' : u₁ (i + 1) (x i) < u₃ (i + 1) (x i) := by
      rw [← same₁, ← same₃]
      exact orderedX
    exact f6_walls_pinch_free (walls (i + 1) next) (scale (i + 1) next) (connected (i + 1) next)
      hxi' orderedX' presentX' y hy

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.trapped_presence_handoff
#print axioms TwoAxisHelicoid.f6_walls_pinch_free_handoff
#print axioms TwoAxisHelicoid.f6_walls_pinch_free_chain
