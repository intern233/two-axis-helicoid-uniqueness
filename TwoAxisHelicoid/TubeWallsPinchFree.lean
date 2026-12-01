import TwoAxisHelicoid.TubeTrappedSweep

/-!
# Walls with a trapped minimal surface between them cannot cross (R1)

`f6_walls_pinch_free` is R1 of the audit study (§4.11(D)). Let a regular minimal
surface be trapped between two δ-Lipschitz walls over `U` (`TrappedWalls`), let
`r` be an admissible scale on a preconnected set `V` (`TrappedScale`), and suppose
that at one point `p₀ ∈ V` the walls are ordered and the surface is present near
the midpoint. Then the walls stay strictly ordered on all of `V`, and the surface is
present near every midpoint over `V`.

The proof is a connectedness argument for the property "ordered and present". It
spreads (`trapped_presence_spreads`). Its failure spreads too: where the surface is
absent this is `trapped_absence_spreads`; where the walls are reversed it follows from
continuity; and present-but-touching is impossible by the pinch lemma
(`trapped_pinch_free`). No embeddedness of the walls and no branch-point
exclusion are used; the walls need not be minimal.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Metric
open scoped Topology

/-- **R1: walls with a trapped minimal surface between them never cross.** -/
theorem f6_walls_pinch_free {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {U : Set ℂ} {u₁ u₃ : ℂ → ℝ} {δ : ℝ} (walls : TrappedWalls Y U u₁ u₃ δ)
    {V : Set ℂ} {r : ℂ → ℝ} (scale : TrappedScale Y U u₁ u₃ V r) (connected : IsPreconnected V)
    {p₀ : ℂ} (hp₀ : p₀ ∈ V) (ordered : u₁ p₀ < u₃ p₀)
    (present : TrappedPresence Y U u₁ u₃ p₀ (r p₀)) :
    ∀ x ∈ V, u₁ x < u₃ x ∧ TrappedPresence Y U u₁ u₃ x (r x) := by
  have locally : ∀ a ∈ V, ∀ᶠ b in 𝓝[V] a,
      ((u₁ a < u₃ a ∧ TrappedPresence Y U u₁ u₃ a (r a)) ↔
        (u₁ b < u₃ b ∧ TrappedPresence Y U u₁ u₃ b (r b))) := by
    intro a ha
    have inU : a ∈ U :=
      scale.margin a ha (mem_closedBall_self (by linarith [scale.positive a ha]))
    have wall₁ : Tendsto u₁ (𝓝[V] a) (𝓝 (u₁ a)) :=
      ((walls.continuous₁.continuousAt (walls.openU.mem_nhds inU)).tendsto).mono_left
        nhdsWithin_le_nhds
    have wall₃ : Tendsto u₃ (𝓝[V] a) (𝓝 (u₃ a)) :=
      ((walls.continuous₃.continuousAt (walls.openU.mem_nhds inU)).tendsto).mono_left
        nhdsWithin_le_nhds
    by_cases pa : TrappedPresence Y U u₁ u₃ a (r a)
    · by_cases oa : u₁ a < u₃ a
      · filter_upwards [wall₁.eventually_lt wall₃ oa, trapped_presence_spreads walls scale ha pa]
          with b ob pb
        exact iff_of_true ⟨oa, pa⟩ ⟨ob, pb⟩
      · rcases (not_lt.mp oa).lt_or_eq with reversed | touching
        · filter_upwards [wall₃.eventually_lt wall₁ reversed] with b reversedB
          exact iff_of_false (fun h => oa h.1) (fun h => lt_asymm h.1 reversedB)
        · exfalso
          obtain ⟨q, inside, close⟩ := pa
          exact trapped_pinch_free walls.continuousY walls.regular walls.minimal walls.openU
            walls.continuous₁ walls.continuous₃ walls.trap walls.small (scale.positive a ha)
            (scale.margin a ha) (walls.lipschitz a (8 * r a) (scale.margin a ha)) touching.symm
            (scale.proper a ha) ⟨q, inside, by linarith [scale.positive a ha]⟩
    · filter_upwards [trapped_absence_spreads walls scale ha pa] with b pb
      exact iff_of_false (fun h => pa h.2) (fun h => pb h.2)
  intro x hx
  exact (connected.induction₂
    (fun a b => (u₁ a < u₃ a ∧ TrappedPresence Y U u₁ u₃ a (r a)) ↔
      (u₁ b < u₃ b ∧ TrappedPresence Y U u₁ u₃ b (r b)))
    locally (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm) hp₀ hx).mp
    ⟨ordered, present⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.f6_walls_pinch_free
