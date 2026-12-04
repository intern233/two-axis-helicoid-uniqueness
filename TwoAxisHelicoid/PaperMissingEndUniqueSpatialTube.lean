import TwoAxisHelicoid.PaperCauchyTailInSpatialComponent
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
/-- Finiteness of the local exceptional spatial values isolates the spatial
limit of *any* missing intrinsic Cauchy endpoint in a tube around the chosen
sequence, even when that tube contains multiple intrinsic ends. -/
theorem missing_end_tube_has_only_one_spatial_limit
    {M : Type*} [MetricSpace M] (P : M → E3) (lip : LipschitzWith 1 P)
    (pc : ∀ q : M, ∀ r : ℝ, 0 < r → IsPreconnected (ball q r))
    {u : ℕ → M} (cu : CauchySeq u) {b : E3} (cv : Tendsto (P ∘ u) atTop (𝓝 b))
    {ρ : ℝ} (rp : 0 < ρ)
    (finite : ∀ c : M, ∃ E : Set E3, E.Finite ∧ ∀ w : ℕ → M,
      (∀ n, w n ∈ connectedComponentIn (P ⁻¹' ball b ρ) c) → CauchySeq w →
      ∀ z ∈ ball b ρ, z ∉ E → Tendsto (P ∘ w) atTop (𝓝 z) → ∃ x, Tendsto w atTop (𝓝 x)) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ j in atTop, ∀ w : ℕ → M, (∀ n, w n ∈ closedBall (u j) d) →
      CauchySeq w → (¬ ∃ x, Tendsto w atTop (𝓝 x)) → Tendsto (P ∘ w) atTop (𝓝 b) := by
  have ld (x y : M) : dist (P x) (P y) ≤ dist x y := by simpa using lip.dist_le_mul x y
  obtain ⟨c,tail⟩ := cauchy_tail_in_spatial_ball_component P ld pc cu cv rp
  obtain ⟨E,ef,att⟩ := finite c
  have good := (ef.sdiff (t := {b})).isClosed.isOpen_compl
  have mem : b ∈ (E \ {b})ᶜ := fun hb => hb.2 rfl
  obtain ⟨r,pr,inside⟩ := Metric.mem_nhds_iff.mp (inter_mem (good.mem_nhds mem) (isOpen_ball.mem_nhds (mem_ball_self rp)))
  let d := min r ρ / 4
  have dp : 0 < d := by dsimp [d];positivity
  have dr : 4*d ≤ r := by dsimp [d];linarith [min_le_left r ρ]
  have dρ : 4*d ≤ ρ := by dsimp [d];linarith [min_le_right r ρ]
  refine ⟨d,dp,?_⟩
  filter_upwards [tail,cv.eventually (ball_mem_nhds b dp)] with j hj near
  have cj : dist (P (u j)) b < d := near
  have sub := intrinsic_closed_ball_in_spatial_component P pc ld b ρ c (u j) hj dp (by linarith)
  intro w wh cw miss
  obtain ⟨z,cz⟩ := cauchySeq_tendsto_of_complete (lip.uniformContinuous.comp_cauchySeq cw)
  have close : z ∈ closedBall (P (u j)) d := by
    apply isClosed_closedBall.mem_of_tendsto cz
    exact Eventually.of_forall (fun n => (ld (w n) (u j)).trans (wh n))
  have zr : z ∈ ball b r := by
    have := dist_triangle z (P (u j)) b
    change dist z b < r
    linarith only [this,show dist z (P (u j)) ≤ d from close,cj,dr,dp]
  have sides := inside zr
  by_cases eq : z = b
  · exact eq ▸ cz
  · have ez : z ∉ E := fun h => sides.1 ⟨h,fun e => eq e⟩
    exact (miss (att w (fun n => sub (wh n)) cw z sides.2 ez cz)).elim
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.missing_end_tube_has_only_one_spatial_limit
