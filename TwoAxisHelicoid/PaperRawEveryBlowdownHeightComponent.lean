import TwoAxisHelicoid.PaperRawAllHeightFrontiers
import TwoAxisHelicoid.PaperRawBlowdownHeightComponentUnbounded

namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology
open scoped Topology Manifold
noncomputable section

/-- Every height slice of a true two-sided spatial blowdown crosses every
off-origin compact neighborhood of each of its points. This includes singular
limit points, directions tangent to a limiting leaf, and critical heights. -/
theorem raw_blowdown_all_heights_meet_compact_frontiers
    {s : PaperSurface} {ι : Type*} {l : Filter ι} [l.NeBot]
    {a : ι → ℝ} (positive : ∀ j, 0 < a j) (shrinks : Tendsto a l (𝓝 0))
    {L : Set E3} (closedL : IsClosed L)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ j in l, ∃ p : s.carrier,
      a j • coordinateToEuclidean (s.position p) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ j in l, ∀ p : s.carrier,
      a j • coordinateToEuclidean (s.position p) ∉ V)
    {x : E3} (xl : x ∈ L) (F : HelicoidSpatialFrame)
    {V : Set E3} (compact : IsCompact V) (near : V ∈ 𝓝 x) (away : (0 : E3) ∉ V) :
    ∃ y ∈ frontier V, y ∈ L ∧ blowdownFrameLinearHeight F y = blowdownFrameLinearHeight F x := by
  let H := blowdownFrameLinearHeight F
  let X (j : ι) (q : s.carrier) := a j • coordinateToEuclidean (s.position q)
  let G : HelicoidSpatialFrame := ⟨F.linear,F.orthogonal,0⟩
  have identity (j : ι) (q : s.carrier) : H (X j q) = a j * (G.homeo (s.position q) 2) := by
    change (F.linear (surfaceCartesianEquiv (a j • coordinateToEuclidean (s.position q)))) 2 =
      a j * ((0+F.linear (s.position q)) 2)
    simp only [map_smul,surfaceCartesian_toEuclidean,zero_add,Pi.smul_apply,smul_eq_mul]
  by_contra! missing
  obtain ⟨δ,dp,gap⟩ := raw_compact_frontier_without_level_has_uniform_original_gap X closedL
    (compact.of_isClosed_subset isClosed_frontier (frontier_subset_closure.trans_eq compact.isClosed.closure_eq))
    outside H H.continuous missing
  obtain ⟨C,cc,cross⟩ := raw_all_heights_cross_compact_region_frontiers s
  have core := raw_compact_region_away_origin_avoids_original_core shrinks compact away cc
  have nbh : V ∩ H ⁻¹' ball (H x) δ ∈ 𝓝 x :=
    inter_mem near ((isOpen_ball.preimage H.continuous).mem_nhds (mem_ball_self dp))
  obtain ⟨j,miss,empty,⟨p,pv,ph⟩⟩ := (gap.and (core.and (hits x xl _ nbh))).exists
  obtain ⟨q,eq,qv⟩ := cross G (a j) (positive j) V compact empty p pv
  have same : H (X j q)= H (X j p) := by rw [identity,eq,← identity]
  have contradiction := miss q qv
  rw [same] at contradiction
  exact (not_lt_of_ge (mem_ball.mp ph).le) contradiction

/-- For every original paper surface, every compact component of every height
slice of a two-sided spatial blowdown contains the origin. -/
theorem raw_every_blowdown_height_component_reaches_origin_or_infinity
    {s : PaperSurface} {ι : Type*} {l : Filter ι} [l.NeBot]
    {a : ι → ℝ} (positive : ∀ j, 0 < a j) (shrinks : Tendsto a l (𝓝 0))
    {L : Set E3} (closedL : IsClosed L)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ j in l, ∃ p : s.carrier,
      a j • coordinateToEuclidean (s.position p) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ j in l, ∀ p : s.carrier,
      a j • coordinateToEuclidean (s.position p) ∉ V)
    (F : HelicoidSpatialFrame) (c : ℝ) (p : ↥(L ∩ (blowdownFrameLinearHeight F) ⁻¹' {c})) :
    (∃ q ∈ connectedComponent p, (q : E3) = 0) ∨
      ∀ R : ℝ, ∃ q ∈ connectedComponent p, R < ‖(q : E3)‖ := by
  let T := L ∩ (blowdownFrameLinearHeight F) ⁻¹' {c}
  by_cases inf : ∀ R : ℝ, ∃ q ∈ connectedComponent p, R < ‖(q : E3)‖
  · exact Or.inr inf
  left
  push Not at inf
  obtain ⟨R,bnd⟩ := inf
  have tc : IsClosed T := closedL.inter (isClosed_singleton.preimage (blowdownFrameLinearHeight F).continuous)
  have compact : IsCompact (connectedComponent p) :=
    (tc.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage (isCompact_closedBall (0:E3) R)).of_isClosed_subset
      isClosed_connectedComponent (fun q hq => mem_closedBall_zero_iff.mpr (bnd q hq))
  apply compact_component_of_off_point_frontier_test_contains_exception tc p _ compact
  intro V cv xv avoid
  obtain ⟨y,front,yl,equal⟩ := raw_blowdown_all_heights_meet_compact_frontiers positive shrinks
    closedL hits outside p.property.1 F cv xv avoid
  exact ⟨y,front,yl,equal.trans (show blowdownFrameLinearHeight F (p:E3) = c from p.property.2)⟩
end
end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.raw_blowdown_all_heights_meet_compact_frontiers
#print axioms TwoAxisHelicoid.Paper.raw_every_blowdown_height_component_reaches_origin_or_infinity

