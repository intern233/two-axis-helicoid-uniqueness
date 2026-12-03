import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology
open scoped Topology

/-- Every connected parameter family beginning inside a chart stays
there if its spatial image cannot meet the image of the boundary circle.
It is enough that the inner image is open in the intrinsic topology;
the full immersed leaf may accumulate elsewhere. -/
theorem disk_plaque_traps_connected_family {M T V:Type*} [TopologicalSpace M] [T2Space M]
    [TopologicalSpace T] [PreconnectedSpace T] [PseudoMetricSpace V]
    {r:ℝ} {f:ℂ→M} (cont:ContinuousOn f (closedBall 0 r))
    (op:IsOpen (f '' ball 0 r)) (X:M→V) {y:V} {b:ℝ}
    (fence:∀ w:ℂ,dist w 0=r → b≤dist (X (f w)) y)
    {γ:T→M} (curve:Continuous γ) {t₀:T} (start:γ t₀∈f '' ball 0 r)
    (small:∀ t,dist (X (γ t)) y<b) : ∀ t,γ t∈f '' ball 0 r := by
  let U:=f '' ball 0 r
  have compact : IsCompact (f '' closedBall 0 r) := (isCompact_closedBall (0:ℂ) r).image_of_continuousOn cont
  have contain : closure U⊆f '' closedBall 0 r :=
    closure_minimal (image_mono ball_subset_closedBall) compact.isClosed
  have closed : IsClosed (γ ⁻¹' U) := by
    apply isClosed_of_closure_subset
    intro t ht
    obtain ⟨w,hw,same⟩ := contain (curve.closure_preimage_subset U ht)
    have inside : w∈ball 0 r := by
      apply lt_of_le_of_ne (mem_closedBall.mp hw)
      intro eq
      have hit := fence w eq
      rw [same] at hit
      exact (small t).not_ge hit
    exact ⟨w,inside,same⟩
  have eq := IsClopen.eq_univ ⟨closed,op.preimage curve⟩ ⟨t₀,start⟩
  intro t
  exact Set.eq_univ_iff_forall.mp eq t

end TwoAxisHelicoid.Paper
