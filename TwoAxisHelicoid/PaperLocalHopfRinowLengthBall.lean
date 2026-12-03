import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Sequences
import Mathlib.Tactic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology

/-- Local Hopf–Rinow. In a locally compact metric space with almost shortest paths, Cauchy completeness up to a finite prescribed radius makes its closed ball compact. The thickening condition is the portion of the length-space property needed in the proof. -/
theorem local_compact_length_ball_of_complete_radii {M:Type*} [MetricSpace M] [LocallyCompactSpace M]
    (q:M) {R:ℝ} (rn:0≤R)
    (portion:∀ r:ℝ,0≤r → ∀ δ:ℝ,0<δ → closedBall q (r+δ/2)⊆thickening δ (closedBall q r))
    (complete:∀ r:ℝ,0≤r → r≤R → IsComplete (closedBall q r)) :
    IsCompact (closedBall q R) := by
  let B:Set ℝ:={r|r∈Icc 0 R ∧ IsCompact (closedBall q r)}
  have zero:(0:ℝ)∈B:=⟨⟨le_rfl,rn⟩,by simp⟩
  have nz:B.Nonempty:=⟨0,zero⟩
  have upper:BddAbove B:=⟨R,fun _ h=>h.1.2⟩
  let t:=sSup B
  have t0:0≤t:=le_csSup upper zero
  have tr:t≤R:=csSup_le nz fun _ h=>h.1.2
  have tb:TotallyBounded (closedBall q t):=by
    apply Metric.totallyBounded_iff.mpr
    intro ε ep
    obtain ⟨r,inB,close⟩:=exists_lt_of_lt_csSup nz (show t-ε/4<t by linarith)
    have inside:closedBall q t⊆thickening (ε/2) (closedBall q r):=
      (closedBall_subset_closedBall (show t≤r+(ε/2)/2 by linarith)).trans
        (portion r inB.1.1 _ (half_pos ep))
    obtain ⟨D,finite,cover⟩:=Metric.totallyBounded_iff.mp inB.2.totallyBounded (ε/2) (half_pos ep)
    refine ⟨D,finite,?_⟩
    intro x hx
    obtain ⟨y,hy,xy⟩:=mem_thickening_iff.mp (inside hx)
    obtain ⟨z,hz,yz⟩:=mem_iUnion₂.mp (cover hy)
    refine mem_iUnion₂.mpr ⟨z,hz,?_⟩
    change dist x z<ε
    change dist y z<ε/2 at yz
    linarith [dist_triangle x y z]
  have tc:=tb.isCompact_of_isComplete (complete t t0 tr)
  suffices eq:t=R by rwa [←eq]
  by_contra h
  have gap:t<R:=lt_of_le_of_ne tr h
  obtain ⟨δ,dp,compact⟩:=tc.exists_isCompact_cthickening
  let b:=min R (t+δ/2)
  have large:t<b:=lt_min gap (by linarith)
  have extend:closedBall q b⊆cthickening δ (closedBall q t):=
    (closedBall_subset_closedBall (min_le_right _ _)).trans
      ((portion t t0 δ dp).trans (thickening_subset_cthickening _ _))
  have member:b∈B:=⟨⟨t0.trans large.le,min_le_left _ _⟩,compact.of_isClosed_subset isClosed_closedBall extend⟩
  exact (not_lt_of_ge (le_csSup upper member)) large

end TwoAxisHelicoid.Paper
