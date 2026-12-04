import TwoAxisHelicoid.PaperRawSingularCenteredGraphs
import TwoAxisHelicoid.PaperTiltedGraphSequence

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Filter Set Metric Topology
open scoped Topology ContDiff

/-- A uniform Taylor estimate for the physical positions in all raw
graph patches whose normalized radii have a common lower bound. -/
theorem raw_centered_graph_uniform_taylor
    {s : PaperSurface} {a : ℕ→ℝ} {l : Ultrafilter ℕ} {S L:Set E3}
    {A:BlowdownRegularAtlas s a l S L} {d:ℝ} (dp : 0<d) :
    ∃ H:ℝ,0<H ∧ ∀ {o:E3} {r:ℝ},d≤r → ∀ P:RawSingularCenteredGraph A o r,
    ∀ z∈ball (0:ℂ) (d/4),‖P.position z-P.position 0-fderiv ℝ P.position 0 z‖ ≤ H*‖z‖^2 := by
  obtain ⟨K,Kp,all⟩ := uniform_cartesian_orthogonal_bounds
  let H:=K*(172032/d)
  have Hp : 0<H := by dsimp [H]; positivity
  refine ⟨H,Hp,?_⟩
  intro o r dr P z hz
  let V:=ball (0:ℂ) (d/4)
  have inner := ball_subset_ball (x:=(0:ℂ)) ((show d/4≤d by linarith).trans dr)
  have data := tilted_filled_graph_derivative_bounds dp P.frame (all _ P.orthogonal).1 (all _ P.orthogonal).2
    (fun b hb=>P.graphData b (ball_subset_ball dr hb)) (fun b hb=>P.slope b (ball_subset_ball dr hb))
  have h0 : (0:ℂ)∈V := mem_ball_self (by positivity)
  have diff (b:ℂ) (hb:b∈V) : DifferentiableAt ℝ P.position b :=
    ((data.1 b hb).1.add_const (WithLp.ofLp o))
  let B:=fderiv ℝ P.position 0
  let g (b:ℂ):= P.position b - B b
  have dg (b:ℂ) (hb:b∈V) : HasFDerivAt g (fderiv ℝ P.position b-B) b :=
    ((diff b hb).hasFDerivAt.sub B.hasFDerivAt)
  have bv : closedBall (0:ℂ) ‖z‖ ⊆ V := closedBall_subset_ball (mem_ball_zero_iff.mp hz)
  have bound (b) (hb:b∈closedBall (0:ℂ) ‖z‖) : ‖fderiv ℝ g b‖≤H*‖z‖ := by
    rw [(dg b (bv hb)).fderiv]
    change ‖fderiv ℝ P.position b-fderiv ℝ P.position 0‖≤_
    rw [P.position_derivative (inner (bv hb)),P.position_derivative (inner h0)]
    apply ((data.2 0 h0 b (bv hb))).trans
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hb) Hp.le
  have mvt := (convex_closedBall (0:ℂ) ‖z‖).norm_image_sub_le_of_norm_fderiv_le
    (fun b hb=>(dg b (bv hb)).differentiableAt) bound (mem_closedBall_self (norm_nonneg z))
    (show z∈closedBall (0:ℂ) ‖z‖ from mem_closedBall_zero_iff.mpr le_rfl)
  simpa only [g,B,map_zero,sub_zero,sub_right_comm,mul_assoc,pow_two] using mvt
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_centered_graph_uniform_taylor
