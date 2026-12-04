import TwoAxisHelicoid.PaperRawDoubleEndTouchingDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology ContDiff NNReal
variable {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
variable {A:BlowdownRegularAtlas s a l S L} {o:E3} {r:ℝ}

def RawSingularCenteredGraph.verticalCovector (Q:RawSingularCenteredGraph A o r) : E3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj 2).comp (Q.frame.symm.toContinuousLinearMap.comp surfaceCartesianEquiv.toContinuousLinearMap)

theorem RawSingularCenteredGraph.vertical_coordinate_lipschitz (Q:RawSingularCenteredGraph A o r) :
    LipschitzWith ‖Q.verticalCovector‖₊ (fun v=>Q.localCoordinates v 2) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  change dist (Q.verticalCovector (v-o)) (Q.verticalCovector (w-o)) ≤ _
  simpa only [dist_sub_right] using Q.verticalCovector.lipschitzWith.dist_le_mul (v-o) (w-o)

theorem RawSingularCenteredGraph.smooth_center_gap (Q:RawSingularCenteredGraph A o r) (pr:0<r) :
    ContDiffAt ℝ ∞ Q.heightGap o := by
  have tr : ContDiff ℝ ∞ (fun y:E3=>y-o) := contDiff_id.sub contDiff_const
  have vert : ContDiff ℝ ∞ (fun y=>Q.localCoordinates y 2) := Q.verticalCovector.contDiff.comp tr
  have hor : ContDiff ℝ ∞ Q.basePoint := Q.horizontalProjection.contDiff.comp tr
  exact vert.contDiffAt.sub (((Q.graphData _ (Q.basePoint_center ▸ mem_ball_self pr)).1).comp o hor.contDiffAt)

theorem RawSingularCenteredGraph.central_height_compact_bounds (Q:RawSingularCenteredGraph A o r) (pr:0<r) :
    ∃ K : ℝ≥0, LipschitzOnWith K Q.height (ball 0 (r/2)) ∧
      ∀ z∈closedBall (0:ℂ) (r/2), ‖fderiv ℝ Q.height z‖≤(K:ℝ) ∧ ‖fderiv ℝ (fderiv ℝ Q.height) z‖≤(K:ℝ) := by
  let V := closedBall (0:ℂ) (r/2)
  have inside : V ⊆ ball 0 r := closedBall_subset_ball (half_lt_self pr)
  have smooth {z} (hz:z∈V) := (Q.graphData z (inside hz)).1
  have ct : ContinuousOn (fun z=>‖fderiv ℝ (fderiv ℝ Q.height) z‖) V := by
    intro z hz
    exact (((smooth hz).fderiv_right (m:=∞) (by simp) |>.fderiv_right (m:=1) (by simp)).continuousAt.norm.continuousWithinAt)
  obtain ⟨b,bound⟩ := (isCompact_closedBall (0:ℂ) (r/2)).bddAbove_image ct
  let B : ℝ≥0 := ⟨max 1 b, (by positivity : (0:ℝ)≤1).trans (le_max_left _ _)⟩
  have all (z) (hz:z∈V) : ‖fderiv ℝ Q.height z‖≤(B:ℝ) ∧ ‖fderiv ℝ (fderiv ℝ Q.height) z‖≤(B:ℝ) :=
    ⟨(Q.slope z (inside hz)).trans ((by norm_num : (1:ℝ)/100≤1).trans (le_max_left _ _)),
      (bound (mem_image_of_mem _ hz)).trans (le_max_right _ _)⟩
  exact ⟨B,(convex_ball _ _).lipschitzOnWith_of_nnnorm_fderiv_le (fun _ hz=>(smooth (ball_subset_closedBall hz)).differentiableAt (by simp))
    (fun _ hz=>(all _ (ball_subset_closedBall hz)).1),all⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RawSingularCenteredGraph.smooth_center_gap
#print axioms TwoAxisHelicoid.Paper.RawSingularCenteredGraph.central_height_compact_bounds
