import TwoAxisHelicoid.PaperSpinNormalizedFrameReadings
import TwoAxisHelicoid.PaperSpinCompactTransitionBounds

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Topology Complex Filter
open scoped Topology

variable {P:Type*} [TopologicalSpace P] {r:ℝ}

/-- Extend coordinate readings outside the outer disk for the algebraic,
everywhere-defined linear equivalences in the pole-chart API. -/
def spinDiskScale (a:C(P×closedBall (0:ℂ) r,ℂ)) (t:P) (w:ℂ) : ℂ := by
  classical
  exact if h:w∈closedBall (0:ℂ) r then a (t,⟨w,h⟩) else 1

theorem spinDiskScale_value (a:C(P×closedBall (0:ℂ) r,ℂ)) {t:P} {w:ℂ} (h:w∈closedBall (0:ℂ) r) :
    spinDiskScale a t w=a (t,⟨w,h⟩) := by simp [spinDiskScale,h]

theorem spinDiskScale_nonzero (a:C(P×closedBall (0:ℂ) r,ℂ)) (n:∀ x,a x≠0) (t:P) (w:ℂ) :
    spinDiskScale a t w≠0 := by
  by_cases h:w∈closedBall (0:ℂ) r
  · exact spinDiskScale_value a h ▸ n (t,⟨w,h⟩)
  · simp [spinDiskScale,h]

theorem spinDiskScale_continuousOn (a:C(P×closedBall (0:ℂ) r,ℂ)) :
    ContinuousOn (fun (x : P × ℂ) =>spinDiskScale a x.1 x.2) (Prod.snd ⁻¹' closedBall (0:ℂ) r) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let U : Set (P × ℂ) := Prod.snd ⁻¹' closedBall (0:ℂ) r
  let g (x : U) : P × closedBall (0:ℂ) r :=(x.1.1,⟨x.1.2,x.2⟩)
  have cg:Continuous g:=(continuous_fst.comp continuous_subtype_val).prodMk ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  apply (a.continuous.comp cg).congr
  intro x
  exact (spinDiskScale_value a x.2).symm

theorem spinDiskScale_continuousAt (a:C(P×closedBall (0:ℂ) r,ℂ)) (t:P) {w:ℂ} (h:w∈ball 0 r) :
    ContinuousAt (fun (x : P × ℂ) =>spinDiskScale a x.1 x.2) (t,w) :=
  (spinDiskScale_continuousOn a).continuousAt (mem_of_superset (continuous_snd.continuousAt (isOpen_ball.mem_nhds h)) (fun _ hx=>ball_subset_closedBall hx))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinDiskScale_continuousOn
#print axioms TwoAxisHelicoid.Paper.spinDiskScale_continuousAt
