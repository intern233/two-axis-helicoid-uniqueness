import TwoAxisHelicoid.PaperActualLeafOpenCharts

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology
open scoped Topology

variable {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (regular:x∈L\S)

/-- A genuine regular disk with a uniform chord lower bound around its
center gives a compact disk in the leaf's intrinsic topology. We work
in its smaller concentric disk so its boundary stays in the same chart. -/
theorem BlowdownRegularAtlas.intrinsicLeaf_disk_barrier (p:IntrinsicBlowdownLeaf A x)
    (P:ActualRegularLimitPatch s a l L p.position) {d c:ℝ} (dp:0<d) (small:d<1/4096)
    (onLeaf:∀ w∈closedBall (0:ℂ) d,coordinateToEuclidean (P.position w)∈A.leaf p.position)
    (lower:∀ w∈closedBall (0:ℂ) d,c*dist w 0≤dist (coordinateToEuclidean (P.position w)) p.position) :
    letI:=A.intrinsicLeafTopology regular
    ∃ f:ℂ→IntrinsicBlowdownLeaf A x, ContinuousOn f (closedBall 0 (d/2)) ∧
      IsOpen (f '' ball 0 (d/2)) ∧ p∈f '' ball 0 (d/2) ∧
      ∀ w:ℂ,dist w 0=d/2 → c*(d/2)≤dist (f w).position p.position := by
  classical
  let _ := A.intrinsicLeafTopology regular
  have same : A.leaf p.position=A.leaf x := by
    rcases A.leaf_eq_or_disjoint p.position x with h|h
    · exact h
    · exact (Set.disjoint_left.mp h (A.mem_leaf_self _) p.mem_leaf).elim
  have on (w:ℂ) (hw:w∈ball 0 d) : coordinateToEuclidean (P.position w)∈A.leaf x :=
    same ▸ onLeaf w (ball_subset_closedBall hw)
  let f : ℂ→IntrinsicBlowdownLeaf A x := fun w=>if h:w∈ball 0 d then ⟨_,on w h⟩ else p
  have form (w:ℂ) (hw:w∈ball 0 d) : (f w).position=coordinateToEuclidean (P.position w) := by simp only [f,dite_eq_left hw]
  have domain : ball (0:ℂ) d⊆ball 0 (1/4096) := ball_subset_ball small.le
  have inner : closedBall (0:ℂ) (d/2)⊆ball 0 d := closedBall_subset_ball (half_lt_self dp)
  have sub : ball (0:ℂ) (d/2)⊆ball 0 d := ball_subset_closedBall.trans inner
  have cont : ContinuousOn f (ball 0 d) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert A.intrinsicLeaf_patch_continuous regular P isOpen_ball domain on using 1
    ext w : 1
    exact IntrinsicBlowdownLeaf.ext (form w w.property)
  have eq : f '' ball 0 (d/2) =
      {q:IntrinsicBlowdownLeaf A x | q.position ∈ (fun w=>coordinateToEuclidean (P.position w)) '' ball 0 (d/2)} := by
    ext q
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨w,hw,(form w (sub hw)).symm⟩
    · rintro ⟨w,hw,hq⟩
      exact ⟨w,hw,IntrinsicBlowdownLeaf.ext ((form w (sub hw)).trans hq)⟩
  refine ⟨f,cont.mono inner,?_,?_,?_⟩
  · rw [eq]
    exact A.intrinsicLeaf_open_patch regular P isOpen_ball (sub.trans domain) (fun w hw=>on w (sub hw))
  · have zero : (0:ℂ)∈ball 0 (d/2) := mem_ball_self (half_pos dp)
    exact ⟨0,zero,IntrinsicBlowdownLeaf.ext ((form 0 (sub zero)).trans P.center)⟩
  · intro w hw
    have incl : w∈closedBall (0:ℂ) (d/2) := mem_closedBall.mpr hw.le
    rw [form w (inner incl),← hw]
    exact lower _ (ball_subset_closedBall (inner incl))

end TwoAxisHelicoid.Paper
