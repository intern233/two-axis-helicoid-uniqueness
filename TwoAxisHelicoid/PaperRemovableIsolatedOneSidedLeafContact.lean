import TwoAxisHelicoid.PaperPositiveLogTraceOnRegularMinimalPatches
import TwoAxisHelicoid.PaperPuncturedSupportingHeightLogBarrier

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- A supporting height cannot have an isolated contact in the spatial
boundary of a genuine regular leaf, even at a curvature singularity. -/
theorem BlowdownRegularAtlas.no_isolated_supporting_height_contact
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) {x p : E3} (xr : x ∈ L \ S)
    (cp : p ∈ closure (A.leaf x)) (n : E3)
    (above : ∀ y ∈ A.leaf x, inner ℝ n p < inner ℝ n y)
    (only : ∀ᶠ y in 𝓝 p, y ∈ closure (A.leaf x) → y ≠ p → y ∈ A.leaf x) : False := by
  obtain ⟨σ, sp, inside⟩ := Metric.mem_nhds_iff.mp only
  let ρ := min (σ/2) (1/2 : ℝ)
  have rp : 0 < ρ := lt_min (by positivity) (by norm_num)
  have small : ρ ≤ 1/2 := min_le_right _ _
  have ltσ : ρ < σ := (min_le_left _ _).trans_lt (half_lt_self sp)
  have acc : p ∈ closure (closure (A.leaf x) \ {p}) := by
    apply closure_mono _ cp
    intro y hy
    refine ⟨subset_closure hy, ?_⟩
    rintro rfl
    exact (lt_irrefl _) (above _ hy)
  have rim : ∀ y ∈ closure (A.leaf x) ∩ sphere p ρ, inner ℝ n p < inner ℝ n y := by
    rintro y ⟨yc, ys⟩
    have eq : dist y p = ρ := ys
    have yn : y ≠ p := dist_pos.mp (eq.symm ▸ rp)
    exact above y (inside (eq.trans_lt ltσ : dist y p < σ) yc yn)
  obtain ⟨ε,r,ep,rr,y,⟨yc,yb⟩,yn,mx⟩ := punctured_height_minimum_gives_regularized_log_maximum
    isClosed_closure acc rp small (innerSL ℝ n) (innerSL ℝ n).continuous rim
  have yLeaf := inside (ball_subset_ball ltσ.le yb) yc yn
  exact A.no_log_maximum_on_actual_leaf xr yLeaf p n rr ep mx

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.no_isolated_supporting_height_contact
