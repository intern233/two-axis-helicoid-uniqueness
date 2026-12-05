import TwoAxisHelicoid.PaperAnyFlatCentralPlaneOfAnArbitraryPuncturedTorusBlowdownContainsAtMostTwoNonzeroSingularities
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace
/-- At most two nonzero central points are possible. If one occurs within every radius above the threshold, one occurs at or below that threshold, even if the cutoff radii only approach it. -/
theorem a_central_plane_with_at_most_two_nonzero_singular_points_and_a_singularity_inside_every_larger_cutoff_has_one_in_the_closed_unit_disk
    {S:Set E3}{n:E3}
    (two:∃u v:E3,∀x∈S,inner ℝ x n=0→x=0 ∨ x=u ∨ x=v)
    (each:∀R:ℝ,1<R→∃x∈S,x≠0 ∧ inner ℝ x n=0 ∧ ‖x‖≤R):
    ∃x∈S,x≠0 ∧ inner ℝ x n=0 ∧ ‖x‖≤1 := by
  classical
  obtain ⟨u,v,cap⟩:=two
  let d:=fun y:E3=>if 1<‖y‖ then (1+‖y‖)/2 else 2
  have dl(y:E3):1<d y:=by dsimp only [d];split <;> linarith
  have dr(y:E3)(h:1<‖y‖):d y<‖y‖:=by rw [show d y=(1+‖y‖)/2 from ite_eq_left h];linarith
  obtain ⟨x,xs,x0,level,small⟩:=each (min (d u) (d v)) (lt_min (dl u) (dl v))
  refine ⟨x,xs,x0,level,?_⟩
  by_contra! large
  rcases (cap x xs level).resolve_left x0 with xu|xv
  · subst u;exact (dr x large).not_ge (small.trans (min_le_left _ _))
  · subst v;exact (dr x large).not_ge (small.trans (min_le_right _ _))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_central_plane_with_at_most_two_nonzero_singular_points_and_a_singularity_inside_every_larger_cutoff_has_one_in_the_closed_unit_disk
