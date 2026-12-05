import TwoAxisHelicoid.PaperEveryIsolatedEssentialHolomorphicPunctureHasAnArbitrarilyLargeRegularValueWithInfinitelyManyPreimagesInEveryCollar
import Mathlib.Analysis.Complex.AbsMax
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex
open scoped Topology

/-- Bounds on a cofinal subfamily of arbitrary separators propagate throughout
a punctured neighborhood by the maximum principle, including for a
holomorphic quotient of physical null coefficients. -/
theorem a_holomorphic_puncture_bounded_on_cofinal_shrinking_separating_boundaries_has_a_bounded_meromorphic_extension
    {ι:Type*}{l:Filter ι}{R:ℝ}(pr:0<R)(F:ℂ→ℂ)
    (an:AnalyticOnNhd ℂ F {z:ℂ|0<‖z‖ ∧ ‖z‖<R})
    (U:ι→Set ℂ)(op:∀i,IsOpen (U i))(owns:∀i,(0:ℂ)∈U i)
    (sh:∀δ>0,∀ᶠ i in l,closure (U i)⊆ball 0 δ)
    (B:ℝ)(bd:∃ᶠ i in l,∀z∈frontier (U i),‖F z‖≤B):
    (∃δ>0,∀z:ℂ,0<‖z‖→‖z‖<δ→‖F z‖≤B) ∧ MeromorphicAt F 0:=by
  obtain ⟨i,bi,small⟩:=(bd.and_eventually (sh R pr)).exists
  obtain ⟨δ,dp,sub⟩:=Metric.mem_nhds_iff.mp ((op i).mem_nhds (owns i))
  have est(z:ℂ)(zp:0<‖z‖)(zd:‖z‖<δ):‖F z‖≤B:=by
    obtain ⟨j,bj,tiny⟩:=(bd.and_eventually (sh ‖z‖ zp)).exists
    let A:=U i ∩ (U j)ᶜ
    have incl:closure A⊆closure (U i) ∩ (U j)ᶜ:=closure_minimal
      (inter_subset_inter subset_closure subset_rfl) (isClosed_closure.inter (op j).isClosed_compl)
    have valid(x:ℂ)(hx:x∈closure A):0<‖x‖ ∧ ‖x‖<R:=
      ⟨norm_pos_iff.mpr (fun e=>(incl hx).2 (e ▸ owns j)),mem_ball_zero_iff.mp (small (incl hx).1)⟩
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (U:=A)
      (isBounded_ball.subset (fun x (hx:x∈A)=>small (subset_closure hx.1)))
      (DifferentiableOn.diffContOnCl (fun x hx=>(an x (valid x hx)).differentiableAt.differentiableWithinAt))
    · intro x hx
      have edges:=frontier_inter_subset (U i) (U j)ᶜ hx
      rw [frontier_compl] at edges
      exact edges.elim (fun h=>bi _ h.1) (fun h=>bj _ h.2)
    · exact subset_closure ⟨sub (mem_ball_zero_iff.mpr zd),fun h=>(lt_irrefl ‖z‖) (mem_ball_zero_iff.mp (tiny (subset_closure h)))⟩
  refine ⟨⟨δ,dp,est⟩,?_⟩
  by_contra no
  obtain ⟨w,high,_,many⟩:=an_isolated_essential_puncture_has_arbitrarily_large_regular_real_values_repeated_at_all_depths pr F an no B
  obtain ⟨z,zp,zd,zw⟩:=(many δ dp).nonempty
  have low:=est z zp (zd.trans_le (min_le_right _ _))
  rw [zw] at low
  exact high.not_ge low
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_holomorphic_puncture_bounded_on_cofinal_shrinking_separating_boundaries_has_a_bounded_meromorphic_extension
