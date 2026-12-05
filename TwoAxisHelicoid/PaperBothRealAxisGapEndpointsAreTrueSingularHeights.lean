import TwoAxisHelicoid.PaperNoFillAxialLevelsUniformlyFlattenExceptAtTheSingleAxialPoint
import TwoAxisHelicoid.PaperRawSingularHeightsExactlyFlatLevels
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Both endpoints of a nonempty finite complementary component of
a real set lie outside that component's ambient set. -/
theorem both_endpoints_of_actual_finite_real_gap_are_excluded
    {G:Set ℝ}{t lo hi:ℝ}(core:t∈G)(finite:connectedComponentIn G t=Ioo lo hi):
    t∈Ioo lo hi ∧ lo∉G ∧ hi∉G:=by
  have inside:t∈Ioo lo hi:=finite ▸ mem_connectedComponentIn core
  have sub:Ioo lo hi⊆G:=finite ▸ connectedComponentIn_subset G t
  refine ⟨inside,?_,?_⟩
  · intro lp
    have seg:Icc lo t⊆G:=by
      intro y hy
      rcases eq_or_lt_of_le hy.1 with eq|lt
      · exact eq ▸ lp
      · exact sub ⟨lt,hy.2.trans_lt inside.2⟩
    have within:=isPreconnected_Icc.subset_connectedComponentIn (right_mem_Icc.mpr inside.1.le) seg
    have impossible:=within (left_mem_Icc.mpr inside.1.le)
    rw [finite] at impossible;exact (lt_irrefl _ impossible.1)
  · intro hp
    have seg:Icc t hi⊆G:=by
      intro y hy
      rcases eq_or_lt_of_le hy.2 with eq|lt
      · exact eq ▸ hp
      · exact sub ⟨inside.1.trans_le hy.1,lt⟩
    have within:=isPreconnected_Icc.subset_connectedComponentIn (left_mem_Icc.mpr inside.2.le) seg
    have impossible:=within (right_mem_Icc.mpr inside.2.le)
    rw [finite] at impossible;exact (lt_irrefl _ impossible.2)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.both_endpoints_of_actual_finite_real_gap_are_excluded
