import TwoAxisHelicoid.PaperEveryNonemptyTrueCurvatureSetContainsTheCoreAndEveryGenuineFlatPlaneIsTheClosureOfItsSingleRegularLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- Any regular leaf whose marked point is strictly between two entire flat
levels remains strictly between those levels in its entirety. -/
theorem BlowdownRegularAtlas.two_complete_flat_levels_separate_an_entire_intervening_regular_leaf
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    {m x:E3}{u v:ℝ}(xr:x∈L\S)(between:inner ℝ x m∈Ioo u v)
    (fix:∀c:ℝ,c=u ∨ c=v→∀w∈L\S,inner ℝ w m=c→A.leaf w={z:E3|inner ℝ z m=c}\S):
    ∀z∈A.leaf x,inner ℝ z m∈Ioo u v:=by
  let H:=fun z:E3=>inner ℝ z m
  have cont:Continuous H:=continuous_id.inner continuous_const
  have pc:=(A.leaf_isConnected x).isPreconnected
  have no(c:ℝ)(b:c=u ∨ c=v)(w:E3)(hw:w∈A.leaf x)(eq:H w=c):False:=by
    have leaf:=fix c b w (A.leaf_subset_regular xr hw) eq
    have back:x∈A.leaf w:=Relation.EqvGen.symm _ _ hw
    rw [leaf] at back
    have h:H x=c:=back.1
    rcases b with rfl|rfl
    · exact between.1.ne h.symm
    · exact between.2.ne h
  intro z hz
  constructor
  · by_contra! small
    obtain ⟨w,hw,atw⟩:=pc.intermediate_value hz (A.mem_leaf_self x) cont.continuousOn (show u∈Icc (H z) (H x) from ⟨small,between.1.le⟩)
    exact no u (Or.inl rfl) w hw atw
  · by_contra! big
    obtain ⟨w,hw,atw⟩:=pc.intermediate_value (A.mem_leaf_self x) hz cont.continuousOn (show v∈Icc (H x) (H z) from ⟨between.2.le,big⟩)
    exact no v (Or.inr rfl) w hw atw
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.two_complete_flat_levels_separate_an_entire_intervening_regular_leaf
