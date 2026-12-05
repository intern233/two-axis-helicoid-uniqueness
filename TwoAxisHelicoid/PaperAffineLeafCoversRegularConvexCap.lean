import TwoAxisHelicoid.PaperOriginalDeepComponentsYieldWholeOffsetLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace
/-- Any connected regular portion of the support plane through a marked
flat leaf point belongs to this very leaf. -/
theorem ActualRegularOffsetPlane.affine_leaf_covers_connected_regular_set
    {s:PaperSurface}{a:ℕ→ℝ}{n:E3}(B:ActualRegularOffsetPlane s a n)
    {x m:E3}(xr:x∈B.L \ B.P)(un:‖m‖=1)
    (normal:∀y∈B.atlas.leaf x,∀w∈B.atlas.tangentPlane y,inner ℝ (coordinateToEuclidean w) m=0)
    {K:Set E3}(connected:IsPreconnected K)(start:x∈K)
    (inside:∀z∈K,inner ℝ z m=inner ℝ x m ∧ z∉B.P):
    K⊆B.atlas.leaf x:=by
  let A:=B.atlas.leaf x
  obtain ⟨W,op,eq⟩:=B.atlas.leaf_open_in_plane_of_constant_normal xr un normal
  have same(z:E3)(zk:z∈K):z∈A ↔ z∈W:=by
    constructor
    · exact fun h=>((Set.ext_iff.mp eq z).mp h).1
    · exact fun h=>(Set.ext_iff.mp eq z).mpr ⟨h,(inside z zk).1⟩
  have cover:K⊆W∪(closure A)ᶜ:=by
    intro z zk
    by_cases zw:z∈W
    · exact Or.inl zw
    · right;intro close
      exact zw ((same z zk).mp (raw_single_flat_leaf_closed_away_from_singular B.finer B.atlas B.regular B.hits B.outside xr un normal close (inside z zk).2 (inside z zk).1))
  intro y hy
  by_contra out
  have yout:y∈(closure A)ᶜ:=by rcases cover hy with h|h;exact False.elim (out ((same y hy).mpr h));exact h
  obtain ⟨z,zk,zw,za⟩:=connected W (closure A)ᶜ op isClosed_closure.isOpen_compl cover
    ⟨x,start,(same x start).mp (B.atlas.mem_leaf_self x)⟩ ⟨y,hy,yout⟩
  exact za (subset_closure ((same z zk).mpr zw))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.ActualRegularOffsetPlane.affine_leaf_covers_connected_regular_set
