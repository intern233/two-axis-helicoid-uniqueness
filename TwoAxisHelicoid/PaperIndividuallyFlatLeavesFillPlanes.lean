import TwoAxisHelicoid.PaperRegularBlowdownTangentClosed
import TwoAxisHelicoid.PaperParallelLeafClosure
import TwoAxisHelicoid.PaperRegularAtlasGivenNormalPlane
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace
noncomputable section

/-- Individually flat regular leaves fill their affine planes up to the
singular set whenever the latter has countable slice. The individual
normal choices need not agree between leaves, and their relative
closedness is deduced using physical centers orthX the original surfaces. -/
theorem raw_individually_flat_leaf_fills_its_plane {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ}
    (finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (flat:∀ u∈L \ S,∃ m:E3,‖m‖=1 ∧ ∀ z∈A.leaf u,∀ v∈A.tangentPlane z,⟪coordinateToEuclidean v,m⟫_ℝ=0)
    {x n:E3} (hx:x∈L \ S) (hn:‖n‖=1) (orth:∀ z∈A.leaf x,∀ v∈A.tangentPlane z,⟪coordinateToEuclidean v,n⟫_ℝ=0)
    (count:(S ∩ {y:E3|⟪y,n⟫_ℝ=⟪x,n⟫_ℝ}).Countable) :
    A.leaf x={y:E3|⟪y,n⟫_ℝ=⟪x,n⟫_ℝ} \ S := by
  apply A.leaf_eq_plane_sdiff_singular_of_closed hx hn orth
    (isPathConnected_plane_sdiff_of_countable_slice hn count).isConnected.isPreconnected
  refine ⟨closure (A.leaf x),isClosed_closure,?_⟩
  have plane:=A.leaf_contained_in_plane_of_constant_normal x n orth
  apply Subset.antisymm
  · intro y hy;exact ⟨subset_closure hy,plane y hy,(A.leaf_subset_regular hx hy).2⟩
  · rintro y ⟨cl,level,notS⟩
    change ⟪y,n⟫_ℝ=⟪x,n⟫_ℝ at level
    have yL:y∈L:=closure_minimal (fun z hz=>(A.leaf_subset_regular hx hz).1) A.closedL cl
    have yr:y∈L \ S:=⟨yL,notS⟩
    obtain ⟨m,um,om⟩:=flat y yr
    obtain ⟨seq,inside,lim⟩:=mem_closure_iff_seq_limit.mp cl
    obtain ⟨W,wOpen,chart⟩:=A.leaf_open_in_plane_of_constant_normal yr um om
    have yw:y∈W:=(chart ▸ A.mem_leaf_self y).1
    obtain ⟨z,zw,zx⟩:=(_root_.mem_closure_iff.mp cl) W wOpen yw
    let v:=surfaceCartesianEquiv (z-y)
    have bv:coordinateToEuclidean v=z-y:=surfaceEuclidean_toCartesian _
    have perp:⟪coordinateToEuclidean v,n⟫_ℝ=0:=by rw [bv,inner_sub_left,plane z zx,level,sub_self]
    have tan:v∈A.tangentPlane y:=raw_regular_blowdown_tangent_closed_under_limits finer A yr (regular y notS)
      seq (fun i=>A.leaf_subset_regular hx (inside i)) lim v (fun i=>
        (regular_atlas_tangent_iff_orthogonal_to_given_normal A (A.leaf_subset_regular hx (inside i)) hn
          (orth (seq i) (inside i)) v).mpr perp)
    have mm:=om y (A.mem_leaf_self y) v tan
    rw [bv,inner_sub_left,sub_eq_zero] at mm
    have zy:z∈A.leaf y:=chart.symm ▸ ⟨zw,mm⟩
    rcases A.leaf_eq_or_disjoint x y with heq|dis
    · exact heq.symm ▸ A.mem_leaf_self y
    · exact (Set.disjoint_left.mp dis zx zy).elim
end
end TwoAxisHelicoid.Paper
