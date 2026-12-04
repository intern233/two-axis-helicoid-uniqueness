import TwoAxisHelicoid.PaperRawCommonSecondaryPlaneEvents
import TwoAxisHelicoid.PaperSingleFlatLeafPlaneExtension
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace ContDiff Manifold
theorem BlowdownRegularAtlas.geometrically_nonflat_of_nonhorizontal_leaf
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {P L:Set E3} (A:BlowdownRegularAtlas s a l P L)
    (finer:(l:Filter ℕ)≤atTop) (iso:P⊆{0})
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ j in atTop,∃p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ j in atTop,∀p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {n:E3} (un:‖n‖=1) (planes:∀y:E3,inner ℝ y n=0→y∉P→A.leaf y={z:E3|inner ℝ z n=0}\P)
    {x:E3} (xr:x∈L\P) (different:A.leaf x≠{z:E3|inner ℝ z n=inner ℝ x n}\P):
    ¬∃m:E3,‖m‖=1 ∧ ∀y∈A.leaf x,∀v∈A.tangentPlane y,inner ℝ (coordinateToEuclidean v) m=0:=by
  have count:P.Countable:=(countable_singleton (0:E3)).mono iso
  have fills(m:E3)(u:‖m‖=1)(o:∀y∈A.leaf x,∀v∈A.tangentPlane y,inner ℝ (coordinateToEuclidean v) m=0):
      A.leaf x={z:E3|inner ℝ z m=inner ℝ x m}\P:=raw_single_flat_leaf_fills_plane_of_preconnected finer A regular hits outside xr u o
        (isPathConnected_plane_sdiff_of_countable_slice u (count.mono inter_subset_left)).isConnected.isPreconnected
  rintro ⟨m,u,o⟩
  apply different
  apply fills n un
  intro y hy v vt
  by_contra cross
  obtain ⟨z,zn,zm,zh⟩:=affine_planes_meet_off_origin_of_transverse_direction 0 x m n (coordinateToEuclidean v) u (o y hy v vt) cross
  have safe:z∉P:=fun h=>zn (iso h)
  have zx:z∈A.leaf x:=by rw [fills m u o];exact ⟨zm,safe⟩
  have hz:inner ℝ z n=0:=by simpa only [inner_zero_left] using zh
  have sz:A.leaf x=A.leaf z:=by
    rcases A.leaf_eq_or_disjoint x z with eq|dis
    · exact eq
    · exact False.elim (disjoint_left.mp dis zx (A.mem_leaf_self z))
  have plane:A.leaf x={w:E3|inner ℝ w n=0}\P:=sz.trans (planes z hz safe)
  have hx:inner ℝ x n=0:=((Set.ext_iff.mp plane x).mp (A.mem_leaf_self x)).1
  exact different (by simpa only [hx] using plane)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.geometrically_nonflat_of_nonhorizontal_leaf
