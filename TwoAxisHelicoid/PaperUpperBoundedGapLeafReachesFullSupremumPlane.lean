import TwoAxisHelicoid.PaperBoundedLeafHasActualBoundaryAboveEveryLowerCut
import TwoAxisHelicoid.PaperRegularSupportingContactAlsoAtCentralOrigin
import TwoAxisHelicoid.PaperConnectedPhysicalHeightGap

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Every upper-bounded varying gap leaf has a genuine top concentration
plane. This is a spatial boundary at its supremum even for a leaf with
heights unbounded below. -/
theorem raw_upper_bounded_physical_gap_leaf_reaches_its_whole_supremum_plane
    (s:PaperSurface) (a:ℕ→ℝ) (shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V) 

    {x n:E3} (xr:x∈L \ S) (unit:‖n‖=1) {J:Set ℝ} (closed:IsClosed J)
    (slices:∀t∈J,(S ∩ {y:E3|inner ℝ n y=t}).Countable)
    (gap:∀y:E3,inner ℝ n y∉J → y∉S ∧ y∉areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ))
    (avoids:∀y∈A.leaf x,inner ℝ n y∉J)
    (varies:∃y∈A.leaf x,inner ℝ n y ≠ inner ℝ n x)
    (emb:letI:=A.intrinsicLeafTopology xr
         IsEmbedding (IntrinsicBlowdownLeaf.position (A:=A) (x:=x)))
    {B:ℝ} (bound:∀y∈A.leaf x,inner ℝ n y≤B) :
    ∃ t∈J, t ≤ B ∧ (∀ y∈A.leaf x, inner ℝ n y<t) ∧
      {z:E3 | inner ℝ n z = t} ⊆ closure (A.leaf x) ∧
      Ioo (inner ℝ n x) t ⊆ (inner ℝ n) '' A.leaf x := by
  let h:=inner ℝ n
  change ∀ y∈A.leaf x,h y∉J at avoids
  change ∀ y:E3,h y∉J → _ at gap
  have ch : Continuous h := (innerSL ℝ n).continuous
  have xx := A.mem_leaf_self x
  have base : h x ∈ Jᶜ := avoids x xx
  obtain ⟨r,rp,nb⟩:=Metric.mem_nhds_iff.mp (closed.isOpen_compl.mem_nhds base)
  let δ:=h x-r/2
  have small:δ<h x:=by dsimp [δ];linarith
  have flip(y:E3):inner ℝ y n = h y:=real_inner_comm _ _
  obtain ⟨p,pc,ext,lower⟩:=A.bounded_varying_leaf_has_exterior_boundary_above_each_cut xr unit
    (δ:=δ) (B:=B) (flip x ▸ small) (fun y hy=>flip y ▸ bound y hy)
    (by simpa only [flip] using! varies) emb
  have pj:h p∈J:=by
    by_contra no
    obtain ⟨off,nm⟩:=gap p no
    exact ext (A.closure_of_regular_leaf_outside_concentration finer regular hits outside xr pc off nm)
  rw [flip] at lower
  have xp:h x < h p:=by
    by_contra! le
    apply nb (a:=h p) _ pj
    rw [mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr le)]
    dsimp [δ] at lower
    linarith
  have conn:=(A.leaf_isConnected x).isPreconnected
  have below : ∀ y∈A.leaf x, h y<h p := by
    rcases continuous_connected_set_avoiding_height_lies_on_one_side (t:=h p) conn ch xx
      (fun y hy e=>avoids y hy (e.symm ▸ pj)) with ab|bl
    · exact False.elim ((ab x xx).asymm xp)
    · exact bl
  have intermediate : Ioo (h x) (h p) ⊆ h '' A.leaf x := by
    simpa only [min_eq_left xp.le,max_eq_right xp.le] using
      continuous_connected_set_hits_all_heights_up_to_spatial_boundary conn ch xx pc
  have upper : closure (A.leaf x) ⊆ {y:E3|h y≤B} := closure_minimal bound (isClosed_le ch continuous_const)
  refine ⟨h p,pj,upper pc,below,?_,intermediate⟩
  have flipN(y:E3):inner ℝ (-n) y = -h y:=inner_neg_left ..
  have all := raw_regular_slab_contact_spreads_over_entire_lower_plane s a shrinks finer A blowup regular hits outside
    (n:=-n) xr (by simpa using unit) (t:=-h p)
    (by intro y hy;rw [flipN];exact neg_lt_neg (below y hy))
    (by simpa only [flipN,neg_inj] using! slices _ pj) ⟨p,pc,flipN p⟩ (by
      intro y yl yx
      rw [flipN] at yl
      rw [flipN,flipN] at yx
      obtain ⟨w,wl,we⟩:=intermediate ⟨neg_lt_neg_iff.mp yx,neg_lt_neg_iff.mp yl⟩
      exact gap y (we ▸ avoids w wl))
  simpa only [flipN,neg_inj] using all

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_upper_bounded_physical_gap_leaf_reaches_its_whole_supremum_plane
