import TwoAxisHelicoid.PaperRegularSupportingContactAlsoAtCentralOrigin
import TwoAxisHelicoid.PaperBoundedVaryingLeafReachesBothSidesOfOpenSlab

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- In a finite physical gap the full closure of a varying embedded leaf
consists of the leaf together with both bounding planes. -/
theorem raw_varying_leaf_closure_in_finite_regular_slab
    (s:PaperSurface) (a:ℕ→ℝ) (shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V) 

    {x n:E3} (xr:x∈L \ S) (unit:‖n‖=1) {lo hi:ℝ}
    (bounds:∀y∈A.leaf x, inner ℝ n y∈Ioo lo hi)
    (varies:∃y∈A.leaf x,inner ℝ n y ≠ inner ℝ n x)
    (slices:(S ∩ {y:E3|inner ℝ n y=lo}).Countable ∧ (S ∩ {y:E3|inner ℝ n y=hi}).Countable)
    (gap:∀y:E3,inner ℝ n y∈Ioo lo hi → y∉S ∧ y∉areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ))
    (emb:letI:=A.intrinsicLeafTopology xr
         IsEmbedding (IntrinsicBlowdownLeaf.position (A:=A) (x:=x))) :
    closure (A.leaf x) = A.leaf x ∪ {y:E3|inner ℝ n y=lo} ∪ {y:E3|inner ℝ n y=hi} := by
  have closedIn (y:E3) (cl:y∈closure (A.leaf x)) (h:inner ℝ n y∈Ioo lo hi) : y∈A.leaf x := by
    obtain ⟨off,noMass⟩:=gap y h
    exact A.closure_of_regular_leaf_outside_concentration finer regular hits outside xr cl off noMass
  have normal (v:E3):inner ℝ v n = inner ℝ n v:=real_inner_comm _ _
  have negNormal (v:E3):inner ℝ v (-n) = -inner ℝ n v:=by rw [inner_neg_right,normal]
  have up := A.bounded_varying_leaf_accumulates_on_upper_slab_boundary xr unit (lo:=lo) (hi:=hi)
    (fun y hy=>by simpa only [normal] using! bounds y hy)
    (by simpa only [normal] using! varies)
    (fun y cy low high=>closedIn y cy ⟨normal y ▸ low,normal y ▸ high⟩) emb
  have down := A.bounded_varying_leaf_accumulates_on_upper_slab_boundary (m:=-n) xr (by simpa using unit) (lo:=-hi) (hi:=-lo)
    (by intro y hy;rw [negNormal];exact ⟨neg_lt_neg (bounds y hy).2,neg_lt_neg (bounds y hy).1⟩)
    (by obtain ⟨y,hy,neq⟩:=varies; refine ⟨y,hy,?_⟩; simpa only [negNormal,ne_eq,neg_inj] using! neq)
    (by intro y cy low high;rw [negNormal] at low high;exact closedIn y cy ⟨neg_lt_neg_iff.mp high,neg_lt_neg_iff.mp low⟩) emb
  obtain ⟨b,bc,bh⟩:=up
  obtain ⟨d,dc,dh⟩:=down
  rw [normal] at bh
  rw [negNormal,neg_inj] at dh
  have lowPlane:=raw_regular_slab_contact_spreads_over_entire_lower_plane s a shrinks finer A blowup regular hits outside xr unit
    (fun y hy=>(bounds y hy).1) slices.1 ⟨d,dc,dh⟩
    (fun y yl yx=>gap y ⟨yl,yx.trans (bounds x (A.mem_leaf_self x)).2⟩)
  have reflected (y:E3):inner ℝ (-n) y = -inner ℝ n y:=inner_neg_left ..
  have highPlane:=raw_regular_slab_contact_spreads_over_entire_lower_plane s a shrinks finer A blowup regular hits outside (n:=-n) xr
    (by simpa using unit) (t:=-hi)
    (by intro y hy;rw [reflected];exact neg_lt_neg (bounds y hy).2)
    (by simpa only [reflected,neg_inj] using! slices.2)
    ⟨b,bc,by rw [reflected,bh]⟩
    (by intro y yl yx;rw [reflected] at yl;rw [reflected,reflected] at yx
        exact gap y ⟨(bounds x (A.mem_leaf_self x)).1.trans (neg_lt_neg_iff.mp yx),neg_lt_neg_iff.mp yl⟩)
  have within : closure (A.leaf x) ⊆ {y:E3|inner ℝ n y∈Icc lo hi} :=
    closure_minimal (fun y hy=>⟨(bounds y hy).1.le,(bounds y hy).2.le⟩) (isClosed_Icc.preimage (innerSL ℝ n).continuous)
  apply Subset.antisymm _ (union_subset (union_subset subset_closure lowPlane) ?_)
  · intro y cy
    rcases (within cy).1.eq_or_lt with e|yl
    · exact Or.inl (Or.inr e.symm)
    rcases (within cy).2.eq_or_lt with e|yh
    · exact Or.inr e
    exact Or.inl (Or.inl (closedIn y cy ⟨yl,yh⟩))
  · intro y yh
    exact highPlane (by change inner ℝ (-n) y = -hi;rw [reflected,show inner ℝ n y=hi from yh])

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_varying_leaf_closure_in_finite_regular_slab
