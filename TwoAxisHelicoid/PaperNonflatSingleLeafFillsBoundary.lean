import TwoAxisHelicoid.PaperOneSidedLeafPlaneAccumulation
import TwoAxisHelicoid.PaperSingleHalfspaceNonzeroAccumulation
import Mathlib.Topology.Algebra.Module.Cardinality

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

private theorem closure_of_punctured_supporting_plane (n:E3) (unit:‖n‖=1) {S:Set E3}
    (count:(S ∩ {y:E3|inner ℝ y n=0}).Countable):
    closure ({y:E3|inner ℝ y n=0} \ S)={y:E3|inner ℝ y n=0} := by
  let K:=normalReferencePlane n
  let :Nontrivial K:=Module.nontrivial_of_finrank_pos (R:=ℝ) (by rw [show Module.finrank ℝ K=2 from normalReferencePlane_finrank unit];decide)
  have c0:((Subtype.val:K→E3) ⁻¹' (S ∩ {y:E3|inner ℝ y n=0})).Countable:=count.preimage Subtype.val_injective
  have bad:((Subtype.val:K→E3) ⁻¹' S).Countable:=c0.mono (by
    intro v hv
    exact ⟨hv,(normalReferencePlane_mem n _).mp v.property⟩)
  have dense:=bad.dense_compl ℝ
  apply Set.Subset.antisymm
  · exact closure_minimal sdiff_subset (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
  · intro y hy
    let u:K:=⟨y,(normalReferencePlane_mem n y).mpr hy⟩
    apply Metric.mem_closure_iff.mpr
    intro ε ep
    obtain ⟨v,vs,dist⟩:=Metric.mem_closure_iff.mp (dense u) ε ep
    exact ⟨v,⟨(normalReferencePlane_mem n _).mp v.property,vs⟩,dist⟩

/-- In the isolated-origin branch, a nonflat one-sheet leaf closed in its
open halfspace accumulates onto every point of the bounding plane. -/
theorem BlowdownRegularAtlas.nonflat_single_halfspace_leaf_accumulates_on_whole_plane
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) (isolated:S⊆{0}) {x:E3} (reg:x∈L\S)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ v∉L,∃ V∈𝓝 v,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (single:∀ y∈A.leaf x,¬HasDoubleNormalSheets s N a l S L y)
    (n:E3) (un:‖n‖=1) (pos:∀ y∈A.leaf x,0<⟪y,n⟫_ℝ)
    (closedInside:∀ y∈closure (A.leaf x),0<⟪y,n⟫_ℝ→y∈A.leaf x)
    (curved:¬∃ m:E3,‖m‖=1 ∧ ∀ z∈A.leaf x,∀ v∈A.tangentPlane z,⟪coordinateToEuclidean v,m⟫_ℝ=0):
    {v:E3|⟪v,n⟫_ℝ=0} ⊆ closure (A.leaf x) := by
  have away:(0:E3)∉A.leaf x:=fun hz=>by simpa using pos 0 hz
  obtain ⟨y,cy,nz,absent⟩:=A.nonflat_single_halfspace_leaf_has_nonzero_accumulation finer reg (fun y hy=>regular y hy.2)
    hits N nc unit orth single n un away (fun v hv=>(pos v hv).le) curved
  have nh:0≤⟪y,n⟫_ℝ:=closure_minimal (t:={v:E3|0≤⟪v,n⟫_ℝ}) (fun v hv=>(pos v hv).le)
    (isClosed_le continuous_const (continuous_id.inner continuous_const)) cy
  have height:⟪y,n⟫_ℝ=0:=le_antisymm (not_lt.mp (fun h=>absent (closedInside y cy h))) nh
  have sc:S.Countable:=(countable_singleton (0:E3)).mono isolated
  have all:=A.one_sided_leaf_closure_contains_supporting_plane finer regular hits outside reg un (fun v hv=>(pos v hv).le)
    (sc.mono inter_subset_right) ⟨y,cy,(fun h=>nz (isolated h)),height⟩
  have extension:=closure_minimal all isClosed_closure
  rwa [closure_of_punctured_supporting_plane n un (sc.mono inter_subset_left)] at extension
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.nonflat_single_halfspace_leaf_accumulates_on_whole_plane
