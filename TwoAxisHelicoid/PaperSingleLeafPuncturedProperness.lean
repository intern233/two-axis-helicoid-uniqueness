import TwoAxisHelicoid.PaperSingleSheetLeafIsOpenInSupport
import TwoAxisHelicoid.PaperActualLeafChartedSpace

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff

/-- Single convergence at every point of a leaf identifies its intrinsic
topology with the topology induced by its actual position, even without
any a priori assumption on the other leaves of the lamination. -/
theorem BlowdownRegularAtlas.single_leaf_position_isEmbedding
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L \ S)
    (regular:∀ y∈L \ S,∃ V∈𝓝 y,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (single:∀ y∈A.leaf x,¬HasDoubleNormalSheets s N a l S L y):
    letI:=A.intrinsicLeafTopology reg
    IsEmbedding (IntrinsicBlowdownLeaf.position (A:=A) (x:=x)) := by
  let _:=A.intrinsicLeafTopology reg
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  refine ⟨isInducing_iff_nhds.mpr (fun p=>le_antisymm ((A.intrinsicLeaf_position_continuous reg).tendsto p).le_comap ?_),fun _ _ eq=>IntrinsicBlowdownLeaf.ext eq⟩
  intro U u
  obtain ⟨V,vu,ov,pv⟩:=mem_nhds_iff.mp u
  let P:=A.patches p.position (A.leaf_subset_regular reg p.mem_leaf)
  let D:={z:ℂ|∃ w∈V,w.position=coordinateToEuclidean (P.position z)}
  have d:D∈𝓝 0:=ov p pv
  have pts:=single_sheet_actual_patch_fills_nearby_support finer A (A.leaf_subset_regular reg p.mem_leaf)
    (regular _ (A.leaf_subset_regular reg p.mem_leaf)) hits N nc unit orth (single _ p.mem_leaf) P d
  apply Filter.mem_of_superset (Filter.preimage_mem_comap pts)
  intro q hq
  obtain ⟨z,hz,zq⟩:=hq (A.leaf_subset_regular reg q.mem_leaf).1
  obtain ⟨v,hv,ve⟩:=hz
  have eq:v=q:=IntrinsicBlowdownLeaf.ext (ve.trans zq)
  exact vu (eq ▸ hv)

/-- An intrinsically embedded leaf closed away from the puncture has
compact inverse images of every ordinary spatial radial shell. -/
theorem compact_radial_shell_of_punctured_closed_embedding {M:Type*} [TopologicalSpace M]
    {X:M→E3} (emb:IsEmbedding X) (noLimit:∀ z∈closure (range X),z≠0→z∈range X)
    (a:ℝ) (ap:0<a) (b:ℝ):IsCompact {q|a≤‖X q‖ ∧ ‖X q‖≤b}:=by
  apply emb.isCompact_iff.mpr
  have eq:X '' {q|a≤‖X q‖ ∧ ‖X q‖≤b}=
      closedBall (0:E3) b ∩ ({v:E3|a≤‖v‖} ∩ closure (range X)):=by
    ext z
    constructor
    · rintro ⟨q,⟨lo,hi⟩,rfl⟩
      exact ⟨by simpa only [mem_closedBall,dist_zero_right] using hi,lo,subset_closure (mem_range_self q)⟩
    · rintro ⟨ball,lo,cl⟩
      obtain ⟨q,eq⟩:=noLimit z cl (norm_pos_iff.mp (ap.trans_le lo))
      refine ⟨q,?_,eq⟩
      rw [←eq] at ball lo
      exact ⟨lo,by simpa only [mem_closedBall,dist_zero_right] using ball⟩
  rw [eq]
  exact (isCompact_closedBall _ _).inter_right ((isClosed_le continuous_const continuous_norm).inter isClosed_closure)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.single_leaf_position_isEmbedding
#print axioms TwoAxisHelicoid.Paper.compact_radial_shell_of_punctured_closed_embedding
