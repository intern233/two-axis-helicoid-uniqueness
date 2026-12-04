import TwoAxisHelicoid.PaperSingleSheetIsolatedRegularPlaque
import TwoAxisHelicoid.PaperCompactConnectedWindowIsolation
import TwoAxisHelicoid.PaperSingleLeafPuncturedProperness
import TwoAxisHelicoid.PaperLeafRadialCompleteAboutAnyPoint
import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.Embedding.CompactRetraction

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology Manifold
open scoped Topology ContDiff Manifold

/-- Compact pieces of a single blowdown leaf which is closed in a regular
window have a smooth ambient retraction. The very same neighborhood captures
every connected original-surface filling confined to that window and meeting
a neighborhood of the leaf. -/
theorem BlowdownRegularAtlas.single_leaf_retracts_compact_original_fillings
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (reg:x∈L\S)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ v∉L,∃ V∈𝓝 v,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (N:s.carrier→E3) (nc:Continuous N) (unit:∀ q,‖N q‖=1)
    (orth:∀ q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    (single:∀ y∈A.leaf x,¬HasDoubleNormalSheets s N a l S L y)
    (K:Set E3) (ck:IsCompact K) (closedHere:K∩closure (A.leaf x)⊆A.leaf x) :
    letI:=A.intrinsicLeafTopology reg
    letI:=A.intrinsicLeafChartedSpace reg
    let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
    ∃ (r:E3→IntrinsicBlowdownLeaf A x) (O U:Set E3),
      IsOpen O ∧ IsOpen U ∧ K∩A.leaf x⊆U ∧ U⊆O ∧
      ContMDiffOn 𝓘(ℝ,E3) 𝓘(ℝ,ℂ) ∞ r O ∧ (∀ p,X p∈O → r (X p)=p) ∧
      ∀ᶠ j in atTop,∀ H:Set E3,IsPreconnected H → H⊆K →
        H⊆range (fun p:s.carrier=>a j • coordinateToEuclidean (s.position p)) → (H∩U).Nonempty → H⊆O := by
  let _:=A.intrinsicLeafTopology reg
  let _:=A.intrinsicLeafChartedSpace reg
  let _:=A.intrinsicLeaf_isManifold reg
  let _:Nonempty (IntrinsicBlowdownLeaf A x):=⟨⟨x,A.mem_leaf_self x⟩⟩
  let X:=IntrinsicBlowdownLeaf.position (A:=A) (x:=x)
  have emb:=A.single_leaf_position_isEmbedding finer reg (fun y hy=>regular y hy.2) hits N nc unit orth single
  have image:X '' (X ⁻¹' K)=K∩closure (A.leaf x):=by
    ext z
    constructor
    · rintro ⟨p,h,rfl⟩
      exact ⟨h,subset_closure p.mem_leaf⟩
    · intro h
      exact ⟨⟨z,closedHere h⟩,h.1,rfl⟩
  have core:IsCompact (X ⁻¹' K):=emb.isCompact_iff.mpr (image ▸ ck.inter_right isClosed_closure)
  obtain ⟨sx,im⟩:=A.intrinsicLeaf_position_immersion reg
  obtain ⟨r,O,op,includes,sr,fix⟩:=DifferentialGeometry.Geometry.exists_smooth_neighborhood_retraction_of_isCompact sx emb im core
  let C:=K∩closure (A.leaf x)
  let D:=closure ((K∩L)\A.leaf x)
  have sep:Disjoint C D:=Set.disjoint_left.mpr (by
    intro y cy dy
    have yl:=closedHere cy
    have ry:=A.leaf_subset_regular reg yl
    obtain ⟨Q,d,ρ,_,_,rp,localHit,onLeaf,_⟩:=raw_no_double_sheets_isolates_one_compact_regular_plaque finer A ry
      (regular y ry.2) hits outside N nc unit orth (single y yl)
    have same:A.leaf x=A.leaf y:=(A.leaf_eq_or_disjoint x y).resolve_right
      (Set.not_disjoint_iff.mpr ⟨y,yl,A.mem_leaf_self y⟩)
    obtain ⟨w,hw,bad⟩:=mem_closure_iff.mp dy (ball y ρ) isOpen_ball (mem_ball_self rp)
    exact bad.2 (same ▸ onLeaf (localHit ⟨bad.1.2,hw⟩)))
  have union:K∩L⊆C∪D:=fun z h=>by
    by_cases zl:z∈A.leaf x
    · exact Or.inl ⟨h.1,subset_closure zl⟩
    · exact Or.inr (subset_closure ⟨h,zl⟩)
  have contained:C⊆O:=by
    change K∩closure (A.leaf x)⊆O
    rw [← image]
    exact includes
  obtain ⟨U,uo,ku,small,all⟩:=captured_connected_pieces_in_compact_window ck
    (ck.isClosed.inter isClosed_closure) isClosed_closure union sep op contained
    (fun j (p:s.carrier)=>a j • coordinateToEuclidean (s.position p)) outside
  exact ⟨r,O,U,op,uo,(fun v hv=>ku ⟨hv.1,subset_closure hv.2⟩),small,sr,fix,all⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.single_leaf_retracts_compact_original_fillings
