import TwoAxisHelicoid.PaperActualLeafIntrinsicTopology

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex
open scoped Topology

variable {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (regular:x∈L\S)

def BlowdownRegularAtlas.intrinsicPatchMap {y:E3}
    (P:ActualRegularLimitPatch s a l L y) (U:Set ℂ)
    (onLeaf:∀ w∈U,coordinateToEuclidean (P.position w)∈A.leaf x) :
    U→IntrinsicBlowdownLeaf A x := fun w=>⟨_,onLeaf w w.property⟩

theorem BlowdownRegularAtlas.intrinsicLeaf_patch_continuous {y:E3}
    (P:ActualRegularLimitPatch s a l L y) {U:Set ℂ} (ou:IsOpen U)
    (domain:U⊆ball 0 (1/4096:ℝ))
    (onLeaf:∀ w∈U,coordinateToEuclidean (P.position w)∈A.leaf x) :
    letI := A.intrinsicLeafTopology regular
    Continuous (A.intrinsicPatchMap P U onLeaf) := by
  let _ := A.intrinsicLeafTopology regular
  let f := A.intrinsicPatchMap P U onLeaf
  apply continuous_def.mpr
  intro O oo
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  let q := f w
  let Q := A.patches q.position (A.leaf_subset_regular regular q.mem_leaf)
  have good : ∀ᶠ v:ℂ in 𝓝 0,∃ p∈O,p.position=coordinateToEuclidean (Q.position v) := oo q hw
  obtain ⟨δ,dp,bd⟩ := Metric.mem_nhds_iff.mp good
  have ze : (0:ℂ)∈ball 0 (1/4096:ℝ) := mem_ball_self (by norm_num)
  have eq : P.position w=Q.position 0 := congrArg WithLp.ofLp Q.center.symm
  obtain ⟨V,W,ov,_,wv,_,_,wd,_,_,im⟩ := P.compatible A.positive Q (domain w.property) ze eq
    (ou.mem_nhds w.property) (ball_mem_nhds (0:ℂ) dp)
  apply Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds (ov.mem_nhds wv))
  intro u hu
  have has : P.position u∈Q.position '' W := im ▸ mem_image_of_mem P.position hu
  obtain ⟨b,bw,eb⟩ := has
  obtain ⟨p,po,coincides⟩ := bd (wd bw)
  have peq : p=f u := IntrinsicBlowdownLeaf.ext (coincides.trans (congrArg coordinateToEuclidean eb))
  change f u∈O
  rw [← peq]
  exact po

/-- The actual conformal parameter of a regular blowdown patch is an
open embedding into the leaf under the intrinsic topology. -/
theorem BlowdownRegularAtlas.intrinsicLeaf_openEmbedding_patch {y:E3}
    (P:ActualRegularLimitPatch s a l L y) {U:Set ℂ} (ou:IsOpen U)
    (domain:U⊆ball 0 (1/4096:ℝ)) (one:InjOn P.position U)
    (onLeaf:∀ w∈U,coordinateToEuclidean (P.position w)∈A.leaf x) :
    letI := A.intrinsicLeafTopology regular
    IsOpenEmbedding (A.intrinsicPatchMap P U onLeaf) := by
  let _ := A.intrinsicLeafTopology regular
  let f := A.intrinsicPatchMap P U onLeaf
  apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
  refine ⟨A.intrinsicLeaf_patch_continuous regular P ou domain onLeaf,?_,?_⟩
  · intro w b same
    exact Subtype.ext (one w.property b.property
      (congrArg (fun q:IntrinsicBlowdownLeaf A x=>WithLp.ofLp q.position) same))
  · intro V ov
    let T := Subtype.val '' V
    have ot : IsOpen T := ou.isOpenMap_subtype_val V ov
    have sub : T⊆U := by rintro _ ⟨v,_,rfl⟩;exact v.property
    have eq : f '' V = {q:IntrinsicBlowdownLeaf A x | q.position∈(fun u=>coordinateToEuclidean (P.position u)) '' T} := by
      ext q
      constructor
      · rintro ⟨v,hv,rfl⟩
        exact ⟨v,⟨v,hv,rfl⟩,rfl⟩
      · rintro ⟨w,⟨v,hv,rfl⟩,same⟩
        exact ⟨v,hv,IntrinsicBlowdownLeaf.ext same⟩
    rw [eq]
    exact A.intrinsicLeaf_open_patch regular P ot (sub.trans domain) (fun w hw=>onLeaf w (sub hw))

end TwoAxisHelicoid.Paper
