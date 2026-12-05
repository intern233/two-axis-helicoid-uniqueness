import TwoAxisHelicoid.PaperIntrinsicSecondaryLeavesOfActualTranslatedOriginalDisksArePathConnectedHausdorffSmoothSurfacesWithGenuineRegularHarmonicConformalCharts
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology
theorem SecondaryRegularPatch.normalizing_its_parameter_does_not_change_the_spatial_germ
    {s:PaperSurface}{c:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{L:Set E3}{x:E3}
    (P:SecondaryRegularPatch s c b l L x):
    Filter.map (coordinateToEuclidean ∘ P.position) (𝓝 (0:ℂ))=
      Filter.map (coordinateToEuclidean ∘ P.disk.position) (𝓝 (0:ℂ)):=by
  change Filter.map ((coordinateToEuclidean ∘ P.disk.position) ∘ P.reparam.toHomeomorph) (𝓝 (0:ℂ))=_
  rw [←Filter.map_map,P.reparam.toHomeomorph.map_nhds_eq]
  change Filter.map _ (𝓝 (P.reparam 0))=_
  rw [map_zero]
/-- When the entire spatial trace has a single actual disk germ at each
point of a region, a leaf contained in the region has the subspace topology
and is closed and proper there. All topology on the domain is intrinsic. -/
theorem SecondaryBlowdownAtlas.each_leaf_contained_in_a_single_germ_region_is_an_intrinsically_closed_embedding_proper_over_that_region
    {s:PaperSurface}{c:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{S L U:Set E3}
    (A:SecondaryBlowdownAtlas s c b l S L){x:E3}(reg:x∈L\S)
    (inside:A.leaf x⊆U)(no:∀y∈L, y∈U → y∉S)
    (single:∀y:E3,∀yr:y∈L\S,y∈U → 𝓝[L] y=Filter.map (coordinateToEuclidean ∘ (A.patches y yr).position) (𝓝 (0:ℂ))):
    letI:=A.intrinsicLeafTopology reg
    let X:=IntrinsicSecondaryLeaf.position (A:=A) (x:=x)
    let f:=U.codRestrict X (fun p=>inside p.mem_leaf)
    closure (A.leaf x)∩U=A.leaf x ∧ IsEmbedding X ∧ IsClosedEmbedding f ∧ IsProperMap f:=by
  let _:=A.intrinsicLeafTopology reg
  let X:=IntrinsicSecondaryLeaf.position (A:=A) (x:=x)
  let f:=U.codRestrict X (fun p=>inside p.mem_leaf)
  have onTrace:A.leaf x⊆L:=fun _ hy=>(A.leaf_subset_regular reg hy).1
  have cl:closure (A.leaf x)∩U=A.leaf x:=by
    refine Set.Subset.antisymm ?_ (fun _ hy=>⟨subset_closure hy,inside hy⟩)
    intro y hy
    have yl:=closure_minimal onTrace A.closedL hy.1
    have yr:y∈L\S:=⟨yl,no y yl hy.2⟩
    let P:=A.patches y yr
    obtain ⟨r,rp,_,_,part⟩:=A.leaf_contains_patch_nbhd yr (A.mem_leaf_self y) P
    have near:A.leaf y∈𝓝[L] y:=by
      rw [single y yr hy.2]
      change ∀ᶠ z:ℂ in 𝓝 0,coordinateToEuclidean (P.position z)∈A.leaf y
      filter_upwards [Metric.ball_mem_nhds (0:ℂ) rp] with z iz
      exact (part z iz).1
    obtain ⟨d,dp,sub⟩:=Metric.mem_nhdsWithin_iff.mp near
    obtain ⟨p,px,pd⟩:=Metric.mem_closure_iff.mp hy.1 d dp
    have py:p∈A.leaf y:=sub ⟨mem_ball'.mpr pd,onTrace px⟩
    exact Relation.EqvGen.trans x p y px (Relation.EqvGen.symm y p py)
  have emb:IsEmbedding X:=by
    refine ⟨isInducing_iff_nhds.mpr (fun p=>le_antisymm ((A.intrinsicLeaf_position_continuous reg).tendsto p).le_comap ?_),fun _ _ eq=>IntrinsicSecondaryLeaf.ext eq⟩
    intro W wn
    obtain ⟨V,sub,ov,pv⟩:=mem_nhds_iff.mp wn
    let yr:=A.leaf_subset_regular reg p.mem_leaf
    let P:=A.patches p.position yr
    have vnear:X '' V∈𝓝[L] p.position:=by
      rw [single p.position yr (inside p.mem_leaf)]
      exact ov p pv
    obtain ⟨r,rp,covered⟩:=Metric.mem_nhdsWithin_iff.mp vnear
    apply Filter.mem_of_superset (Filter.preimage_mem_comap (Metric.ball_mem_nhds p.position rp))
    intro q hq
    obtain ⟨u,uv,eq⟩:=covered ⟨hq,onTrace q.mem_leaf⟩
    exact (show u=q from IntrinsicSecondaryLeaf.ext eq) ▸ sub uv
  have im:range f=Subtype.val ⁻¹' closure (A.leaf x):=by
    ext y
    constructor
    · rintro ⟨p,rfl⟩
      exact subset_closure p.mem_leaf
    · intro yc
      have yl:(y:E3)∈A.leaf x:=cl ▸ (show (y:E3)∈closure (A.leaf x)∩U from ⟨yc,y.property⟩)
      exact ⟨⟨y,yl⟩,Subtype.ext rfl⟩
  have ce:IsClosedEmbedding f:=⟨emb.codRestrict U _,im ▸ isClosed_closure.preimage continuous_subtype_val⟩
  exact ⟨cl,emb,ce,ce.isProperMap⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SecondaryBlowdownAtlas.each_leaf_contained_in_a_single_germ_region_is_an_intrinsically_closed_embedding_proper_over_that_region
