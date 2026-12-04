import TwoAxisHelicoid.PaperFilledLeafPunctures
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Topology Manifold InnerProductSpace Metric
open scoped Topology ContDiff Manifold

def IntrinsicBlowdownLeaf.toRemovable {s : PaperSurface} {a : ℕ→ℝ} {l : Ultrafilter ℕ}
    {S L : Set E3} {A : BlowdownRegularAtlas s a l S L} {x:E3} (p:IntrinsicBlowdownLeaf A x) :
    RemovableLeafPoint (A.leaf x) S := ⟨p.position,Or.inl p.mem_leaf⟩

/-- The original intrinsic leaf embeds openly in the filled one. The
two topologies agree on the regular set even when other sheets
accumulate near it in the ambient Euclidean topology. -/
theorem BlowdownRegularAtlas.regularLeaf_openEmbedding_in_removableLeaf
    {s : PaperSurface} {a : ℕ→ℝ} {l : Ultrafilter ℕ} (finer : (l:Filter ℕ)≤atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {x:E3} (xr:x∈L \ S) :
    letI := A.intrinsicLeafTopology xr
    letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
    IsOpenEmbedding (IntrinsicBlowdownLeaf.toRemovable (A:=A) (x:=x)) := by
  let _ := A.intrinsicLeafTopology xr
  let C := A.removableLeafChartCore finer regular xr
  let _ := C.toTopologicalSpace
  let i := IntrinsicBlowdownLeaf.toRemovable (A:=A) (x:=x)
  let F := @RemovableLeafPoint.cartesian (A.leaf x) S
  have injF : Injective F := fun p q h => RemovableLeafPoint.ext (congrArg coordinateToEuclidean h)
  have push (p : IntrinsicBlowdownLeaf A x) : Filter.map i (𝓝 p)=𝓝 (i p) := by
    apply Filter.map_injective injF
    rw [Filter.map_map]
    let Q := A.patches p.position (A.leaf_subset_regular xr p.mem_leaf)
    obtain ⟨k,r,rp,rs,kin,k0,_,model⟩ := A.intrinsicLeaf_chart_at xr p
    have inv : Filter.map k.symm (𝓝 0)=𝓝 p := k0 ▸ k.symm_map_nhds_eq kin
    have oldG : Filter.map (F ∘ i) (𝓝 p)=Filter.map Q.position (𝓝 0) := by
      rw [←inv,Filter.map_map]
      apply Filter.map_congr
      filter_upwards [ball_mem_nhds (0:ℂ) rp] with z hz
      exact congrArg WithLp.ofLp (model z hz)
    obtain ⟨P,center⟩ := A.removableLeaf_has_chart xr (i p)
    let e := C.openPartialHomeomorph P.toPartialEquiv (show P.toPartialEquiv∈C.atlas from ⟨P,rfl⟩)
    have ep : e.symm P.center=i p := RemovableLeafPoint.ext ((P.point_position P.center_mem).trans center)
    have inv' : Filter.map e.symm (𝓝 P.center)=𝓝 (i p) := ep ▸ e.symm.map_nhds_eq P.center_mem
    have newG : Filter.map F (𝓝 (i p))=Filter.map P.X (𝓝 P.center) := by
      rw [← inv',Filter.map_map]
      apply Filter.map_congr
      filter_upwards [P.isOpen_domain.mem_nhds P.center_mem] with z hz
      exact congrArg WithLp.ofLp (P.point_position hz)
    have zero : (0:ℂ)∈ball 0 (1/4096:ℝ) := mem_ball_self (by norm_num)
    obtain ⟨r',rp',_,_,inside⟩ := A.leaf_contains_patch_nbhd xr p.mem_leaf Q
    have qg : ∀ᶠ z in 𝓝 (0:ℂ),(∀ j,HarmonicAt (fun t=>Q.position t j) z) ∧ ConformalCoordinateDerivatives Q.position z := by
      filter_upwards [isOpen_ball.mem_nhds zero] with z hz
      exact ⟨fun j=>(Q.harmonic z hz).comp_CLM (ContinuousLinearMap.proj j),Q.conformal z hz⟩
    have pg : ∀ᶠ z in 𝓝 P.center,(∀ j,HarmonicAt (fun t=>P.X t j) z) ∧ ConformalCoordinateDerivatives P.X z := by
      filter_upwards [P.isOpen_domain.mem_nhds P.center_mem] with z hz
      exact ⟨(P.regular z hz).1,(P.regular z hz).2.1⟩
    have qleaf : ∀ᶠ z in 𝓝 (0:ℂ),z≠0 → coordinateToEuclidean (Q.position z)∈A.leaf x := by
      filter_upwards [ball_mem_nhds (0:ℂ) rp'] with z hz
      exact fun _ => (inside z hz).1
    obtain ⟨_,one,two⟩ := raw_punctured_harmonic_minimal_disks_have_unique_germ finer A regular xr xr
      Q.position P.X Q.center center qg pg (Q.regular 0 zero) (P.regular P.center P.center_mem).2.2 qleaf
      (P.punctured_at P.center_mem)
    rw [oldG,newG]
    apply le_antisymm
    · intro V hV
      exact (one (P.X ⁻¹' V) hV).mono (fun _ ⟨b,hb,eq⟩ => eq ▸ hb)
    · intro V hV
      exact (two (Q.position ⁻¹' V) hV).mono (fun _ ⟨b,hb,eq⟩ => eq ▸ hb)
  apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
  exact ⟨continuous_iff_continuousAt.mpr (fun p=>(push p).le),
    fun _ _ h=>IntrinsicBlowdownLeaf.ext (congrArg RemovableLeafPoint.position h),
    isOpenMap_iff_nhds_le.mpr (fun p=>(push p).ge)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.regularLeaf_openEmbedding_in_removableLeaf
