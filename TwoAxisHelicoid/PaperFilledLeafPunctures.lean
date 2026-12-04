import TwoAxisHelicoid.PaperRawRemovableLeafMetric
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Manifold
open scoped Topology ContDiff Manifold

variable {s : PaperSurface} {a : ℕ→ℝ} {l : Ultrafilter ℕ} (finer : (l:Filter ℕ)≤atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {x:E3} (xr:x∈L \ S)

/-- On the actual filled leaf the adjoined points form a closed discrete set,
every intrinsic compact set meets only finitely many of them, and the original
regular leaf is dense. The ambient singular set need not be discrete. -/
theorem BlowdownRegularAtlas.removableLeaf_punctures_closed_discrete :
    let C := A.removableLeafChartCore finer regular xr
    letI := C.toTopologicalSpace
    let T := {q:RemovableLeafPoint (A.leaf x) S | q.position ∈ S}
    IsClosed T ∧ IsDiscrete T ∧ (∀ K, IsCompact K → (K ∩ T).Finite) ∧ Dense Tᶜ := by
  let C := A.removableLeafChartCore finer regular xr
  let _ := C.toTopologicalSpace
  let _ := C.toChartedSpace
  let T := {q:RemovableLeafPoint (A.leaf x) S | q.position ∈ S}
  have closed : IsClosed T := A.closedS.preimage (A.removableLeaf_position_immersion finer regular xr).1.continuous
  have dis : IsDiscrete T := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro p hp
    obtain ⟨P,center⟩ := A.removableLeaf_has_chart xr p
    have he : P.toPartialEquiv∈C.atlas := ⟨P,rfl⟩
    refine ⟨P.toPartialEquiv.source,C.open_source' he,?_⟩
    ext q
    constructor
    · rintro ⟨⟨w,hw,eq⟩,hqs⟩
      by_cases wc:w=P.center
      · exact RemovableLeafPoint.ext (eq.symm.trans (wc ▸ center))
      · exact False.elim ((A.leaf_subset_regular xr (P.punctured w hw wc)).2 (eq.symm ▸ hqs))
    · rintro rfl
      exact ⟨⟨P.center,P.center_mem,center⟩,hp⟩
  refine ⟨closed,dis,fun K hK=>(hK.inter_right closed).finite (dis.mono inter_subset_right),?_⟩
  intro p
  apply mem_closure_iff_nhds.mpr
  intro O onh
  obtain ⟨P,center⟩ := A.removableLeaf_has_chart xr p
  let e := C.openPartialHomeomorph P.toPartialEquiv (show P.toPartialEquiv∈C.atlas from ⟨P,rfl⟩)
  have ep : e.symm P.center=p := RemovableLeafPoint.ext ((P.point_position P.center_mem).trans center)
  have cn : ContinuousAt e.symm P.center := e.symm.continuousAt P.center_mem
  have near : ∀ᶠ w in 𝓝 P.center,e.symm w ∈ O := cn.eventually (ep.symm ▸ onh)
  obtain ⟨w,nw,ho,hd⟩ := ((show ∀ᶠ w in 𝓝[≠] P.center,w≠P.center from self_mem_nhdsWithin).and
    (show ∀ᶠ w in 𝓝[≠] P.center,e.symm w ∈ O ∧ w∈P.domain from nhdsWithin_le_nhds
      (near.and (P.isOpen_domain.mem_nhds P.center_mem)))).exists
  refine ⟨e.symm w,ho,?_⟩
  change (P.point w).position ∉ S
  rw [P.point_position hd]
  exact (A.leaf_subset_regular xr (P.punctured w hd nw)).2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.removableLeaf_punctures_closed_discrete
