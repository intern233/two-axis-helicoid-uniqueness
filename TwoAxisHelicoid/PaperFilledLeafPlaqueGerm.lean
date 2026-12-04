import TwoAxisHelicoid.PaperFilledLeafGraphContact

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff
variable {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}

theorem RawSingularCenteredGraph.heightGap_on_plaque {A:BlowdownRegularAtlas s a l S L}
    {o:E3} {r:ℝ} (P:RawSingularCenteredGraph A o r) (v:ℂ) : P.heightGap (coordinateToEuclidean (P.position v))=0 := by
  have loc:P.localCoordinates (coordinateToEuclidean (P.position v))=euclideanGraph P.height v:=by
    change P.frame.symm ((P.frame (euclideanGraph P.height v)+WithLp.ofLp o)-WithLp.ofLp o)=_
    rw [add_sub_cancel_right,P.frame.symm_apply_apply]
  have base:P.basePoint (coordinateToEuclidean (P.position v))=v:=by
    exact Complex.ext (congrFun loc 0) (congrFun loc 1)
  rw [RawSingularCenteredGraph.heightGap,base,loc]
  simp [euclideanGraph]

/-- At a filled point the entire intrinsic position germ is exactly
the position germ of any actual raw minimal plaque through the point. -/
theorem BlowdownRegularAtlas.filled_leaf_position_germ_of_minimal_patch
    (finer:(l:Filter ℕ)≤atTop) (A:BlowdownRegularAtlas s a l S L)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {x:E3} (reg:x∈L \ S) (q:RemovableLeafPoint (A.leaf x) S)
    {U:Set ℂ} (Z:RawLeafMinimalPatch A U) (op:IsOpen U) {v:ℂ} (hv:v∈U)
    (meet:coordinateToEuclidean (Z.toFun v)=q.position) :
    letI:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
    Filter.map RemovableLeafPoint.position (𝓝 q)=Filter.map (coordinateToEuclidean ∘ Z.toFun) (𝓝 v) := by
  let C:=A.removableLeafChartCore finer regular reg
  let _:=C.toTopologicalSpace
  obtain ⟨P,ce⟩:=A.removableLeaf_has_chart reg q
  let e:=C.openPartialHomeomorph P.toPartialEquiv (show P.toPartialEquiv∈C.atlas from ⟨P,rfl⟩)
  have germ:Filter.map Z.toFun (𝓝 v)=Filter.map P.X (𝓝 P.center):=
    (raw_punctured_regular_minimal_disks_have_unique_physical_germ finer A regular Z.leafPoint_mem reg
      Z.toFun P.X meet ce (Z.smoothAt v hv) (P.analyticAt P.center_mem).contDiffAt
      (Z.immersive v hv) (P.regular _ P.center_mem).2.2
      (Filter.eventually_of_mem (op.mem_nhds hv) (fun w hw=>Z.minimal w hw))
      (Filter.eventually_of_mem (P.isOpen_domain.mem_nhds P.center_mem) (fun _ hw=>P.mean_curvature_zero hw))
      (Z.punctured_at op hv) (P.punctured_at P.center_mem)).2
  have eq:e.symm P.center=q:=RemovableLeafPoint.ext ((P.point_position P.center_mem).trans ce)
  have maps:Filter.map e.symm (𝓝 P.center)=𝓝 q:=by
    rw [←eq]
    exact e.symm.map_nhds_eq P.center_mem
  have pushed:=congrArg (Filter.map coordinateToEuclidean) germ
  rw [Filter.map_map,Filter.map_map] at pushed
  rw [pushed,←maps,Filter.map_map]
  apply Filter.map_congr
  filter_upwards [P.isOpen_domain.mem_nhds P.center_mem] with w hw
  exact P.point_position hw

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RawSingularCenteredGraph.heightGap_on_plaque
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.filled_leaf_position_germ_of_minimal_patch
