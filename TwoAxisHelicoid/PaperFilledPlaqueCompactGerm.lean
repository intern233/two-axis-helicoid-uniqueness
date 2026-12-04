import TwoAxisHelicoid.PaperFilledLeafCauchyAlternatives
import TwoAxisHelicoid.PaperRawSingularCenteredGraphs

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Laplacian
open scoped Topology ContDiff

theorem RemovableLeafChart.mean_curvature_zero {D S:Set E3} (P:RemovableLeafChart D S) {w:ℂ}
    (hw:w∈P.domain) : coordinateMeanCurvature P.X w=0 := by
  obtain ⟨hh,iso,_⟩:=P.regular w hw
  have sm:ContDiffAt ℝ 2 P.X w:=contDiffAt_pi.mpr (fun j=>(hh j).1)
  have zero (j:Fin 3):∀ᶠ t in 𝓝 w,(Δ P.X) t j=0:=by
    filter_upwards [sm.laplacian_CLM_comp_left_nhds (l:=ContinuousLinearMap.proj j),(hh j).2] with t a b
    exact a.symm.trans b
  have harmonic:HarmonicAt P.X w:=⟨sm,(eventually_all.mpr zero).mono (fun _ eq=>funext eq)⟩
  have met:=(conformalCoordinateDerivatives_iff_dot (sm.differentiableAt (by norm_num))).mp iso
  exact conformal_harmonic_coordinate_mean_curvature_zero harmonic rfl met.1.symm met.2

/-- A genuine spatial minimal patch meeting a point of the filled leaf has
its local image inside the position image of an intrinsic compact set.
The assertion applies also at a filled point, where the position may
fail to be an embedding of the entire leaf. -/
theorem BlowdownRegularAtlas.filled_leaf_captures_minimal_disk_germ
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {x:E3} (reg:x∈L \ S) (q:RemovableLeafPoint (A.leaf x) S)
    {U:Set ℂ} (Z:RawLeafMinimalPatch A U) (op:IsOpen U) {v:ℂ} (hv:v∈U)
    (meet:coordinateToEuclidean (Z.toFun v)=q.position) :
    letI:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
    ∃ K:Set (RemovableLeafPoint (A.leaf x) S),IsCompact K ∧
      ∀ᶠ w in 𝓝 v,coordinateToEuclidean (Z.toFun w)∈RemovableLeafPoint.position '' K := by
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
  obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp (P.isOpen_domain.mem_nhds P.center_mem)
  let B:=closedBall P.center (r/2)
  have inside:B⊆P.domain:=(closedBall_subset_ball (by linarith : r/2<r)).trans sub
  let K:=e.symm '' B
  refine ⟨K,(isCompact_closedBall _ _).image_of_continuousOn (e.symm.continuousOn.mono inside),?_⟩
  have image:P.X '' B∈Filter.map Z.toFun (𝓝 v):=by
    rw [germ]
    exact Filter.image_mem_map (closedBall_mem_nhds _ (half_pos rp))
  filter_upwards [show ∀ᶠ w in 𝓝 v,Z.toFun w∈P.X '' B from image] with w h
  obtain ⟨t,ht,eq⟩:=h
  refine ⟨e.symm t,⟨t,ht,rfl⟩,?_⟩
  exact (P.point_position (inside ht)).trans (congrArg coordinateToEuclidean eq)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RemovableLeafChart.mean_curvature_zero
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.filled_leaf_captures_minimal_disk_germ
