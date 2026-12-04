import TwoAxisHelicoid.PaperFilledLeafGraphContact
import TwoAxisHelicoid.PaperNonconvergentCauchySide
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Bundle Manifold
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A finite-distance missing end of an actual filled leaf remains on
one strict side of the singular minimal plaque, uniformly on a fixed
intrinsic tube. The tube can be chosen in any prescribed spatial neighborhood. -/
theorem BlowdownRegularAtlas.filled_cauchy_end_stays_on_one_side_of_singular_graph
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {x:E3} (reg:x∈L \ S) {o:E3} (so:o∈S) {r:ℝ} (rp:0<r) (P:RawSingularCenteredGraph A o r) :
    letI:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
    letI:=(A.removableLeafChartCore finer regular reg).toChartedSpace
    letI:=A.removableLeaf_isManifold finer regular reg
    letI:=A.removableLeaf_hausdorff finer regular reg
    letI:=(A.removableLeaf_connected_countable finer regular reg).1
    letI:=intrinsicSurfaceMetric (A.removableLeafInducedMetric finer regular reg)
    ∀ u:ℕ→RemovableLeafPoint (A.leaf x) S,CauchySeq u → (¬∃ q,Tendsto u atTop (𝓝 q)) →
      Tendsto (fun n=>(u n).position) atTop (𝓝 o) →
      ∃ σ:ℝ,(σ=1 ∨ σ= -1) ∧ ∀ O∈𝓝 o,∃ d:ℝ,0<d ∧ ∀ᶠ n in atTop,
        ∀ q:RemovableLeafPoint (A.leaf x) S,dist q (u n)<d → q.position∈O ∧ 0<σ*P.heightGap q.position := by
  let _:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
  let _:=(A.removableLeafChartCore finer regular reg).toChartedSpace
  let _:=A.removableLeaf_isManifold finer regular reg
  let _:=A.removableLeaf_hausdorff finer regular reg
  let _:=(A.removableLeaf_connected_countable finer regular reg).1
  let g:=A.removableLeafInducedMetric finer regular reg
  let _:=intrinsicSurfaceMetric g
  let _:LocallyCompactSpace (RemovableLeafPoint (A.leaf x) S):=ChartedSpace.locallyCompactSpace ℂ _
  let X:=@RemovableLeafPoint.position (A.leaf x) S
  have lip:=A.filled_leaf_position_nonexpanding finer regular reg
  obtain ⟨K,kc,contact⟩:=A.singular_plaque_contact_intrinsically_compact finer regular reg so rp P
  let V:=P.basePoint ⁻¹' ball (0:ℂ) r
  have vnh:V∈𝓝 o:=P.basePoint_continuous.continuousAt.preimage_mem_nhds (P.basePoint_center.symm ▸ ball_mem_nhds (0:ℂ) rp)
  let W: Set E3:={y|∀ q:RemovableLeafPoint (A.leaf x) S,q.position=y → P.heightGap y=0 → q∈K}
  intro u cu no cv
  obtain ⟨σ,b,sg,bp,side⟩:=nonconvergent_cauchy_one_side X lip cu no cv P.heightGap
    (O:=V∩W) (inter_mem vnh contact) (P.heightGap_continuousOn.mono inter_subset_left) kc
    (fun q hit=>hit.2 q rfl) (intrinsicSurfaceMetric_short_paths g)
  refine ⟨σ,sg,?_⟩
  intro O onh
  obtain ⟨δ,δp,sub⟩:=Metric.mem_nhds_iff.mp onh
  refine ⟨min b (δ/2),lt_min bp (half_pos δp),?_⟩
  filter_upwards [side,cv.eventually (ball_mem_nhds _ (half_pos δp))] with n sign close
  intro q hq
  refine ⟨sub ?_,sign q (hq.trans_le (min_le_left _ _))⟩
  have h:dist (X q) (X (u n))≤dist q (u n):=by simpa using lip.dist_le_mul q (u n)
  change dist (X q) o<δ
  linarith only [dist_triangle (X q) (X (u n)) o,h,hq,min_le_right b (δ/2),show dist (X (u n)) o<δ/2 from close]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.filled_cauchy_end_stays_on_one_side_of_singular_graph
