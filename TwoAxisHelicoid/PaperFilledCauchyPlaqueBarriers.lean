import TwoAxisHelicoid.PaperFilledLeafPlaqueNoncrossing
import TwoAxisHelicoid.PaperFilledCauchySingularGraphSide

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Bundle Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- In any fixed spatial ball around the limit of an intrinsic Cauchy
sequence, no genuine singular plaque spanning that ball can strictly
separate the limit from a sufficiently late point. The index is uniform
over all such plaques, including ones from different actual leaves. -/
theorem BlowdownRegularAtlas.filled_cauchy_tail_no_separating_plaque
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {x:E3} (reg:x∈L \ S) :
    letI:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
    letI:=(A.removableLeafChartCore finer regular reg).toChartedSpace
    letI:=A.removableLeaf_isManifold finer regular reg
    letI:=A.removableLeaf_hausdorff finer regular reg
    letI:=(A.removableLeaf_connected_countable finer regular reg).1
    letI:=intrinsicSurfaceMetric (A.removableLeafInducedMetric finer regular reg)
    ∀ u:ℕ→RemovableLeafPoint (A.leaf x) S,CauchySeq u → ∀ o:E3,Tendsto (fun n=>(u n).position) atTop (𝓝 o) →
      ∀ ρ:ℝ,0<ρ → ∀ᶠ j in atTop, ∀ (b:E3) (R:ℝ) (P:RawSingularCenteredGraph A b R),
      ball o ρ⊆P.basePoint ⁻¹' ball (0:ℂ) R → 0≤P.heightGap (u j).position * P.heightGap o := by
  let _:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
  let _:=(A.removableLeafChartCore finer regular reg).toChartedSpace
  let _:=A.removableLeaf_isManifold finer regular reg
  let _:=A.removableLeaf_hausdorff finer regular reg
  let _:=(A.removableLeaf_connected_countable finer regular reg).1
  let g:=A.removableLeafInducedMetric finer regular reg
  let _:=intrinsicSurfaceMetric g
  let X:=@RemovableLeafPoint.position (A.leaf x) S
  have lip:=A.filled_leaf_position_nonexpanding finer regular reg
  intro u cu o cv ρ rp
  obtain ⟨N,cauchy⟩:=Metric.cauchySeq_iff.mp cu (ρ/2) (half_pos rp)
  filter_upwards [eventually_ge_atTop N,cv.eventually (ball_mem_nhds _ (half_pos rp))] with j hj sj
  intro b R P graph
  let K:=ball (u j) (ρ/2)
  have kj:u j∈K:=mem_ball_self (half_pos rp)
  have connected:IsPathConnected K:=⟨u j,kj,fun q h=>(intrinsicSurfaceMetric_short_paths g) (u j) q (ρ/2) h⟩
  have inside (q) (hq:q∈K):P.basePoint (X q)∈ball (0:ℂ) R:=by
    apply graph
    have bound:dist (X q) (X (u j))≤dist q (u j):=by simpa using lip.dist_le_mul q (u j)
    change dist (X q) o<ρ
    linarith only [dist_triangle (X q) (X (u j)) o,bound,show dist q (u j)<ρ/2 from hq,show dist (X (u j)) o<ρ/2 from sj]
  obtain neg|eq|pos:=A.filled_leaf_connected_piece_does_not_cross_plaque finer regular reg P K connected.isConnected.isPreconnected inside
  all_goals
    have ch:ContinuousAt P.heightGap o:=P.heightGap_continuousOn.continuousAt
      (Filter.mem_of_superset (ball_mem_nhds o rp) graph)
    have lim:=ch.tendsto.comp cv
    have tail:∀ᶠ n in atTop,u n∈K:=(eventually_ge_atTop N).mono (fun n hn=>cauchy n hn j hj)
  · apply mul_nonneg_of_nonpos_of_nonpos (neg _ kj).le
    exact le_of_tendsto lim (tail.mono (fun n hn=>(neg _ hn).le))
  · rw [eq _ kj,zero_mul]
  · apply mul_nonneg (pos _ kj).le
    exact ge_of_tendsto lim (tail.mono (fun n hn=>(pos _ hn).le))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.filled_cauchy_tail_no_separating_plaque
