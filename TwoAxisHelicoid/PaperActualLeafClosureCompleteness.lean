import TwoAxisHelicoid.PaperActualLeafCauchyEnds
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Completeness

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold
open DifferentialGeometry

/-- Any genuine leaf whose Euclidean closure misses the singular set is
complete in its original first fundamental form, without a positive
global separation distance or properness hypothesis. -/
theorem BlowdownRegularAtlas.intrinsicLeaf_complete_of_closure_disjoint
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x:E3} (regular:x∈L\S)
    (finer:(l:Filter ℕ)≤atTop)
    (bounded:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,
      a j • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    (disjoint:Disjoint (closure (A.leaf x)) S) :
    letI:=A.intrinsicLeafTopology regular
    letI:=A.intrinsicLeafChartedSpace regular
    letI:=A.intrinsicLeaf_isManifold regular
    letI:=A.intrinsicLeaf_hausdorff regular
    letI:=(A.intrinsicLeaf_countability regular).1
    DifferentialGeometry.RiemannianMetricComplete (A.intrinsicLeafInducedMetric regular) := by
  let _:=A.intrinsicLeafTopology regular
  let _:=A.intrinsicLeafChartedSpace regular
  let _:=A.intrinsicLeaf_isManifold regular
  let _:=A.intrinsicLeaf_hausdorff regular
  let _:=(A.intrinsicLeaf_countability regular).1
  let _:=A.intrinsicLeaf_pathConnected regular
  let _:=intrinsicSurfaceMetric (A.intrinsicLeafInducedMetric regular)
  have complete:CompleteSpace (IntrinsicBlowdownLeaf A x) := by
    apply Metric.complete_of_cauchySeq_tendsto
    intro u cu
    obtain ⟨z,_,conv,either⟩:=A.intrinsicLeaf_cauchy_ends_only_at_singularities regular finer bounded hits outside u cu
    have inCl:z∈closure (A.leaf x) := isClosed_closure.mem_of_tendsto conv
      (Eventually.of_forall fun n=>subset_closure (u n).mem_leaf)
    exact either.resolve_left (Set.disjoint_left.mp disjoint inCl)
  exact ⟨complete⟩

end TwoAxisHelicoid.Paper
