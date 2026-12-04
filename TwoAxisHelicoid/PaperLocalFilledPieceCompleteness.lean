import TwoAxisHelicoid.PaperFilledLocalPieceTwoSingularPoints
import TwoAxisHelicoid.PaperFilledLeafCauchyAlternatives
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Bundle Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

theorem component_contains_relative_closure_point {T:Type*} [TopologicalSpace T] {V:Set T} {c q:T}
    (cl:q∈closure (connectedComponentIn V c)) (inV:q∈V) : q∈connectedComponentIn V c:=by
  let K:=connectedComponentIn V c
  by_cases member:c∈V
  · have pc:IsPreconnected (insert q K):=isPreconnected_connectedComponentIn.subset_closure
      (subset_insert q K) (insert_subset cl subset_closure)
    have inc:insert q K ⊆ V:=insert_subset inV (connectedComponentIn_subset _ _)
    exact pc.subset_connectedComponentIn (Or.inr (mem_connectedComponentIn member)) inc (mem_insert _ _)
  · simpa only [connectedComponentIn_eq_empty member,closure_empty] using cl

/-- For all local filled components at once, Euclidean limits away from
at most two points in the ambient ball are attained by every intrinsic
Cauchy sequence having that limit, in the same component. -/
theorem raw_filled_local_component_complete_except_two_points
    (s:PaperSurface) (a:ℕ→ℝ) (shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V)
    {o:E3} (so:o∈S) (oz:o≠0) :
    ∃ ρ:ℝ,0<ρ ∧ ∀ (x:E3) (reg:x∈L \ S),
      letI:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
      letI:=(A.removableLeafChartCore finer regular reg).toChartedSpace
      letI:=A.removableLeaf_isManifold finer regular reg
      letI:=A.removableLeaf_hausdorff finer regular reg
      letI:=(A.removableLeaf_connected_countable finer regular reg).1
      letI:=intrinsicSurfaceMetric (A.removableLeafInducedMetric finer regular reg)
      let X:=@RemovableLeafPoint.position (A.leaf x) S
      ∀ c:RemovableLeafPoint (A.leaf x) S,∃ v w:E3,
        ∀ u:ℕ→RemovableLeafPoint (A.leaf x) S,(∀ n,u n∈connectedComponentIn (X ⁻¹' ball o ρ) c) → CauchySeq u →
        ∀ z∈ball o ρ,z≠v → z≠w → Tendsto (X ∘ u) atTop (𝓝 z) →
          ∃ q∈connectedComponentIn (X ⁻¹' ball o ρ) c,X q=z ∧ Tendsto u atTop (𝓝 q) := by
  obtain ⟨ρ,pr,finite⟩:=raw_filled_connected_piece_has_at_most_two_local_singular_limits s a shrinks finer A blowup regular hits outside so oz
  refine ⟨ρ,pr,?_⟩
  intro x reg
  let _:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
  let _:=(A.removableLeafChartCore finer regular reg).toChartedSpace
  let _:=A.removableLeaf_isManifold finer regular reg
  let _:=A.removableLeaf_hausdorff finer regular reg
  let _:=(A.removableLeaf_connected_countable finer regular reg).1
  let _:=intrinsicSurfaceMetric (A.removableLeafInducedMetric finer regular reg)
  let X:=@RemovableLeafPoint.position (A.leaf x) S
  try dsimp only
  intro c
  let K:=connectedComponentIn (X ⁻¹' ball o ρ) c
  have inside:X '' K⊆ball o ρ:=by rintro _ ⟨q,hq,rfl⟩;exact connectedComponentIn_subset (X ⁻¹' ball o ρ) c hq
  obtain ⟨v,w,bound⟩:=finite x reg K isPreconnected_connectedComponentIn inside
  refine ⟨v,w,?_⟩
  intro u uk cu z sz zv zw cv
  obtain ⟨b,_,cb,alt⟩:=A.filled_leaf_cauchy_alternative finer regular reg hits outside u cu
  have bz:b=z:=tendsto_nhds_unique cb cv
  subst b
  have zcl:z∈closure (X '' K):=isClosed_closure.mem_of_tendsto cv
    (.of_forall (fun n=>subset_closure ⟨u n,uk n,rfl⟩))
  have ns:z∉S:=fun zs=>(bound ⟨⟨zcl,zs⟩,sz⟩).elim zv zw
  obtain ⟨q,cq⟩:=alt.resolve_left ns
  have loc:X q=z:=tendsto_nhds_unique ((A.filled_leaf_position_nonexpanding finer regular reg).continuous.continuousAt.tendsto.comp cq) cv
  have qc:q∈closure K:=isClosed_closure.mem_of_tendsto cq (.of_forall (fun n=>subset_closure (uk n)))
  exact ⟨q,component_contains_relative_closure_point qc (show X q∈ball o ρ from loc.symm ▸ sz),loc,cq⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_filled_local_component_complete_except_two_points
