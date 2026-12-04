import TwoAxisHelicoid.PaperFilledLeafRegularEmbedding
import TwoAxisHelicoid.PaperActualLeafRadialMetric

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

theorem BlowdownRegularAtlas.removableLeaf_connected_countable
    {s : PaperSurface} {a : ℕ→ℝ} {l : Ultrafilter ℕ} (finer : (l:Filter ℕ)≤atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {x:E3} (xr:x∈L \ S) :
    letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
    ConnectedSpace (RemovableLeafPoint (A.leaf x) S) ∧ SigmaCompactSpace (RemovableLeafPoint (A.leaf x) S) ∧
      SecondCountableTopology (RemovableLeafPoint (A.leaf x) S) := by
  let _ := A.intrinsicLeafTopology xr
  let _ := A.intrinsicLeaf_pathConnected xr
  let C := A.removableLeafChartCore finer regular xr
  let _ := C.toTopologicalSpace
  let _ := C.toChartedSpace
  let _ := A.removableLeaf_hausdorff finer regular xr
  let _ := A.removableLeaf_isManifold finer regular xr
  let i := IntrinsicBlowdownLeaf.toRemovable (A:=A) (x:=x)
  let T := {p:RemovableLeafPoint (A.leaf x) S | p.position ∈ S}
  have eq : range i=Tᶜ := by
    ext p
    constructor
    · rintro ⟨q,rfl⟩
      exact (A.leaf_subset_regular xr q.mem_leaf).2
    · intro hp
      have lp := p.lies.resolve_right fun h=>hp h.1
      exact ⟨⟨p.position,lp⟩,RemovableLeafPoint.ext rfl⟩
  have dense : DenseRange i := by
    change Dense (range i)
    rw [eq]
    exact (A.removableLeaf_punctures_closed_discrete finer regular xr).2.2.2
  let _ : Nonempty (RemovableLeafPoint (A.leaf x) S) := ⟨⟨x,Or.inl (A.mem_leaf_self x)⟩⟩
  let _ := dense.preconnectedSpace (A.regularLeaf_openEmbedding_in_removableLeaf finer regular xr).continuous
  let _ : ConnectedSpace (RemovableLeafPoint (A.leaf x) S) := { toPreconnectedSpace := inferInstance, toNonempty := inferInstance }
  let _ := intrinsicSurfaceMetric (A.removableLeafInducedMetric finer regular xr)
  let _ := ChartedSpace.locallyCompactSpace ℂ (RemovableLeafPoint (A.leaf x) S)
  have sc := sigmaCompact_of_connected_locallyCompact_paracompact (RemovableLeafPoint (A.leaf x) S)
  exact ⟨inferInstance,sc,ChartedSpace.secondCountable_of_sigmaCompact ℂ _⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.removableLeaf_connected_countable
