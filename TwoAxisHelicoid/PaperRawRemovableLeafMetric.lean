import TwoAxisHelicoid.PaperRawRemovableLeafManifold
import TwoAxisHelicoid.PaperActualLeafInducedMetric
import Mathlib.Topology.DiscreteSubset

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Manifold Bundle
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

variable {s : PaperSurface} {a : ℕ→ℝ} {l : Ultrafilter ℕ} (finer : (l:Filter ℕ)≤atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {x:E3} (xr:x∈L \ S)

theorem BlowdownRegularAtlas.removableLeaf_position_immersion :
    let C := A.removableLeafChartCore finer regular xr
    letI := C.toTopologicalSpace
    letI := C.toChartedSpace
    let X := @RemovableLeafPoint.position (A.leaf x) S
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) ∞ X ∧ ∀ q,Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X q) := by
  let C := A.removableLeafChartCore finer regular xr
  let _ := C.toTopologicalSpace
  let _ := C.toChartedSpace
  let X := @RemovableLeafPoint.position (A.leaf x) S
  let Y := @RemovableLeafPoint.cartesian (A.leaf x) S
  have edata (q:RemovableLeafPoint (A.leaf x) S) : RegularImmersionChart X (chartAt ℂ q) := by
    let e:=chartAt ℂ q
    intro z hz
    obtain ⟨sf,inj⟩ := (A.removableLeaf_chart_geometry finer regular xr e (chart_mem_atlas ℂ q)).1 z hz
    have eq : X ∘ e.symm=coordinateToEuclidean ∘ (Y ∘ e.symm) := rfl
    rw [eq]
    refine ⟨coordinateToEuclidean.contDiff.contDiffAt.comp z sf,?_⟩
    rw [fderiv_comp z coordinateToEuclidean.differentiableAt (sf.differentiableAt (by simp)),coordinateToEuclidean.fderiv]
    exact surfaceCartesianEquiv.symm.injective.comp inj
  have global : Continuous X := by
    apply continuous_iff_continuousAt.mpr
    intro q
    let e:=chartAt ℂ q
    have hq:q∈e.source := mem_chart_source ℂ q
    have ce := (edata q _ (e.map_source hq)).1.continuousAt
    apply (ce.comp (f:=(e : RemovableLeafPoint (A.leaf x) S → ℂ)) (e.continuousAt hq)).congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds hq] with p hp
    exact congrArg X (e.left_inv hp).symm
  constructor
  · intro q
    have hz:chartAt ℂ q q∈(chartAt ℂ q).target := (chartAt ℂ q).map_source (mem_chart_source ℂ q)
    apply contMDiffAt_iff.mpr
    refine ⟨global.continuousAt,?_⟩
    simpa only [mfld_simps] using! (edata q _ hz).1.contDiffWithinAt (s:=range 𝓘(ℝ,ℂ))
  · intro q
    let e:=chartAt ℂ q
    obtain ⟨sf,inj⟩ := edata q _ (e.map_source (mem_chart_source ℂ q))
    have hd := (sf.differentiableAt (by simp)).hasFDerivAt
    have D : HasMFDerivAt 𝓘(ℝ,ℂ) 𝓘(ℝ,E3) X q (fderiv ℝ (X ∘ e.symm) (e q)) := by
      refine ⟨global.continuousAt,?_⟩
      simpa only [e,writtenInExtChartAt,mfld_simps] using! hd.hasFDerivWithinAt (s:=range 𝓘(ℝ,ℂ))
    rw [D.mfderiv]
    exact inj

theorem BlowdownRegularAtlas.removableLeaf_hausdorff :
    letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
    T2Space (RemovableLeafPoint (A.leaf x) S) := by
  let C := A.removableLeafChartCore finer regular xr
  let _ := C.toTopologicalSpace
  let _ := C.toChartedSpace
  exact T2Space.of_injective_continuous (fun _ _ h=>RemovableLeafPoint.ext h)
    (A.removableLeaf_position_immersion finer regular xr).1.continuous

/-- The metric on the filled leaf is the first fundamental form from
its actual spatial immersion. -/
def BlowdownRegularAtlas.removableLeafInducedMetric :
    let C := A.removableLeafChartCore finer regular xr
    letI := C.toTopologicalSpace
    letI := C.toChartedSpace
    letI := A.removableLeaf_isManifold finer regular xr
    SmoothRiemannianMetric 𝓘(ℝ,ℂ) (RemovableLeafPoint (A.leaf x) S) := by
  let C := A.removableLeafChartCore finer regular xr
  let _ := C.toTopologicalSpace
  let _ := C.toChartedSpace
  let _ := A.removableLeaf_isManifold finer regular xr
  let _ := A.removableLeaf_hausdorff finer regular xr
  obtain ⟨sm,inj⟩ := A.removableLeaf_position_immersion finer regular xr
  exact euclideanMetric.pullback RemovableLeafPoint.position sm inj
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.removableLeaf_position_immersion
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.removableLeafInducedMetric
