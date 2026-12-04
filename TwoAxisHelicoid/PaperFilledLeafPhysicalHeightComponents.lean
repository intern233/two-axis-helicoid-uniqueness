import TwoAxisHelicoid.PaperTransverseFilledChartLevelArc
import TwoAxisHelicoid.PaperCompactLevelConormalExtremum
import TwoAxisHelicoid.PaperOriginalSingleLeafFilledExactFlux
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Matrix
open scoped Topology ContDiff

/-- Every intrinsically compact connected component of a physical planar
slice of the filled leaf contains a genuine tangency. No parametrization,
smoothness or regularity of the component is imposed. -/
theorem BlowdownRegularAtlas.filled_compact_height_component_contains_tangent_point
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ y ∉ S, ∃ V ∈ 𝓝 y, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    {x : E3} (xr : x ∈ L \ S) :
    letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
    ∀ h : FilledLeafExactConormal (A.leaf x) S, ∀ m : RawSpatialCoordinates, ∀ z : ℝ,
      ∀ p : RemovableLeafPoint (A.leaf x) S, m ⬝ᵥ RemovableLeafPoint.cartesian p = z →
        let K := connectedComponentIn {q | m ⬝ᵥ RemovableLeafPoint.cartesian q = z} p
        IsCompact K → ∃ q∈K, surfaceCartesianEquiv (h.normal q) ⨯₃ m = 0 := by
  let C := A.removableLeafChartCore finer regular xr
  let _ := C.toTopologicalSpace
  intro h m z p height K compact
  apply compact_physical_level_component_has_critical_point RemovableLeafPoint.cartesian h.normal h.primitive
    h.continuous_primitive (h.differential ℝ) m z p height compact
  intro q _ trans
  obtain ⟨P,hp⟩ := A.removableLeaf_has_chart xr q
  let c := P.center
  have cd : c∈P.domain := P.center_mem
  have base : P.point c = q := RemovableLeafPoint.ext ((P.point_position cd).trans hp)
  let e := C.openPartialHomeomorph P.toPartialEquiv (show P.toPartialEquiv ∈ C.atlas from ⟨P,rfl⟩)
  have cP : ContinuousOn P.point P.domain := e.continuousOn_symm
  rw [←base] at trans ⊢
  exact true_spatial_transverse_chart_has_level_arc RemovableLeafPoint.cartesian P.point P.X
    P.isOpen_domain cd cP (fun w wd => congrArg surfaceCartesianEquiv (P.point_position wd))
    (P.analyticAt cd) (P.regular c cd).2.1 (P.regular c cd).2.2 (h.normal (P.point c))
    (h.unit _) (h.orthogonal P c cd) m trans
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.filled_compact_height_component_contains_tangent_point
