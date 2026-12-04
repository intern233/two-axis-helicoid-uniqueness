import TwoAxisHelicoid.PaperRegularSignedHeightCoordinates
import TwoAxisHelicoid.PaperPhysicalNormalLevelRegularity
import TwoAxisHelicoid.PaperIntrinsicAnalyticHeightPair
import TwoAxisHelicoid.PaperRealizedHolomorphicHeightPair
import TwoAxisHelicoid.PaperOriginalSingleLeafFilledExactFlux
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Matrix Complex
open scoped Topology ContDiff

/-- Away from physical tangencies, linear height and its global conjugate
are actual real coordinates on the whole filled surface. -/
theorem BlowdownRegularAtlas.filled_leaf_nontangent_height_pair_coordinates
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ y ∉ S, ∃ V ∈ 𝓝 y, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    {x : E3} (xr : x ∈ L \ S) :
    letI := (A.removableLeafChartCore finer regular xr).toTopologicalSpace
    ∀ h : FilledLeafExactConormal (A.leaf x) S, ∀ m : RawSpatialCoordinates,
      ∀ q : RemovableLeafPoint (A.leaf x) S, surfaceCartesianEquiv (h.normal q) ⨯₃ m ≠ 0 →
        IsLocalHomeomorphOn (fun q => (m ⬝ᵥ RemovableLeafPoint.cartesian q,m ⬝ᵥ h.primitive q)) {q} := by
  let C := A.removableLeafChartCore finer regular xr
  let _ := C.toTopologicalSpace
  intro h m q non
  obtain ⟨P,hp⟩ := A.removableLeaf_has_chart xr q
  let c := P.center
  have cd : c ∈ P.domain := P.center_mem
  have base : P.point c = q := RemovableLeafPoint.ext ((P.point_position cd).trans hp)
  let e := C.openPartialHomeomorph P.toPartialEquiv (show P.toPartialEquiv ∈ C.atlas from ⟨P,rfl⟩)
  have ct : c∈e.target := cd
  have eq : e q = c := (congrArg e base.symm).trans (e.right_inv ct)
  have src : q∈e.source := base ▸ e.map_target ct
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp (P.isOpen_domain.mem_nhds cd)
  let V := h.normal ∘ P.point
  let F := h.primitive ∘ P.point
  let X := @RemovableLeafPoint.cartesian (A.leaf x) S
  have cP : ContinuousOn P.point P.domain := e.continuousOn_symm
  have agree (w : ℂ) (wd : w∈P.domain) : X (P.point w) = P.X w := congrArg surfaceCartesianEquiv (P.point_position wd)
  have law (w : ℂ) (wb : w∈ball c r) : HasFDerivAt F ((-(rawCrossContinuous (surfaceCartesianEquiv (V w)))).comp (fderiv ℝ P.X w)) w := by
    have wd := sub wb
    apply h.differential ℂ P.point w _ ((cP w wd).continuousAt (P.isOpen_domain.mem_nhds wd))
    exact (P.analyticAt wd).differentiableAt.hasFDerivAt.congr_of_eventuallyEq
      (eventually_of_mem (P.isOpen_domain.mem_nhds wd) agree)
  obtain ⟨σ,sign,an⟩ := actual_physical_height_pair_is_analytic_on_ball P.X (fun w hw => P.regular w (sub hw))
    V F (h.continuous_normal.comp_continuousOn (cP.mono sub)) (fun w _ => h.unit (P.point w))
    (fun w hw => h.orthogonal P w (sub hw)) law m
  apply noncritical_signed_height_pair_is_local_coordinate _ _ q e src σ sign
  · rw [eq]
    apply (an c (mem_ball_self rp)).congr
    filter_upwards [P.isOpen_domain.mem_nhds cd] with w wd
    symm
    change ((m ⬝ᵥ X (P.point w) : ℝ) : ℂ) + _ = _
    rw [agree w wd]
    rfl
  · have germ : (fun p => m ⬝ᵥ X p) ∘ e.symm =ᶠ[𝓝 c] (physicalHeightCovector m) ∘ P.X := by
      filter_upwards [P.isOpen_domain.mem_nhds cd] with w wd
      exact (congrArg (fun y => m ⬝ᵥ y) (agree w wd)).trans (physicalHeightCovector_apply _ _).symm
    rw [eq, germ.fderiv_eq]
    exact true_spatial_nontangent_level_is_regular (P.analyticAt cd) (P.regular c cd).2.1
      (P.regular c cd).2.2 (h.unit _) (h.orthogonal P c cd) m (base.symm ▸ non)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.filled_leaf_nontangent_height_pair_coordinates
