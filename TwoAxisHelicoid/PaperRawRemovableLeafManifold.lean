import TwoAxisHelicoid.PaperRemovableLeafChartChanges
import TwoAxisHelicoid.PaperActualLeafSmoothManifold

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Topology Manifold InnerProductSpace
open scoped Topology ContDiff Manifold

variable {s : PaperSurface} {a : ℕ→ℝ} {l : Ultrafilter ℕ} (finer : (l:Filter ℕ)≤atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ n in atTop,∀ q:s.carrier,
      a n • coordinateToEuclidean (s.position q)∈V → surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    {x:E3} (xr:x∈L \ S)

/-- The actual minimal disks define a charted-space core on the regular
leaf with all its smooth removable points filled. -/
def BlowdownRegularAtlas.removableLeafChartCore : ChartedSpaceCore ℂ (RemovableLeafPoint (A.leaf x) S) where
  atlas := range (RemovableLeafChart.toPartialEquiv (D:=A.leaf x) (S:=S))
  chartAt p := ((A.removableLeaf_has_chart xr p).choose).toPartialEquiv
  mem_chart_source p := by
    let P := (A.removableLeaf_has_chart xr p).choose
    exact ⟨P.center,P.center_mem,(A.removableLeaf_has_chart xr p).choose_spec⟩
  chart_mem_atlas p := mem_range_self _
  open_source := by
    rintro _ _ ⟨P,rfl⟩ ⟨Q,rfl⟩
    exact RemovableLeafChart.raw_change_open_source finer A regular xr P Q
  continuousOn_toFun := by
    rintro _ _ ⟨P,rfl⟩ ⟨Q,rfl⟩
    exact P.change_continuousOn Q

namespace RemovableLeafPoint
def cartesian {D S:Set E3} (p:RemovableLeafPoint D S) : Fin 3→ℝ := WithLp.ofLp p.position
end RemovableLeafPoint

/-- The genuine Euclidean position is regular, harmonic and conformal in
all the chosen charts, including the charts through removed singularities. -/
theorem BlowdownRegularAtlas.removableLeaf_chart_geometry :
    let C := A.removableLeafChartCore finer regular xr
    letI := C.toTopologicalSpace
    letI := C.toChartedSpace
    ∀ e∈atlas ℂ (RemovableLeafPoint (A.leaf x) S),
      RegularImmersionChart RemovableLeafPoint.cartesian e ∧ HarmonicImmersionChart RemovableLeafPoint.cartesian e := by
  let C := A.removableLeafChartCore finer regular xr
  let _ := C.toTopologicalSpace
  let _ := C.toChartedSpace
  dsimp only
  intro e he
  change e ∈ ⋃ (f : PartialEquiv (RemovableLeafPoint (A.leaf x) S) ℂ) (h : f∈C.atlas), {C.openPartialHomeomorph f h} at he
  obtain ⟨_,he⟩ := mem_iUnion.mp he
  obtain ⟨⟨P,rfl⟩,he⟩ := mem_iUnion.mp he
  obtain rfl := mem_singleton_iff.mp he
  let e := C.openPartialHomeomorph P.toPartialEquiv ⟨P,rfl⟩
  let F := @RemovableLeafPoint.cartesian (A.leaf x) S
  have germ (z:ℂ) (hz:z∈P.domain) : F ∘ e.symm =ᶠ[𝓝 z] P.X := by
    filter_upwards [P.isOpen_domain.mem_nhds hz] with w hw
    exact congrArg WithLp.ofLp (P.point_position hw)
  change RegularImmersionChart F e ∧ HarmonicImmersionChart F e
  constructor
  · intro z hz
    have h := germ z hz
    exact ⟨(P.analyticAt hz).contDiffAt.congr_of_eventuallyEq h,h.fderiv_eq (𝕜:=ℝ) ▸ (P.regular z hz).2.2⟩
  · intro z hz
    have h := germ z hz
    obtain ⟨harm,conf,inj⟩ := P.regular z hz
    have diff := (P.analyticAt hz).differentiableAt
    refine ⟨fun j=>(harmonicAt_congr_nhds (h.fun_comp (fun v:Fin 3→ℝ=>v j))).mpr (harm j),?_,?_⟩
    · apply (conformalCoordinateDerivatives_iff_dot (diff.congr_of_eventuallyEq h)).mpr
      rw [h.fderiv_eq (𝕜:=ℝ)]
      exact (conformalCoordinateDerivatives_iff_dot diff).mp conf
    · rw [h.fderiv_eq (𝕜:=ℝ)]
      exact inj

theorem BlowdownRegularAtlas.removableLeaf_isManifold :
    let C := A.removableLeafChartCore finer regular xr
    letI := C.toTopologicalSpace
    letI := C.toChartedSpace
    IsManifold 𝓘(ℝ,ℂ) ∞ (RemovableLeafPoint (A.leaf x) S) := by
  let C := A.removableLeafChartCore finer regular xr
  let _ := C.toTopologicalSpace
  let _ := C.toChartedSpace
  apply isManifold_of_contDiffOn
  intro e f he hf z hz
  exact (regularImmersionChart_transition (A.removableLeaf_chart_geometry finer regular xr e he).1
    (A.removableLeaf_chart_geometry finer regular xr f hf).1 hz.1).contDiffWithinAt
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.removableLeaf_chart_geometry
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.removableLeaf_isManifold
