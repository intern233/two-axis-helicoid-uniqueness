import TwoAxisHelicoid.PaperSpinFiniteCriticalSet
import TwoAxisHelicoid.RegularBoundaryManifold
import TwoAxisHelicoid.CompactRegularLevelCircle
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology Manifold ContDiff SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem spin_regular_fiber_coordinates {f : Y→ℝ} (sf : ContMDiff Rplane 𝓘(ℝ) ∞ f) {r : ℝ}
    {y:Y} (reg : spinSurfaceRegularAt f y) :
    ∃ e : OpenPartialHomeomorph Y (ℝ × ℝ), y∈e.source ∧ (∀ w∈e.source,(e w).1=f w-r) ∧
        e.IsImage (f ⁻¹' {r}) ({0} ×ˢ (univ:Set ℝ)) := by
  obtain ⟨a,ys,nonzero⟩ := reg
  let c:=chartAt ℂ a
  let u := fun z=>f (c.symm z)-r
  have sm : ContDiffAt ℝ ∞ (f ∘ c.symm) (c y) := (sf.contMDiffAt.comp _ (smoothSurfaceChartInverse_at a (c.map_source ys))).contDiffAt
  have su : ContDiffAt ℝ ∞ u (c y) := sm.sub contDiffAt_const
  have nz : fderiv ℝ u (c y)≠0 := by
    have du := (sm.differentiableAt (by simp)).hasFDerivAt.sub_const r
    exact du.fderiv ▸ nonzero
  have vv : ∃ v,fderiv ℝ u (c y) v≠0 := by
    by_contra! none
    exact nz (ContinuousLinearMap.ext (fun v=>none v))
  obtain ⟨j,js,first,_,_⟩ := regular_real_level_coordinate su vv
  let e := c.trans j
  have chart (w:Y) (ws:w∈e.source) : (e w).1=f w-r := by
    change (j (c w)).1 = _
    rw [first]
    exact congrArg (fun t=>f t-r) (c.left_inv ws.1)
  refine ⟨e,⟨ys,js⟩,chart,?_⟩
  intro w hw
  change (e w).1=0 ∧ (e w).2∈(univ:Set ℝ) ↔ f w=r
  rw [chart w hw]
  simp [sub_eq_zero]

theorem spin_compact_regular_fiber_circles [T2Space Y] {f : Y→ℝ} (sf : ContMDiff Rplane 𝓘(ℝ) ∞ f) {r:ℝ}
    (compact : IsCompact (f ⁻¹' {r})) (reg : ∀ y,f y=r → spinSurfaceRegularAt f y) :
    Finite (ConnectedComponents (f ⁻¹' {r})) ∧
      ∀ x : f ⁻¹' {r},Nonempty ((connectedComponent x) ≃ₜ Metric.sphere (0:ℂ) 1) := by
  let S := f ⁻¹' {r}
  have chart (x:S) : ∃ a : OpenPartialHomeomorph S ℝ,x∈a.source := by
    obtain ⟨e,hs,_,line⟩ := spin_regular_fiber_coordinates (r:=r) sf (reg x x.2)
    obtain ⟨k,hk,_⟩ := line_chart_on_slice x e hs line
    exact ⟨k,hk⟩
  choose k source using chart
  let : ChartedSpace ℝ S := ⟨range k,k,source,mem_range_self⟩
  let : CompactSpace S := isCompact_iff_compactSpace.mp compact
  let : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℝ S
  refine ⟨inferInstance,?_⟩
  intro x
  exact compact_regular_component_is_circle x (fun y _=>⟨k y,source y⟩) (isClosed_connectedComponent.isCompact)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_compact_regular_fiber_circles
