import TwoAxisHelicoid.PaperSpinSmoothRegularDefiner
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Bundle
open scoped Topology Manifold ContDiff SmoothPlanarSpin BigOperators
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [ConnectedSpace Y]

theorem null_embedded_multicurve_global_smooth_regular_level (gen : spinEmbeddedCirclesGenerate Y)
    {J : Type} [Fintype J] (u : J→SpinEmbeddedCircle Y)
    (apart : Pairwise (fun i j=>Disjoint (range (u i).curve.map) (range (u j).curve.map)))
    (null : ∑ j,(u j).homology=0) :
    ∃ g : Y→ℝ,ContMDiff Rplane 𝓘(ℝ) ∞ g ∧
      g ⁻¹' {0}=⋃ j,range (u j).curve.map ∧
      ∀ y,g y=0 → let c:=chartAt ℂ y
        fderiv ℝ (g ∘ c.symm) (c y)≠0 := by
  obtain ⟨_,f,_,zeros,reg,_⟩ := null_embedded_multicurve_open_regular_level gen u apart null
  have cc : IsCompact (f ⁻¹' {0}) := zeros ▸ (isCompact_iUnion (fun i=>isCompact_range (u i).curve.map.continuous))
  obtain ⟨g,sm,keep,pos,neg⟩ := spin_smooth_signed_definer f cc (fun y hy=>(reg y hy).1)
  have eq (y:Y) : g y=0 ↔ f y=0 := by
    constructor
    · intro z
      apply le_antisymm (le_of_not_gt (fun h=>(_root_.ne_of_gt ((pos y).mpr h)) z))
      exact le_of_not_gt (fun h=>(_root_.ne_of_lt ((neg y).mpr h)) z)
    · intro z
      exact (keep y z).eq_of_nhds.trans z
  refine ⟨g,sm,(Set.ext (fun y=>eq y)).trans zeros,?_⟩
  intro y z c
  have fy := (eq y).mp z
  have ys := mem_chart_source ℂ y
  have tg := c.map_source ys
  have eg : g ∘ c.symm =ᶠ[𝓝 (c y)] f ∘ c.symm := by
    apply Filter.EventuallyEq.comp_tendsto (keep y fy)
    exact (c.symm.continuousAt tg).tendsto.congr' (Filter.EventuallyEq.rfl) |>.trans (by rw [c.left_inv ys])
  rw [eg.fderiv_eq]
  exact (reg y fy).2.2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.null_embedded_multicurve_global_smooth_regular_level
