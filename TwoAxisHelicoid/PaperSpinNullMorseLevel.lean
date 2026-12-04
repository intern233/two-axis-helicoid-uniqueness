import TwoAxisHelicoid.PaperSpinMorseRelativeRegularLevel
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology Manifold ContDiff BigOperators
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [ConnectedSpace Y]

/-- A null embedded multicurve is the precise regular zero level of a global
smooth function whose critical points on any prescribed compact region are
nondegenerate. In particular the Morse condition is global on compact surfaces. -/
theorem null_embedded_multicurve_morse_level_on_compact (gen : spinEmbeddedCirclesGenerate Y)
    {J : Type} [Fintype J] (u : J→SpinEmbeddedCircle Y)
    (apart : Pairwise (fun i j=>Disjoint (range (u i).curve.map) (range (u j).curve.map)))
    (null : ∑ j,(u j).homology=0) {L : Set Y} (compact : IsCompact L) :
    ∃ g : Y→ℝ,ContMDiff Rplane 𝓘(ℝ) ∞ g ∧ g ⁻¹' {0}=⋃ j,range (u j).curve.map ∧
      (∀ y,g y=0 → fderiv ℝ (g ∘ (chartAt ℂ y).symm) (chartAt ℂ y y)≠0) ∧
      ∀ y∈L,spinSurfaceMorseAt g y := by
  obtain ⟨f,sf,zeros,reg⟩ := null_embedded_multicurve_global_smooth_regular_level gen u apart null
  obtain ⟨g,sg,germ,eq,_,_,morse⟩ := spin_morse_preserving_regular_zero compact f sf
    (fun y hy=>⟨y,mem_chart_source ℂ _,reg y hy⟩)
  refine ⟨g,sg,(Set.ext (fun y=>eq y)).trans zeros,?_,morse⟩
  intro y yg
  let c:=chartAt ℂ y
  have fy := (eq y).mp yg
  have ys := mem_chart_source ℂ y
  have back : Tendsto c.symm (𝓝 (c y)) (𝓝 y) := by
    simpa only [c.left_inv ys] using (c.symm.continuousAt (c.map_source ys)).tendsto
  have e := (germ y fy).comp_tendsto back
  exact (e.fderiv_eq (𝕜:=ℝ)) ▸ reg y fy
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.null_embedded_multicurve_morse_level_on_compact
