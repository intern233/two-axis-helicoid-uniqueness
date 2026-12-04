import TwoAxisHelicoid.PaperSpinSurfaceSmoothMorseChart
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology InnerProductSpace
open scoped Topology Manifold ContDiff SmoothPlanarSpin Gradient BigOperators
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [ConnectedSpace Y]

/-- The original multicurve is preserved, with a finite set of isolated
nondegenerate critical points having pairwise different critical values. -/
theorem null_multicurve_simple_morse_defining_function (gen : spinEmbeddedCirclesGenerate Y)
    {J : Type} [Fintype J] (u : J→SpinEmbeddedCircle Y)
    (apart : Pairwise (fun i j=>Disjoint (range (u i).curve.map) (range (u j).curve.map)))
    (null : ∑ j,(u j).homology=0) {K : Set Y} (compact : IsCompact K) :
    ∃ g : Y→ℝ,ContMDiff Rplane 𝓘(ℝ) ∞ g ∧ g ⁻¹' {0}=⋃ j,range (u j).curve.map ∧
      (∀ y,g y=0 → fderiv ℝ (g ∘ (chartAt ℂ y).symm) (chartAt ℂ y y)≠0) ∧
      (∀ y∈K,spinSurfaceMorseAt g y) ∧ (K ∩ {y | ¬spinSurfaceRegularAt g y}).Finite ∧
      Set.InjOn g (K ∩ {y | ¬spinSurfaceRegularAt g y}) := by
  obtain ⟨f,sf,zeros,reg,m⟩ := null_embedded_multicurve_morse_level_on_compact gen u apart null compact
  obtain ⟨g,sg,germ,eq,_,good,sep⟩ := spin_morse_distinct_critical_heights compact f sf m (fun y hy=>⟨y,mem_chart_source ℂ _,reg y hy⟩)
  refine ⟨g,sg,(Set.ext (fun y=>eq y)).trans zeros,?_,good,spin_morse_critical_points_finite sg compact good,sep⟩
  intro y yg
  let c:=chartAt ℂ y
  have fy := (eq y).mp yg
  have ys := mem_chart_source ℂ y
  have back : Tendsto c.symm (𝓝 (c y)) (𝓝 y) := by
    simpa only [c.left_inv ys] using (c.symm.continuousAt (c.map_source ys)).tendsto
  have e := (germ y fy).comp_tendsto back
  exact (e.fderiv_eq (𝕜:=ℝ)) ▸ reg y fy
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.null_multicurve_simple_morse_defining_function
