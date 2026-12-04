import TwoAxisHelicoid.PaperSpinCompactMorseSweep
import TwoAxisHelicoid.PaperGeometricQuadraticDescentCriterion
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function Bundle
open scoped Topology ContDiff Manifold BigOperators
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E Rplane]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (sq : IsSurfaceSpinSquare E μ)

omit [T2Space Y] [ConnectedSpace Y] in
theorem spin_empty_has_total_zero : spinRealizedOn E μ sq (∅:Set Y) 0 :=by
  let u (j:Empty):SpinEmbeddedCircle Y:=j.elim
  refine ⟨Empty,inferInstance,u,fun j=>j.elim,?_,?_⟩
  · simp
  · simp [spinEmbeddedTotalValue]

theorem spin_zero_level_of_compact_simple_morse_sublevel {f:Y→ℝ} (sf:ContMDiff Rplane 𝓘(ℝ) ∞ f)
    (compact:IsCompact (f ⁻¹' Iic 0)) (morse:∀x,f x≤0→spinSurfaceMorseAt f x)
    (fin:(f ⁻¹' Iic 0∩{x|¬spinSurfaceRegularAt f x}).Finite) (sep:InjOn f (f ⁻¹' Iic 0∩{x|¬spinSurfaceRegularAt f x}))
    (reg:∀y,f y=0→spinSurfaceRegularAt f y):spinRealizedOn E μ sq (f ⁻¹' {0}) 0 :=by
  obtain ⟨b,lb⟩:=(compact.image sf.continuous).bddBelow
  let a:=min 0 b-1
  have neg:a<0:=by dsimp [a];linarith [min_le_left (0:ℝ) b]
  have low:a<b:=by dsimp [a];linarith [min_le_right (0:ℝ) b]
  have none (y:Y):f y≠a:=by
    intro eq
    have val:b≤f y:=lb ⟨y,show f y≤0 from eq ▸ neg.le,rfl⟩
    linarith
  have zerof:f ⁻¹' {a}=∅:=by ext y;simp [none y]
  have sub:f ⁻¹' Icc a 0⊆f ⁻¹' Iic 0:=fun _ h=>h.2
  have regSub:(f ⁻¹' Icc a 0 ∩ {y | ¬spinSurfaceRegularAt f y})⊆(f ⁻¹' Iic 0 ∩ {y | ¬spinSurfaceRegularAt f y}):=inter_subset_inter_left _ sub
  have ck:=compact.of_isClosed_subset (isClosed_Icc.preimage sf.continuous) sub
  have eq:=spin_compact_simple_morse_sweep E μ sq sf neg.le ck (fun y hy=>morse y hy.2) (fin.subset regSub) (sep.mono regSub)
    (fun y ya=>(none y ya).elim) reg 0
  rw [zerof] at eq
  exact eq.mp (spin_empty_has_total_zero E μ sq)

/-- On every compact connected spin Riemann surface, a null embedded
multicurve has total spin zero. There is no restriction on the genus. -/
theorem spin_null_embedded_vanishes_on_compact_surface [CompactSpace Y]:nullEmbeddedSpinVanishes E μ sq :=by
  classical
  let : LocallyPathConnectedSpace Y:=ChartedSpace.locallyPathConnectedSpace ℂ Y
  let : PathConnectedSpace Y:=PathConnectedSpace.of_locallyPathConnectedSpace
  have gen:=connected_spin_surface_generated_by_embedded_circles E μ sq
  intro J fj u apart null
  obtain ⟨f,sf,zero,reg,morse,fin,sep⟩:=null_multicurve_simple_morse_defining_function gen u apart null (K:=univ) isCompact_univ
  have sub:(f ⁻¹' Iic 0∩{x|¬spinSurfaceRegularAt f x})⊆(univ∩{x|¬spinSurfaceRegularAt f x}):=inter_subset_inter_left _ (subset_univ _)
  have sweep:=spin_zero_level_of_compact_simple_morse_sublevel E μ sq sf (isClosed_Iic.preimage sf.continuous).isCompact
    (fun x _=>morse x (mem_univ _)) (fin.subset sub) (sep.mono sub) (fun y yh=>⟨y,mem_chart_source ℂ _,reg y yh⟩)
  rw [zero] at sweep
  exact spin_realized_total_unique E μ sq ⟨J,fj,u,apart,rfl,rfl⟩ sweep

theorem spin_geometric_quadratic_refinement_on_compact_surface [CompactSpace Y]:
    let gen:=by let : LocallyPathConnectedSpace Y:=ChartedSpace.locallyPathConnectedSpace ℂ Y
                let : PathConnectedSpace Y:=PathConnectedSpace.of_locallyPathConnectedSpace
                exact connected_spin_surface_generated_by_embedded_circles E μ sq
    ∃!Q:geometricSingularH1 Y→ZMod 2,representsActualEmbeddedSpin E μ sq Q ∧
      ∀x y,Q (x+y)=Q x+Q y+spinSurfaceIntersection gen x y :=by
  intro gen
  exact (geometric_spin_descent_iff_null_embedded_spin E μ sq gen).mpr (spin_null_embedded_vanishes_on_compact_surface E μ sq)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_null_embedded_vanishes_on_compact_surface
#print axioms TwoAxisHelicoid.Paper.spin_geometric_quadratic_refinement_on_compact_surface
