import TwoAxisHelicoid.PaperSpinCriticalValueBumps
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology InnerProductSpace
open scoped Topology ContDiff Gradient Manifold
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
theorem spin_height_constant_germ_derivative {f g : Y→ℝ} {y:Y} {d:ℝ}
    (eq : g =ᶠ[𝓝 y] (fun w=>f w+d)) {a:Y} (ys:y∈(chartAt ℂ a).source) :
    let c:=chartAt ℂ a
    fderiv ℝ (g ∘ c.symm) =ᶠ[𝓝 (c y)] fderiv ℝ (f ∘ c.symm) := by
  intro c
  have back : Tendsto c.symm (𝓝 (c y)) (𝓝 y) := by
    simpa only [c.left_inv ys] using (c.symm.continuousAt (c.map_source ys)).tendsto
  have e := eq.comp_tendsto back
  have de := e.fderiv (𝕜:=ℝ)
  filter_upwards [de] with z h
  exact h.trans (fderiv_add_const (𝕜:=ℝ) (f:=f ∘ c.symm) d)

theorem spin_height_constant_germ_regular {f g : Y→ℝ} {y:Y} {d:ℝ}
    (eq : g =ᶠ[𝓝 y] (fun w=>f w+d)) :
    spinSurfaceRegularAt g y ↔ spinSurfaceRegularAt f y := by
  constructor <;> rintro ⟨a,ys,dn⟩ <;> refine ⟨a,ys,?_⟩
  · intro c z;exact dn ((spin_height_constant_germ_derivative eq ys).eq_of_nhds.trans z)
  · intro c z;exact dn ((spin_height_constant_germ_derivative eq ys).eq_of_nhds.symm.trans z)

theorem spin_height_constant_germ_morse {f g : Y→ℝ} {y:Y} {d:ℝ}
    (eq : g =ᶠ[𝓝 y] (fun w=>f w+d)) (morse : spinSurfaceMorseAt f y) : spinSurfaceMorseAt g y := by
  obtain ⟨a,ys,m⟩ := morse
  let c:=chartAt ℂ a
  have gd : gradient (g ∘ c.symm) =ᶠ[𝓝 (c y)] gradient (f ∘ c.symm) :=
    (spin_height_constant_germ_derivative eq ys).mono (fun _ h=>congrArg (toDual ℝ ℂ).symm h)
  refine ⟨a,ys,fun z=>?_⟩
  change (fderiv ℝ (gradient (g ∘ c.symm)) (c y)).det≠0
  rw [gd.fderiv_eq (𝕜:=ℝ)]
  exact m (gd.eq_of_nhds ▸ z)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_height_constant_germ_morse
