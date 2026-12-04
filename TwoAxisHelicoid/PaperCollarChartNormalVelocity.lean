import TwoAxisHelicoid.PaperRebasedRegularSpinCurve
import TwoAxisHelicoid.PaperSurfaceChartRegularCircles

/-! The normal direction i times the actual derivative of a parametrized curve
transforms by the same complex scalar as its tangent in every holomorphic chart. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

theorem spin_transition_holomorphic (a b p : Y) (ha : p∈(chartAt ℂ a).source) (hb : p∈(chartAt ℂ b).source) :
    ContDiffAt ℂ ω (chartAt ℂ b ∘ (chartAt ℂ a).symm) (chartAt ℂ a p) := by
  let e := chartAt ℂ a
  let h := chartAt ℂ b
  have s₁ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω e.symm (e p) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) a) (e.map_source ha)
  have s₂ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω h (e.symm (e p)) := by
    rw [e.left_inv ha]
    exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) b) hb
  exact (s₂.comp (e p) s₁).contDiffAt

theorem spin_transition_velocity (a b : Y) (f : ℝ→Y) (x : ℝ) (cf : ContinuousAt f x)
    (ha : f x∈(chartAt ℂ a).source) (hb : f x∈(chartAt ℂ b).source)
    {v : ℂ} (df : HasDerivAt (chartAt ℂ a ∘ f) v x) :
    HasDerivAt (chartAt ℂ b ∘ f) (deriv (chartAt ℂ b ∘ (chartAt ℂ a).symm) (chartAt ℂ a (f x))*v) x := by
  let e := chartAt ℂ a
  let h := chartAt ℂ b
  let tr := h ∘ e.symm
  have ds : DifferentiableAt ℂ tr (e (f x)) := (spin_transition_holomorphic a b _ ha hb).differentiableAt (by simp)
  have dc := (ds.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x df
  have dg : HasDerivAt (tr ∘ (e ∘ f)) (deriv tr (e (f x))*v) x := by
    convert dc using 1
    rw [ContinuousLinearMap.coe_restrictScalars',fderiv_eq_deriv_mul]
  apply dg.congr_of_eventuallyEq
  filter_upwards [cf (e.open_source.mem_nhds ha)] with t ht
  change h (f t)=h (e.symm (e (f t)))
  rw [e.left_inv ht]

def spinNormalVelocity (u : C(OrientationCircle,Y)) (c : Y→ℂ) : OrientationCircle→ℂ := by
  let g := fun t : ℝ=>c (u (t:OrientationCircle))
  have p : Function.Periodic g 1 := by intro t;simp [g]
  have dp : Function.Periodic (deriv g) 1 := by
    intro t
    calc
      deriv g (t+1) = deriv (fun s=>g (s+1)) t := (deriv_comp_add_const ..).symm
      _ = _ := by rw [show (fun s=>g (s+1))=g from funext p]
  exact dp.lift

omit [IsManifold 𝓘(ℂ) ω Y] [ChartedSpace ℂ Y] in
theorem spinNormalVelocity_real (u : C(OrientationCircle,Y)) (c : Y→ℂ) (t : ℝ) :
    spinNormalVelocity u c (t:OrientationCircle)=deriv (c ∘ circleRealParameter u) t := rfl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_transition_velocity
