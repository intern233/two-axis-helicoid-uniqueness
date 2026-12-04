import TwoAxisHelicoid.PaperSpinGlueCompactMapGerms
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology
open scoped ContDiff Manifold
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {X Y:Type} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y] [ChartedSpace ℂ Y]

def spinGoodChartSide (f:X→Y) (g:Y→X):Set X:={x|∀ᶠ z in 𝓝 x,ContMDiffAt Rp Rp ∞ f z} ∩ {x|g ∘ f=ᶠ[𝓝 x] id}

theorem spinGoodChartSide_open (f:X→Y) (g:Y→X):IsOpen (spinGoodChartSide f g):=
  (spin_eventually_smooth_open f).inter (spin_eventually_inverse_open (g ∘ f))

def spinGermChartSource (f:X→Y) (g:Y→X):Set X:=spinGoodChartSide f g ∩ f ⁻¹' spinGoodChartSide g f

theorem spinGermChartSource_open (f:X→Y) (g:Y→X):IsOpen (spinGermChartSource f g):=by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨a,b⟩
  have c:ContinuousAt f x:=((show ∀ᶠ z in 𝓝 x,ContMDiffAt Rp Rp ∞ f z from a.1).self_of_nhds).continuousAt
  filter_upwards [(spinGoodChartSide_open f g).mem_nhds a,c ((spinGoodChartSide_open g f).mem_nhds b)] with y fy gy using ⟨fy,gy⟩

def spinPartialMapFromGerms (f:X→Y) (g:Y→X):PartialDiffeomorph Rp Rp X Y ∞ where
  toFun:=f
  invFun:=g
  source:=spinGermChartSource f g
  target:=spinGermChartSource g f
  map_source':=by intro x h;refine ⟨h.2,?_⟩;change g (f x)∈spinGoodChartSide f g;rw [show g (f x)=x from h.1.2.self_of_nhds];exact h.1
  map_target':=by intro x h;refine ⟨h.2,?_⟩;change f (g x)∈spinGoodChartSide g f;rw [show f (g x)=x from h.1.2.self_of_nhds];exact h.1
  left_inv':=fun _ h=>h.1.2.self_of_nhds
  right_inv':=fun _ h=>h.1.2.self_of_nhds
  open_source:=spinGermChartSource_open f g
  open_target:=spinGermChartSource_open g f
  contMDiffOn_toFun:=fun _ h=>h.1.1.self_of_nhds.contMDiffWithinAt
  contMDiffOn_invFun:=fun _ h=>h.1.1.self_of_nhds.contMDiffWithinAt

theorem spinGood_side_from_chart (f:X→Y) (g:Y→X) (c:PartialDiffeomorph Rp Rp X Y ∞) {x:X}
    (hx:x∈c.source) (forward:f=ᶠ[𝓝 x] c) (backward:g=ᶠ[𝓝 (c x)] c.symm):x∈spinGoodChartSide f g:=by
  have sm:∀ᶠ z in 𝓝 x,ContMDiffAt Rp Rp ∞ f z:=by
    filter_upwards [c.open_source.mem_nhds hx,forward.eventually_nhds] with z hz eq
    exact ((c.contMDiffOn_toFun z hz).contMDiffAt (c.open_source.mem_nhds hz)).congr_of_eventuallyEq eq
  refine ⟨sm,?_⟩
  have cc:=c.toOpenPartialHomeomorph.continuousAt hx
  filter_upwards [forward,cc backward,c.open_source.mem_nhds hx] with z eq inv hz
  change g (c z)=c.symm (c z) at inv
  change g (f z)=z
  rw [eq,inv];exact c.left_inv hz

theorem spinGermChart_contains (f:X→Y) (g:Y→X) (c:PartialDiffeomorph Rp Rp X Y ∞) {x:X}
    (hx:x∈c.source) (forward:f=ᶠ[𝓝 x] c) (backward:g=ᶠ[𝓝 (c x)] c.symm):x∈(spinPartialMapFromGerms f g).source:=by
  refine ⟨spinGood_side_from_chart f g c hx forward backward,?_⟩
  change f x∈spinGoodChartSide g f
  rw [forward.self_of_nhds]
  apply spinGood_side_from_chart g f c.symm (c.map_source hx) backward
  change f=ᶠ[𝓝 (c.symm (c x))] (c:X→Y)
  rw [show c.symm (c x)=x from c.left_inv hx];exact forward

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinPartialMapFromGerms
#print axioms TwoAxisHelicoid.Paper.spinGermChart_contains
