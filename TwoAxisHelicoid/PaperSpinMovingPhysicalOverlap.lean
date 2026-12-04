import TwoAxisHelicoid.PaperSpinFinitePhysicalWindow

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric

attribute [local irreducible] spinCenteredPlaneChart

variable {X Z P : Type*} [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace P] {F : X→Z}
variable {A : SpinMarkedSurfacePatch F} {p : ℝ} (W : SpinPhysicalChartWindow A p)

theorem SpinPhysicalChartWindow.plane_joint :
    Continuous (fun v : W.time × ℂ => W.plane v.1 v.2) := by
  have k : Continuous (fun t : W.time => (⟨t.1,W.time_subset t.2⟩ : W.data.time)) := continuous_subtype_val.subtype_mk _
  let g (v : W.time × ℂ) : W.data.time × ℂ := (⟨v.1.1,W.time_subset v.1.2⟩,v.2)
  have cg : Continuous g := (k.comp continuous_fst).prodMk continuous_snd
  change Continuous ((fun v : W.data.time × ℂ => spinCenteredPlaneChart W.data.chart v.1 v.2) ∘ g)
  exact (spinCenteredPlaneChart_joint W.data.chart W.data.chart_joint).comp cg

theorem SpinPhysicalChartWindow.plane_inverse_joint :
    Continuous (fun v : W.time × ℂ => (W.plane v.1).symm v.2) := by
  have k : Continuous (fun t : W.time => (⟨t.1,W.time_subset t.2⟩ : W.data.time)) := continuous_subtype_val.subtype_mk _
  let g (v : W.time × ℂ) : W.data.time × ℂ := (⟨v.1.1,W.time_subset v.1.2⟩,v.2)
  have cg : Continuous g := (k.comp continuous_fst).prodMk continuous_snd
  change Continuous ((fun v : W.data.time × ℂ => (spinCenteredPlaneChart W.data.chart v.1).symm v.2) ∘ g)
  exact (spinCenteredPlaneChart_inverse_joint W.data.chart W.data.chart_joint W.data.inv_joint).comp cg

attribute [local irreducible] SpinPhysicalChartWindow.plane

variable {u : P→W.time} {x : P→X} {z : P→ℂ} {a : P}

theorem SpinPhysicalChartWindow.read_continuousAt (hu : ContinuousAt u a) (hx : ContinuousAt x a)
    (h : x a∈A.src.source) : ContinuousAt (fun t=>W.chart (u t) (x t)) a := by
  change ContinuousAt ((fun v : W.time × ℂ => W.plane v.1 v.2) ∘ fun t=>(u t,A.src (x t))) a
  exact W.plane_joint.continuousAt.comp (hu.prodMk ((A.src.continuousAt h).comp hx))

theorem SpinPhysicalChartWindow.inverse_continuousAt (hu : ContinuousAt u a) (hz : ContinuousAt z a)
    (h : z a∈closedBall 0 (2*W.radius)) : ContinuousAt (fun t=>(W.chart (u t)).symm (z t)) a := by
  change ContinuousAt (A.src.symm ∘ ((fun v : W.time × ℂ => (W.plane v.1).symm v.2) ∘ fun t=>(u t,z t))) a
  have h' : (W.plane (u a)).symm (z a) ∈ A.src.target := by unfold SpinPhysicalChartWindow.plane; exact (W.inverse_valid (u a) (z a) h).1
  let g (b : P) := (W.plane (u b)).symm (z b)
  have cg : ContinuousAt g a := W.plane_inverse_joint.continuousAt.comp (hu.prodMk hz)
  have ds : ContinuousAt A.src.symm (g a) := A.src.symm.continuousAt h'
  exact ds.comp cg

theorem SpinPhysicalChartWindow.persistent_source (hu : ContinuousAt u a) (hx : ContinuousAt x a)
    (h : x a∈(W.chart (u a)).source) : ∀ᶠ b in 𝓝 a, x b∈(W.chart (u b)).source := by
  have hs : ∀ᶠ b in 𝓝 a, x b∈A.src.source := hx (A.src.open_source.mem_nhds h.1)
  have hb : ∀ᶠ b in 𝓝 a, W.chart (u b) (x b)∈ball 0 (2*W.radius) := (W.read_continuousAt hu hx h.1) (isOpen_ball.mem_nhds h.2)
  exact hs.and hb

variable {Q : X→SpinMarkedSurfacePatch F} {center : X} (B : SpinFinitePhysicalWindow Q center p)

theorem SpinFinitePhysicalWindow.time_map (i : B.index) :
    Continuous (fun t : B.time => (⟨t.1,B.reads i t.2⟩ : (B.window i).time)) :=
  continuous_subtype_val.subtype_mk _

theorem SpinFinitePhysicalWindow.persistent (t : B.time) (i j : B.index) (z : ℂ)
    (h : z∈((B.chart t i).symm.trans (B.chart t j)).source) :
    ∀ᶠ q in 𝓝 t, z∈((B.chart q i).symm.trans (B.chart q j)).source := by
  have hc := (B.window i).inverse_continuousAt (B.time_map i).continuousAt
    (continuousAt_const (x:=t) (y:=z)) (ball_subset_closedBall h.1)
  have h' := (B.window j).persistent_source (B.time_map j).continuousAt hc h.2
  filter_upwards [h'] with b hb
  exact ⟨h.1,hb⟩

theorem SpinFinitePhysicalWindow.change_continuous (t : B.time) (i j : B.index) (z : ℂ)
    (h : z∈((B.chart t i).symm.trans (B.chart t j)).source) :
    ContinuousAt (fun q=> ((B.chart q i).symm.trans (B.chart q j)) z) t := by
  have hc := (B.window i).inverse_continuousAt (B.time_map i).continuousAt
    (continuousAt_const (x:=t) (y:=z)) (ball_subset_closedBall h.1)
  exact (B.window j).read_continuousAt (B.time_map j).continuousAt hc h.2.1

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinFinitePhysicalWindow.persistent
#print axioms TwoAxisHelicoid.Paper.SpinFinitePhysicalWindow.change_continuous
