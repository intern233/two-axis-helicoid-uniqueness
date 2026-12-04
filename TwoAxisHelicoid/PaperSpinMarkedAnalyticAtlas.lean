import TwoAxisHelicoid.PaperSpinPhysicalHolomorphicTransitions

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Manifold ContDiff

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {F : X→Z}

structure SpinMarkedHolomorphicCover (F : X→Z) where
  patch : X → SpinMarkedSurfacePatch F
  center : ∀ x, (patch x).center=x
  source_transition : ∀ x y u, u∈((patch x).sourceChange (patch y)).source →
    DifferentiableAt ℂ ((patch x).sourceChange (patch y)) u
  target_transition : ∀ x y u, u∈((patch x).targetChange (patch y)).source →
    ∃ v≠0, HasDerivAt ((patch x).targetChange (patch y)) v u

variable (S : SpinMarkedHolomorphicCover F)

def SpinMarkedHolomorphicCover.member (t : ℝ) (e : OpenPartialHomeomorph X ℂ) : Prop :=
  ∃ (x : X) (p : ℝ) (W : SpinPhysicalChartWindow (S.patch x) p) (ht : t∈W.time), e = W.chart ⟨t,ht⟩

theorem SpinMarkedHolomorphicCover.covers {t : ℝ} (ht : t∈Icc 0 1) (x : X) :
    ∃ e, S.member t e ∧ x∈e.source := by
  obtain ⟨W⟩ := spinPhysicalChartWindow_exists (S.patch x) ht
  refine ⟨W.chart ⟨t,W.center_time⟩,⟨x,t,W,W.center_time,rfl⟩,W.physical_in_source _ ?_⟩
  simpa only [S.center] using W.center_inside

@[instance_reducible] def SpinMarkedHolomorphicCover.atlas {t : ℝ} (ht : t∈Icc 0 1) : ChartedSpace ℂ X where
  atlas := {e | S.member t e}
  chartAt x := (S.covers ht x).choose
  mem_chart_source x := (S.covers ht x).choose_spec.2
  chart_mem_atlas x := (S.covers ht x).choose_spec.1

theorem SpinMarkedHolomorphicCover.transition {t : ℝ} (ht : t∈Icc 0 1) {e f : OpenPartialHomeomorph X ℂ}
    (he : S.member t e) (hf : S.member t f) (z : ℂ) (hz : z∈(e.symm.trans f).source) :
    DifferentiableAt ℂ (e.symm.trans f) z := by
  obtain ⟨x,p,W,hW,rfl⟩ := he
  obtain ⟨y,q,V,hV,rfl⟩ := hf
  exact W.holomorphic_change V ht hW hV (S.source_transition x y) (S.target_transition x y) z hz

theorem SpinMarkedHolomorphicCover.analytic {t : ℝ} (ht : t∈Icc 0 1) :
    let _ := S.atlas ht
    IsManifold 𝓘(ℂ,ℂ) ω X := by
  let _ := S.atlas ht
  apply isManifold_of_contDiffOn
  intro e f he hf z hz
  have d : DifferentiableOn ℂ (e.symm.trans f) (e.symm.trans f).source :=
    fun w hw => (S.transition ht he hf w hw).differentiableWithinAt
  exact (d.analyticAt ((e.symm.trans f).open_source.mem_nhds hz.1)).contDiffAt.contDiffWithinAt

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinMarkedHolomorphicCover.analytic
