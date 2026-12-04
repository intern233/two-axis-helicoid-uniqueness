import TwoAxisHelicoid.PaperSpinMarkedAnalyticAtlas
import TwoAxisHelicoid.PaperSmoothPlanarRealTangent

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex Manifold Topology
open scoped Manifold ContDiff SmoothPlanarSpin
local notation "Cp" => 𝓘(ℂ,ℂ)
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold Cp ω X]

structure SpinReferenceAnalytic (e : OpenPartialHomeomorph X ℂ) : Prop where
  forward : ∀ x∈e.source, ContMDiffAt Cp Cp ω e x
  inverse : ∀ z∈e.target, ContMDiffAt Cp Cp ω e.symm z

omit [IsManifold Cp ω X] in
theorem SpinReferenceAnalytic.restrict {e : OpenPartialHomeomorph X ℂ} (h : SpinReferenceAnalytic e)
    (U : Set X) (hU : IsOpen U) : SpinReferenceAnalytic (e.restrOpen U hU) :=
  ⟨fun x hx=>h.forward x hx.1,fun z hz=>h.inverse z hz.1⟩

def spinCenteredReference (x : X) : OpenPartialHomeomorph X ℂ :=
  (chartAt ℂ x).trans (Homeomorph.subRight ((chartAt ℂ x) x)).toOpenPartialHomeomorph

omit [IsManifold Cp ω X] in
theorem spinCenteredReference_contains (x : X) : x∈(spinCenteredReference x).source :=
  ⟨mem_chart_source _ _,Set.mem_univ _⟩

omit [IsManifold Cp ω X] in
theorem spinCenteredReference_zero (x : X) : spinCenteredReference x x=0 := sub_self _

theorem spinCenteredReference_analytic (x : X) : SpinReferenceAnalytic (spinCenteredReference x) := by
  refine ⟨?_,?_⟩
  · intro y hy
    exact ((contDiff_id.sub contDiff_const : ContDiff ℂ ω (fun z : ℂ=>z-(chartAt ℂ x) x)).contMDiff.contMDiffAt).comp y
      ((contMDiffOn_chart (I:=Cp) (n:=ω) (x:=x)).contMDiffAt ((chartAt ℂ x).open_source.mem_nhds hy.1))
  · intro z hz
    exact ((contMDiffOn_chart_symm (I:=Cp) (n:=ω) (x:=x)).contMDiffAt ((chartAt ℂ x).open_target.mem_nhds hz.2)).comp z
      ((contDiff_id.add contDiff_const : ContDiff ℂ ω (fun z : ℂ=>z+(chartAt ℂ x) x)).contMDiff.contMDiffAt)

omit [IsManifold Cp ω X] in
theorem spinReferenceTransition {e f : OpenPartialHomeomorph X ℂ} (he : SpinReferenceAnalytic e)
    (hf : SpinReferenceAnalytic f) {z : ℂ} (hz : z∈(e.symm.trans f).source) :
    DifferentiableAt ℂ (e.symm.trans f) z := by
  have h := (hf.forward _ hz.2).comp z (he.inverse _ hz.1)
  exact (contMDiffAt_iff_contDiffAt.mp h).differentiableAt (by simp)

omit [IsManifold Cp ω X] in
theorem spinReferenceTransition_nonzero {e f : OpenPartialHomeomorph X ℂ} (he : SpinReferenceAnalytic e)
    (hf : SpinReferenceAnalytic f) {z : ℂ} (hz : z∈(e.symm.trans f).source) :
    ∃ d≠0, HasDerivAt (e.symm.trans f) d z := by
  let g := e.symm.trans f
  have h := (spinReferenceTransition he hf hz).hasDerivAt
  have hi := (spinReferenceTransition hf he (show g z∈(f.symm.trans e).source from g.map_source hz)).hasDerivAt
  have hc := hi.comp z h
  have eq : g.symm ∘ g =ᶠ[𝓝 z] id := Filter.Eventually.mono (g.open_source.mem_nhds hz) (fun _ hw=> g.left_inv hw)
  have D := hc.deriv
  change deriv (g.symm ∘ g) z = _ at D
  rw [eq.deriv_eq,deriv_id] at D
  refine ⟨_,?_,h⟩
  intro hn
  rw [hn,mul_zero] at D
  exact one_ne_zero D

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinReferenceTransition_nonzero
#print axioms TwoAxisHelicoid.Paper.spinCenteredReference_analytic
