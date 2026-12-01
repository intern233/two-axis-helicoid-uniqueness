import TwoAxisHelicoid.PaperStandardStatements
import Mathlib.Analysis.Complex.Conformal

/-! The conjugate Riemann surface structure, constructed as an actual
charted space with holomorphic transition maps. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter
open scoped Topology ContDiff Manifold ComplexConjugate
set_option maxHeartbeats 1000000

theorem paper_double_conjugate_differentiableAt {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f (conj z)) :
    DifferentiableAt ℂ (fun w => conj (f (conj w))) z := by
  have hd := conjCLE.hasFDerivAt.comp z
    ((hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp z conjCLE.hasFDerivAt)
  apply differentiableAt_complex_iff_differentiableAt_real.mpr
  refine ⟨hd.differentiableAt,?_⟩
  change (fderiv ℝ (conjCLE ∘ f ∘ conj) z) I=I • (fderiv ℝ (conjCLE ∘ f ∘ conj) z) 1
  rw [hd.fderiv]
  change conj (conj I*deriv f (conj z))=I • conj (conj 1*deriv f (conj z))
  simp [smul_eq_mul]

@[instance_reducible] def paperConjugateAtlas {Y : Type*} [TopologicalSpace Y] (S : ChartedSpace ℂ Y) :
    ChartedSpace ℂ Y := by
  letI := S
  exact
    { atlas := {e | ∃ a∈atlas ℂ Y,e=a.transHomeomorph conjCLE.toHomeomorph}
      chartAt y := (chartAt ℂ y).transHomeomorph conjCLE.toHomeomorph
      mem_chart_source y := mem_chart_source ℂ y
      chart_mem_atlas y := ⟨chartAt ℂ y,chart_mem_atlas ℂ y,rfl⟩ }

theorem paperConjugateAtlas_isManifold {Y : Type*} [TopologicalSpace Y]
    (S : ChartedSpace ℂ Y) (hS : @IsManifold ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ,ℂ) ω Y _ S) :
    letI := paperConjugateAtlas S
    IsManifold 𝓘(ℂ,ℂ) ω Y := by
  let _ := S
  let _ := hS
  have old (a b : OpenPartialHomeomorph Y ℂ) (ha : a∈atlas ℂ Y) (hb : b∈atlas ℂ Y)
      {z : ℂ} (hz : z∈(a.symm.trans b).source) : DifferentiableAt ℂ (a.symm.trans b) z := by
    have hh := (contDiffGroupoid ω 𝓘(ℂ,ℂ)).compatible ha hb
    have hc : ContDiffOn ℂ ω (a.symm.trans b) (a.symm.trans b).source := by
      simpa [contDiffPregroupoid] using hh.1
    exact (hc.contDiffAt ((a.symm.trans b).open_source.mem_nhds hz)).differentiableAt (by simp)
  let _ := paperConjugateAtlas S
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ z hz
  let e := (a.transHomeomorph conjCLE.toHomeomorph).symm.trans
    (b.transHomeomorph conjCLE.toHomeomorph)
  have hd : DifferentiableOn ℂ e e.source := by
    intro w hw
    have hw' : conj w∈(a.symm.trans b).source := hw
    exact (paper_double_conjugate_differentiableAt (old a b ha hb hw')).differentiableWithinAt
  exact (hd.analyticAt (e.open_source.mem_nhds hz.1)).contDiffAt.contDiffWithinAt

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paperConjugateAtlas_isManifold
