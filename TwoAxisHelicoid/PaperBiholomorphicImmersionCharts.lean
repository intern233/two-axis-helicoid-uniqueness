import TwoAxisHelicoid.PaperInducedAtlasHarmonic
import TwoAxisHelicoid.MaximalHarmonicImmersionChart

/-! Genuine biholomorphic parameter changes preserve the actual harmonic
regular immersion, starting with the original geometric paper surface. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology InnerProductSpace
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1800000

theorem harmonic_immersion_charts_biholomorphic {T M : Type*}
    [TopologicalSpace T] [TopologicalSpace M] [ChartedSpace ℂ T] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ,ℂ) ω T] [IsManifold 𝓘(ℂ,ℂ) ω M]
    (X : T ≃ₜ M) (hX : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω X)
    (hi : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω X.symm)
    {F : M → Fin 3 → ℝ} (charts : ∀ d∈atlas ℂ M,HarmonicImmersionChart F d)
    {c : OpenPartialHomeomorph T ℂ} (hc : c∈atlas ℂ T) :
    HarmonicImmersionChart (F ∘ X) c := by
  let d:=X.symm.toOpenPartialHomeomorph.trans c
  have cm : c∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω T := IsManifold.subset_maximalAtlas hc
  have target : d.target=c.target := homeomorph_chart_target X.symm c
  have dm : d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M := by
    apply d.mem_maximalAtlas_of_contMDiffOn
    · exact (contMDiffOn_of_mem_maximalAtlas cm).comp hi.contMDiffOn (fun _ hp => hp.2)
    · have h := hX.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas cm)
      rw [target]
      exact h
  have h := harmonic_immersion_chart_maximal charts dm
  have position : F ∘ d.symm=(F ∘ X) ∘ c.symm := rfl
  unfold HarmonicImmersionChart at h ⊢
  rw [target,position] at h
  exact h

theorem paper_biholomorphic_immersion_charts {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3}
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (normal : ContinuousOn N M) (unit : ∀ x∈M,‖N x‖=1)
    {T : Type*} [TopologicalSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ,ℂ) ω T] :
    letI:=S
    ∀ X : T ≃ₜ M,ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω X →
      ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω X.symm →
      ∀ c∈atlas ℂ T,HarmonicImmersionChart ((fun x : M => WithLp.ofLp (x:E3)) ∘ X) c := by
  let _:=S
  let _:=hS.1
  intro X hX hi c hc
  apply harmonic_immersion_charts_biholomorphic X hX hi _ hc
  intro d hd w hw
  obtain ⟨reg,hh⟩ := paper_induced_atlas_harmonic hM hS normal unit d hd
  exact ⟨fun j => ((hh w hw).1).comp_CLM (ContinuousLinearMap.proj j),(hh w hw).2,(reg w hw).2⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.harmonic_immersion_charts_biholomorphic
#print axioms TwoAxisHelicoid.Paper.paper_biholomorphic_immersion_charts
