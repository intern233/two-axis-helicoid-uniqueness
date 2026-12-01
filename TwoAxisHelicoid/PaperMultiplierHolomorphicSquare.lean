import TwoAxisHelicoid.PaperMultiplierCotangentSquare
import TwoAxisHelicoid.ContinuousHolomorphicSquareManifold

/-! The literal square criterion for holomorphic sections, including their
zeros. This identifies the existing quotient line's holomorphic structure
with the square-map criterion in Definition 8.1(3), for this actual bundle. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold

variable (L : PeriodPair) (χ : L.lattice →+ ZMod 2)

/-- A continuous local section of the multiplier line is holomorphic
exactly when its actual cotangent-valued square is holomorphic. No
nonvanishing assumption on the section is used. -/
theorem multiplier_section_holomorphic_iff_square
    (S : ∀ q : PeriodTorus L, (analyticMultiplierBundleCore L χ).Fiber q)
    (q : PeriodTorus L)
    (hc : ∀ᶠ b in 𝓝 q, ContinuousAt
      (fun x => (⟨x,S x⟩ : (analyticMultiplierBundleCore L χ).TotalSpace)) b) :
    ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun x => (⟨x,S x⟩ : (analyticMultiplierBundleCore L χ).TotalSpace)) q ↔
    ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω
      (fun x => multiplierSpinCotangentMap L χ ⟨x,S x⟩) q := by
  constructor
  · intro hs
    exact (multiplierSpinCotangentMap_analytic L χ).contMDiffAt.comp q hs
  · intro hs
    let e := (analyticMultiplierBundleCore L χ).localTriv q
    let f : PeriodTorus L → ℂ := fun b => (e ⟨b,S b⟩).2
    have continuousF : ∀ᶠ b in 𝓝 q, ContinuousAt f b := by
      filter_upwards [hc,(chartAt ℂ q).open_source.mem_nhds (mem_chart_source ℂ q)] with b hb hb'
      have inside : (⟨b,S b⟩ : (analyticMultiplierBundleCore L χ).TotalSpace)∈e.source := by
        apply e.mem_source.mpr
        exact hb'
      have comp : ContinuousAt (fun x : PeriodTorus L =>
          e (⟨x,S x⟩ : (analyticMultiplierBundleCore L χ).TotalSpace)) b := by
        apply ContinuousAt.comp (f := fun x : PeriodTorus L =>
          (⟨x,S x⟩ : (analyticMultiplierBundleCore L χ).TotalSpace))
        · exact e.continuousAt inside
        · exact hb
      exact comp.snd
    have coeff : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
        (fun b => (multiplierSpinCotangentMap L χ ⟨b,S b⟩).2 (1:ℂ)) q :=
      ((ContinuousLinearMap.apply ℂ ℂ (1:ℂ)).contDiff.contMDiff.contMDiffAt).comp q
        (contMDiffAt_snd.comp q ((torusCotangentToProduct_analytic L).contMDiffAt.comp q hs))
    have equal : (fun b => f b^2) =
        fun b => (multiplierSpinCotangentMap L χ ⟨b,S b⟩).2 (1:ℂ) := by
      funext b
      change ((e ⟨b,S b⟩).2 : ℂ)^2 = (show ℂ from S b)^2*1
      rw [mul_one]
      exact multiplier_bundle_local_square L χ q ⟨b,S b⟩
    rw [← equal] at coeff
    have analytic := contMDiffAt_of_continuous_square continuousF coeff
    rw [Bundle.contMDiffAt_section]
    exact analytic

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.multiplier_section_holomorphic_iff_square
