import TwoAxisHelicoid.PaperMultiplierCotangentSquare
import TwoAxisHelicoid.ComplexManifoldRealSmooth

/-! Definition-Proposition 8.5(3): the actual multiplier line and its actual
cotangent-valued square satisfy the smooth, fiber-preserving, surjective,
complex-quadratic conditions of Definition 8.1(1). This construction does not
replace or assert the general homology and Arf statements of Lemma 8.2. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold

variable (L : PeriodPair) (χ : L.lattice →+ ZMod 2)

theorem multiplierSpinCotangentMap_smooth :
    ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ))
      (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ →L[ℂ] ℂ)) ∞ (multiplierSpinCotangentMap L χ) := by
  exact (complex_contMDiff_bundle_real (multiplierSpinCotangentMap_analytic L χ)).of_le
    (show (∞ : ℕ∞ω) ≤ ω by simp)

/-- All the square-map conditions in the paper, for the constructed line
bundle and the genuine cotangent bundle on the compact complex torus. -/
theorem multiplier_line_spin_structure :
    (∀ q : PeriodTorus L, Module.finrank ℂ ((analyticMultiplierBundleCore L χ).Fiber q)=1) ∧
    ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ))
      (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ →L[ℂ] ℂ)) ∞ (multiplierSpinCotangentMap L χ) ∧
    Function.Surjective (multiplierSpinCotangentMap L χ) ∧
    (∀ v : (analyticMultiplierBundleCore L χ).TotalSpace,
      (multiplierSpinCotangentMap L χ v).1=v.1) ∧
    (∀ (q : PeriodTorus L) (v : (analyticMultiplierBundleCore L χ).Fiber q) (a : ℂ),
      (multiplierSpinCotangentMap L χ ⟨q,a • v⟩).2 =
        a^2 • (multiplierSpinCotangentMap L χ ⟨q,v⟩).2) := by
  refine ⟨?_,multiplierSpinCotangentMap_smooth L χ,multiplierSpinCotangentMap_surjective L χ,
    multiplierSpinCotangentMap_fiber_preserving L χ,multiplierSpinCotangentMap_homogeneous L χ⟩
  intro q
  rw [← (multiplierBundleFiberEquiv L χ q).finrank_eq]
  exact multiplierLineFiber_finrank L χ q

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.multiplierSpinCotangentMap_smooth
#print axioms TwoAxisHelicoid.Paper.multiplier_line_spin_structure
