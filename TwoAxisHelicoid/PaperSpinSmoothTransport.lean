import TwoAxisHelicoid.PaperQuadraticLineSmoothEquiv
import TwoAxisHelicoid.PaperComplexVectorBundleReal
import TwoAxisHelicoid.PaperSpinAnalyticTransport

/-! Every actual smooth torus spin line is smoothly isomorphic to its
multiplier model, in the original fiber-bundle atlas. Together with the
transported analytic atlas this gives the required smooth compatibility. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1800000

variable (L : PeriodPair)

private theorem complex_bundle_scalar_real {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ModelProd ℂ ℂ) M] {f : M → ℂ}
    (h : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) ω f) :
    ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,ℂ) ∞ f := by
  intro x
  obtain ⟨hc,hd⟩ := contMDiffAt_iff.mp (h x)
  exact contMDiffAt_iff.mpr ⟨hc,(hd.restrict_scalars ℝ).of_le le_top⟩

variable (E : PeriodTorus L → Type*)
  [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]

variable (μ : Bundle.TotalSpace ℂ E → TorusCotangentTotal L)
  (hμ : ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ))
    (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ →L[ℂ] ℂ)) ∞ μ)

omit [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [∀ b,Module ℝ (E b)] [VectorBundle ℂ ℂ E] in
include hμ in
theorem torusSpinSquareCoefficient_smooth :
    ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,ℂ) ∞ (torusSpinSquareCoefficient L E μ) := by
  have ht := (complex_contMDiff_bundle_real (torusCotangentToProduct_analytic L)).of_le
    (show (∞ : ℕ∞ω)≤ω from le_top)
  have hc := contMDiff_snd.comp (ht.comp hμ)
  have he := ((ContinuousLinearMap.apply ℂ ℂ (1:ℂ)).contDiff (n:=∞) |>.restrict_scalars ℝ).contMDiff
  exact he.comp hc

include hμ in
theorem torus_spin_line_model_smooth_exists
    (hbase : ∀ v : Bundle.TotalSpace ℂ E,(μ v).1=v.1)
    (hhom : ∀ (b : PeriodTorus L) (a : ℂ) (v : E b),
      (show ℂ →L[ℂ] ℂ from (μ ⟨b,a • v⟩).2)=
        a^2 • (show ℂ →L[ℂ] ℂ from (μ ⟨b,v⟩).2))
    (hsurj : Function.Surjective μ) :
    ∃ χ : L.lattice →+ ZMod 2,
      ∃ G : (analyticMultiplierBundleCore L χ).TotalSpace ≃ₜ Bundle.TotalSpace ℂ E,
        (∀ b,∃ g : (analyticMultiplierBundleCore L χ).Fiber b ≃ₗ[ℂ] E b,
          ∀ v : (analyticMultiplierBundleCore L χ).Fiber b,G ⟨b,v⟩=⟨b,g v⟩) ∧
        (∀ v,μ (G v)=multiplierSpinCotangentMap L χ v) ∧
        ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ G ∧
        ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞ G.symm := by
  obtain ⟨χ,G,hG,hμG⟩ := torus_spin_line_model_exists L E μ hμ.continuous hbase hhom hsurj
  let Q := multiplierQuadraticCoefficient L χ
  let P := torusSpinSquareCoefficient L E μ
  have hQ : ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,ℂ) ∞ Q :=
    complex_bundle_scalar_real (multiplier_bundle_square_analytic L χ)
  have hP := torusSpinSquareCoefficient_smooth L E μ hμ
  have hQhom := multiplierQuadraticCoefficient_homogeneous L χ
  have hPhom := torusSpinSquareCoefficient_homogeneous L E μ hhom
  have hQsurj := multiplierQuadraticCoefficient_surjective L χ
  have hPsurj := torusSpinSquareCoefficient_fiber_surjective L E μ hbase hsurj
  have hPG : ∀ v,P (G v)=Q v := by
    intro v
    have h := congrArg (fun x : TorusCotangentTotal L => (show ℂ →L[ℂ] ℂ from x.2) 1) (hμG v)
    change (show ℂ →L[ℂ] ℂ from (μ (G v)).2) 1=(show ℂ from v.2)^2
    change (show ℂ →L[ℂ] ℂ from (μ (G v)).2) 1=(show ℂ from v.2)^2*1 at h
    simpa only [mul_one] using h
  refine ⟨χ,G,hG,hμG,?_,?_⟩
  · exact quadraticLineEquiv_contMDiff 𝓘(ℝ,ℂ) (analyticMultiplierBundleCore L χ).Fiber E
      Q P hQ hP hQhom hPhom hQsurj hPsurj G hG hPG
  · exact quadraticLineEquiv_symm_contMDiff 𝓘(ℝ,ℂ) (analyticMultiplierBundleCore L χ).Fiber E
      Q P hQ hP hQhom hPhom hQsurj hPsurj G hG hPG

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.torus_spin_line_model_smooth_exists
