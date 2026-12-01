import TwoAxisHelicoid.PaperMultiplierSpinSquare
import TwoAxisHelicoid.PeriodTorusCotangentTrivialization

/-! The multiplier square map into the actual holomorphic cotangent bundle.
This identifies the concrete vector-bundle construction with its canonical
tensor square; no scalar surrogate for the cotangent bundle is used. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold TensorProduct

variable (L : PeriodPair) (χ : L.lattice →+ ZMod 2)

/-- The literal map μ:S→K on the actual vector and cotangent bundles. -/
def multiplierSpinCotangentMap : (analyticMultiplierBundleCore L χ).TotalSpace → TorusCotangentTotal L :=
  torusCotangentFromProduct L ∘ multiplierSpinSquareMap L χ

theorem multiplierSpinCotangentMap_analytic :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω
      (multiplierSpinCotangentMap L χ) :=
  (torusCotangentFromProduct_analytic L).comp (multiplierSpinSquare_analytic L χ)

theorem multiplierSpinCotangentMap_fiber_preserving
    (v : (analyticMultiplierBundleCore L χ).TotalSpace) :
    (multiplierSpinCotangentMap L χ v).1 = v.1 := rfl

theorem multiplierSpinCotangentMap_homogeneous (q : PeriodTorus L)
    (v : (analyticMultiplierBundleCore L χ).Fiber q) (a : ℂ) :
    (multiplierSpinCotangentMap L χ ⟨q,a • v⟩).2 =
      a^2 • (multiplierSpinCotangentMap L χ ⟨q,v⟩).2 :=
  multiplierSpinSquare_homogeneous L χ q v a

theorem multiplierSpinCotangentMap_surjective :
    Function.Surjective (multiplierSpinCotangentMap L χ) := by
  rintro ⟨q,f⟩
  obtain ⟨v,hv⟩ := multiplierSpinSquare_fiber_surjective L χ q f
  refine ⟨⟨q,v⟩,?_⟩
  change (⟨q,multiplierSpinSquareFiber L χ q v⟩ : TorusCotangentTotal L) = ⟨q,f⟩
  rw [hv]

/-- The actual μ is the earlier canonical tensor-square map applied to
v⊗v, independently of the chosen sign-cover sheet over q. -/
theorem multiplierSpinCotangentMap_tensor_square (q : PeriodTorus L)
    (v : multiplierLineFiber L χ q) (e : SignFiber L χ q) :
    (multiplierSpinCotangentMap L χ ⟨q,multiplierBundleFiberEquiv L χ q v⟩).2 =
      multiplierCanonicalSquare L χ q e (v ⊗ₜ v) := by
  let d : SignFiber L χ q :=
    ⟨latticeSignCoverMk L χ (multiplierChartLift L q q,0),multiplierChartLift_proj L q q⟩
  rw [multiplierCanonicalSquare_independent L χ q e d]
  apply ContinuousLinearMap.ext
  intro u
  change (v.1 d)^2*(show ℂ from u) = (show ℂ from u)*(v.1 d*v.1 d)
  ring

/-- In the genuine plane covering coordinate, μ is exactly w² dz. -/
theorem multiplierSpinCotangentMap_pullback (z : ℂ)
    (v : (analyticMultiplierBundleCore L χ).Fiber (periodTorusProjection L z)) (u : ℂ) :
    (multiplierSpinCotangentMap L χ ⟨periodTorusProjection L z,v⟩).2
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) (periodTorusProjection L) z u) = (show ℂ from v)^2*u :=
  multiplierSpinSquare_pullback L χ z v u

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.multiplierSpinCotangentMap_analytic
#print axioms TwoAxisHelicoid.Paper.multiplierSpinCotangentMap_surjective
#print axioms TwoAxisHelicoid.Paper.multiplierSpinCotangentMap_tensor_square
#print axioms TwoAxisHelicoid.Paper.multiplierSpinCotangentMap_pullback
