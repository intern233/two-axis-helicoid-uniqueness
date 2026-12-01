import TwoAxisHelicoid.HolomorphicSpinSectionBundle
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! The square map of the literal holomorphic multiplier line bundle.
The target fibers are actual complex covectors on the compact torus. Their
trivialization by dz is justified by the derivative of the genuine quotient
charts, not by a formal name for the canonical bundle. This supplies the
fiberwise square-map part of Definition-Proposition 8.5(3). It does not
assert the general spin/H₁/Arf theorem of Lemma 8.2. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold TensorProduct

variable (L : PeriodPair) (χ : L.lattice →+ ZMod 2)

/-- The coefficient of a bundle vector squared is independent of the chosen
local trivialization, because the actual transition functions are signs. -/
theorem multiplier_bundle_local_square (i : PeriodTorus L)
    (v : (analyticMultiplierBundleCore L χ).TotalSpace) :
    (((analyticMultiplierBundleCore L χ).localTriv i v).2 : ℂ)^2 = (show ℂ from v.2)^2 := by
  change (paritySign (χ (multiplierChartShift L v.1 i v.1))*(show ℂ from v.2))^2 = _
  rw [mul_pow,paritySign_sq,one_mul]

/-- The square coefficient is a holomorphic function on the entire total
space, including the zero section; it is not merely defined away from zeros. -/
theorem multiplier_bundle_square_analytic :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) ω
      (fun v : (analyticMultiplierBundleCore L χ).TotalSpace => (show ℂ from v.2)^2) := by
  intro v
  have h : ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (id : (analyticMultiplierBundleCore L χ).TotalSpace → _) v := contMDiffAt_id
  have hc := (Bundle.contMDiffAt_totalSpace.mp h).2
  have hp := hc.pow 2
  change ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) ω
    (fun w => (((analyticMultiplierBundleCore L χ).localTriv v.1 w).2 : ℂ)^2) v at hp
  have eq : (fun w : (analyticMultiplierBundleCore L χ).TotalSpace =>
      (((analyticMultiplierBundleCore L χ).localTriv v.1 w).2 : ℂ)^2) = fun w => (show ℂ from w.2)^2 :=
    funext (multiplier_bundle_local_square L χ v.1)
  rwa [eq] at hp

/-- w ↦ w² dz in the actual cotangent fiber. -/
def multiplierSpinSquareFiber (q : PeriodTorus L)
    (v : (analyticMultiplierBundleCore L χ).Fiber q) : TorusCanonicalFiber L q :=
  (show ℂ from v)^2 • ContinuousLinearMap.id ℂ ℂ

/-- The globally trivialized canonical bundle has actual complex covectors
as its second coordinate. -/
def multiplierSpinSquareMap (v : (analyticMultiplierBundleCore L χ).TotalSpace) :
    PeriodTorus L × (ℂ →L[ℂ] ℂ) :=
  (v.1,multiplierSpinSquareFiber L χ v.1 v.2)

theorem multiplierSpinSquare_fiber_preserving
    (v : (analyticMultiplierBundleCore L χ).TotalSpace) :
    (multiplierSpinSquareMap L χ v).1 = v.1 := rfl

theorem multiplierSpinSquare_homogeneous (q : PeriodTorus L)
    (v : (analyticMultiplierBundleCore L χ).Fiber q) (a : ℂ) :
    multiplierSpinSquareFiber L χ q (a • v) = a^2 • multiplierSpinSquareFiber L χ q v := by
  change (a*(show ℂ from v))^2 • ContinuousLinearMap.id ℂ ℂ = _
  rw [mul_pow,mul_smul]
  rfl

theorem multiplierSpinSquare_fiber_surjective (q : PeriodTorus L) :
    Function.Surjective (multiplierSpinSquareFiber L χ q) := by
  intro f
  have root : ∃ z : ℂ, z^2=f (1 : ℂ) := by
    by_cases h : f (1 : ℂ)=0
    · exact ⟨0,by simp [h]⟩
    · refine ⟨exp (log (f (1 : ℂ))/2),?_⟩
      rw [← exp_nat_mul]
      norm_num only [Nat.cast_ofNat]
      rw [show 2*(log (f (1 : ℂ))/2)=log (f (1 : ℂ)) by ring,exp_log h]
  obtain ⟨z,hz⟩ := root
  refine ⟨z,?_⟩
  apply ContinuousLinearMap.ext
  intro w
  change z^2*(show ℂ from w)=f w
  rw [hz,mul_comm]
  have hh := f.map_smul (show ℂ from w) (1 : ℂ)
  change f ((show ℂ from w)*1) = (show ℂ from w)*f (1 : ℂ) at hh
  exact hh.symm.trans (congrArg f (mul_one (show ℂ from w)))

theorem multiplierSpinSquare_surjective : Function.Surjective (multiplierSpinSquareMap L χ) := by
  rintro ⟨q,f⟩
  obtain ⟨v,hv⟩ := multiplierSpinSquare_fiber_surjective L χ q f
  exact ⟨⟨q,v⟩,Prod.ext rfl hv⟩

theorem multiplierSpinSquare_analytic :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ,ℂ →L[ℂ] ℂ)) ω
      (multiplierSpinSquareMap L χ) := by
  have base := Bundle.contMDiff_proj (IB := 𝓘(ℂ)) (𝕜 := ℂ) (n := ω) (F := ℂ)
    (analyticMultiplierBundleCore L χ).Fiber
  have hc : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ,ℂ →L[ℂ] ℂ) ω
      (fun _ : (analyticMultiplierBundleCore L χ).TotalSpace => ContinuousLinearMap.id ℂ ℂ) :=
    contMDiff_const
  have fiber := (multiplier_bundle_square_analytic L χ).smul hc
  exact base.prodMk fiber

/-- Pullback by the genuine universal-cover derivative gives w² dz. -/
theorem multiplierSpinSquare_pullback (z : ℂ)
    (v : (analyticMultiplierBundleCore L χ).Fiber (periodTorusProjection L z)) (u : ℂ) :
    multiplierSpinSquareFiber L χ _ v
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) (periodTorusProjection L) z u) = (show ℂ from v)^2*u := by
  rw [(period_torus_projection_has_complex_mfderiv L z).mfderiv]
  rfl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.multiplierSpinSquare_analytic
#print axioms TwoAxisHelicoid.Paper.multiplierSpinSquare_surjective
#print axioms TwoAxisHelicoid.Paper.multiplierSpinSquare_pullback
