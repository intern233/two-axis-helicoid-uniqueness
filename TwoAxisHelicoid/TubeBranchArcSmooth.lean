import TwoAxisHelicoid.TubeBranchRoot
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Smoothness tools for the double curves (preparation of the Osserman glue)

The fold chart that `fold_rounding_competitor` consumes (study §4.16(b), §4.18) needs the double
arcs to be C², so that they can be straightened. Two building blocks:

* `branchRootCoordinate_contDiffAt`: the root coordinate `ζ` is C^∞ away from the branch point.
  The inverse `ψ = ζ⁻¹` is then C^∞ away from `0`, by `ContDiffAt.to_localInverse`.
* `implicit_zero_curve_contDiffAt`: a continuous curve of zeros `t ↦ θ t` of a C^∞ function
  `f(t, θ)` with `∂_θ f ≠ 0` is C^∞. This is the implicit function theorem through the local
  inverse of `(t, θ) ↦ (t, f(t, θ))`, and uniqueness comes for free from its local injectivity.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology
open scoped Topology ContDiff

/-- **The root coordinate is smooth away from the branch point.** -/
theorem branchRootCoordinate_contDiffAt {F : ℂ → ℂ} {z₀ z : ℂ} {m : ℕ} (hz : z ≠ z₀)
    (smooth : ContDiffAt ℝ ∞ F z) (slit : 1 + branchRootError F z₀ m z ∈ slitPlane) :
    ContDiffAt ℝ ∞ (branchRootCoordinate F z₀ m) z := by
  have hp : ContDiffAt ℝ ∞ (fun w : ℂ => (w - z₀) ^ (m + 1)) z :=
    (contDiffAt_id.sub contDiffAt_const).pow (m + 1)
  have hne : (z - z₀) ^ (m + 1) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz)
  have herr : ContDiffAt ℝ ∞ (branchRootError F z₀ m) z := by
    have product : ContDiffAt ℝ ∞
        (fun w => (F w - (w - z₀) ^ (m + 1)) * ((w - z₀) ^ (m + 1))⁻¹) z :=
      (smooth.sub hp).mul (hp.inv hne)
    exact product
  have hlog₀ : ContDiffAt ℝ ∞ log (1 + branchRootError F z₀ m z) :=
    ((analyticAt_clog slit).restrictScalars (𝕜 := ℝ)).contDiffAt
  have hinner : ContDiffAt ℝ ∞ (fun w => 1 + branchRootError F z₀ m w) z :=
    contDiffAt_const.add herr
  have hlog : ContDiffAt ℝ ∞ (fun w => log (1 + branchRootError F z₀ m w)) z :=
    ContDiffAt.comp (g := Complex.log) (f := fun w => 1 + branchRootError F z₀ m w) z hlog₀ hinner
  have whole : ContDiffAt ℝ ∞
      (fun w => (w - z₀) * exp (((m : ℂ) + 1)⁻¹ * log (1 + branchRootError F z₀ m w))) z :=
    (contDiffAt_id.sub contDiffAt_const).mul ((contDiffAt_const.mul hlog).cexp)
  exact whole

/-- **A continuous curve of nondegenerate zeros of a smooth function is smooth.** -/
theorem implicit_zero_curve_contDiffAt {f : ℝ × ℝ → ℝ} {θ : ℝ → ℝ} {s₀ : ℝ}
    (smooth : ContDiffAt ℝ ∞ f (s₀, θ s₀)) {L : ℝ × ℝ →L[ℝ] ℝ}
    (derivative : HasFDerivAt f L (s₀, θ s₀)) (nonzero : L (0, 1) ≠ 0)
    (continuousθ : ContinuousAt θ s₀) (zero : ∀ᶠ t in 𝓝 s₀, f (t, θ t) = 0) :
    ContDiffAt ℝ ∞ θ s₀ := by
  set p₀ : ℝ × ℝ := (s₀, θ s₀) with hp₀
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, f p)
  have smoothΦ : ContDiffAt ℝ ∞ Φ p₀ := contDiffAt_fst.prodMk smooth
  let DΦ : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod L
  have hΦ : HasFDerivAt Φ DΦ p₀ := hasFDerivAt_fst.prodMk derivative
  have injective : Function.Injective DΦ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ zeroAB
    have h1 : a = 0 := congrArg Prod.fst zeroAB
    have h2 : L (a, b) = 0 := congrArg Prod.snd zeroAB
    subst h1
    have split : ((0 : ℝ), b) = b • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [split, map_smul, smul_eq_mul] at h2
    have hb : b = 0 := by
      rcases mul_eq_zero.mp h2 with hb | hL
      · exact hb
      · exact absurd hL nonzero
    rw [hb]
    rfl
  let A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (DΦ.toLinearMap.linearEquivOfInjective injective rfl).toContinuousLinearEquiv
  have coe : (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) = DΦ := ContinuousLinearMap.ext fun v => rfl
  have hΦA : HasFDerivAt Φ (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) p₀ := by rw [coe]; exact hΦ
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let G := smoothΦ.localInverse hΦA hn
  have smoothG : ContDiffAt ℝ ∞ G (Φ p₀) := smoothΦ.to_localInverse hΦA hn
  have left : ∀ᶠ p in 𝓝 p₀, G (Φ p) = p := (smoothΦ.hasStrictFDerivAt' hΦA hn).eventually_left_inverse
  have zero₀ : f p₀ = 0 := zero.self_of_nhds
  have Φp₀ : Φ p₀ = (s₀, 0) := by
    change (p₀.1, f p₀) = (s₀, 0)
    rw [zero₀]
  have path : ContinuousAt (fun t : ℝ => (t, θ t)) s₀ := continuousAt_id.prodMk continuousθ
  have nearPath : ∀ᶠ t in 𝓝 s₀, G (Φ (t, θ t)) = (t, θ t) := path.eventually left
  have agree : ∀ᶠ t in 𝓝 s₀, θ t = (G (t, 0)).2 := by
    filter_upwards [nearPath, zero] with t ht hz
    have value : Φ (t, θ t) = (t, 0) := by
      change ((t, θ t).1, f (t, θ t)) = (t, 0)
      rw [hz]
    rw [value] at ht
    rw [ht]
  have smoothCurve : ContDiffAt ℝ ∞ (fun t : ℝ => (G (t, 0)).2) s₀ := by
    have inner : ContDiffAt ℝ ∞ (fun t : ℝ => ((t, 0) : ℝ × ℝ)) s₀ :=
      contDiffAt_id.prodMk contDiffAt_const
    have smoothG' : ContDiffAt ℝ ∞ G ((fun t : ℝ => ((t, 0) : ℝ × ℝ)) s₀) := by
      show ContDiffAt ℝ ∞ G (s₀, 0)
      rw [← Φp₀]
      exact smoothG
    exact contDiffAt_snd.comp s₀ (smoothG'.comp s₀ inner)
  exact smoothCurve.congr_of_eventuallyEq agree

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.branchRootCoordinate_contDiffAt
#print axioms TwoAxisHelicoid.implicit_zero_curve_contDiffAt
