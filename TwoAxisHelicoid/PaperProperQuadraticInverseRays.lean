import TwoAxisHelicoid.PaperInversePoleRayAmplitude
import TwoAxisHelicoid.PaperQuadraticVerticalEscape

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Filter Set Topology Complex

/-- An actual inverse power ray of a quadratic Gauss pole cannot point
vertically in the complex height plane of a proper immersion. -/
theorem quadratic_inverse_ray_has_nonzero_real_direction {U : Set ℂ}
    (X : ℂ → Fin 3 → ℝ) (G f k : ℂ → ℂ) (ak : AnalyticAt ℂ k 0)
    (k0 : k 0=0) (f0 : f 0=0) (dk : deriv k 0 ≠ 0)
    (right : ∀ᶠ u in 𝓝 (0:ℂ), f (k u)=u)
    (pole : ∀ᶠ z in 𝓝[≠] (0:ℂ), G z⁻¹ = ((f z)^2)⁻¹)
    (b : ℂ) (nb : b ≠ 0) {a : ℝ} (na : a ≠ 0) (phase : (b^2)⁻¹=(a:ℂ)*I)
    (exterior : ∀ᶠ z in 𝓝[≠] (0:ℂ), z⁻¹ ∈ U)
    (height : ∀ z ∈ U, X z 2=z.re)
    (data : ∀ z ∈ U, HasFDerivAt X
      (nullRealDerivative (weierstrassTriple (exp (G z)) 1)) z)
    (escape : Tendsto (fun z : ℂ => ‖X z⁻¹‖) (𝓝[≠] (0:ℂ)) atTop) :
    ((b*deriv k 0)⁻¹).re ≠ 0 := by
  intro vertical
  obtain ⟨A,an,a0,amplitude⟩ := inverse_simple_chart_ray_amplitude ak k0 dk b nb
  let p := fun t : ℝ => (k (b*((t:ℂ)⁻¹)))⁻¹
  let Ar := fun t : ℝ => A (t:ℂ)
  have atArg : AnalyticAt ℝ A (ofRealCLM (0:ℝ)) := by simpa using (an.restrictScalars (𝕜:=ℝ))
  have ar : AnalyticAt ℝ Ar 0 := atArg.comp (ofRealCLM.analyticAt 0)
  have rc : Tendsto (fun t : ℝ => (t:ℂ)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero
  have qlim : Tendsto (fun t : ℝ => b*(t:ℂ)⁻¹) atTop (𝓝 0) := by simpa using rc.const_mul b
  have kn : ∀ᶠ t : ℝ in atTop, k (b*(t:ℂ)⁻¹) ≠ 0 := by
    filter_upwards [qlim.eventually right,eventually_gt_atTop (0:ℝ)] with t inv pos eq
    exact mul_ne_zero nb (inv_ne_zero (ofReal_ne_zero.mpr pos.ne'))
      ((inv.symm.trans (congrArg f eq)).trans f0)
  have peak : Tendsto (fun t : ℝ => k (b*(t:ℂ)⁻¹)) atTop (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,kn⟩
    simpa only [Function.comp_def,k0] using ak.continuousAt.tendsto.comp qlim
  have inside := peak.eventually exterior
  have form : ∀ᶠ t in atTop, p t=(t:ℂ)*Ar t⁻¹ := by
    filter_upwards [rc.eventually amplitude] with t eq
    simpa [p,Ar] using eq
  have exactPhase : ∀ᶠ t in atTop, G (p t)=((a*t^2:ℝ):ℂ)*I := by
    filter_upwards [peak.eventually pole, qlim.eventually right] with t h inv
    change G (p t)=_ at h
    rw [h,inv,mul_pow,mul_inv_rev,phase,←inv_pow,inv_inv]
    push_cast
    ring
  apply proper_height_exterior_excludes_vertical_quadratic_ray ar
    (by simpa [Ar,a0] using inv_ne_zero (mul_ne_zero nb dk))
    (by simpa [Ar,a0] using vertical) form na _ (inside.mono fun t h => height (p t) h) escape
  filter_upwards [inside,exactPhase] with t h eq
  rw [←eq]
  exact data (p t) h

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.quadratic_inverse_ray_has_nonzero_real_direction
