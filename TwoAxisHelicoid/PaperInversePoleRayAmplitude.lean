import TwoAxisHelicoid.PaperInversePoleGaussRays
import Mathlib.Analysis.Analytic.Order

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex

/-- The leading coefficient of a pole is fixed by the derivative of its
inverse power coordinate. This links the actual ray direction and the
leading exterior logarithmic Gauss derivative. -/
theorem inverse_pole_leading_coefficient (m : ℕ) (f k G A : ℂ → ℂ)
    (ak : AnalyticAt ℂ k 0) (ca : ContinuousAt A 0) (k0 : k 0 = 0) (f0 : f 0 = 0)
    (inv : ∀ᶠ u in 𝓝 (0:ℂ), f (k u) = u)
    (one : ∀ᶠ z in 𝓝[≠] (0:ℂ), G z⁻¹ = ((f z)^m)⁻¹)
    (two : ∀ᶠ z in 𝓝[≠] (0:ℂ), G z⁻¹ = (z⁻¹)^m*A z) :
    A 0 = (deriv k 0)^m := by
  have ri := inv.filter_mono (nhdsWithin_le_nhds (s:={(0:ℂ)}ᶜ))
  have kz : Tendsto k (𝓝[≠] (0:ℂ)) (𝓝 (0:ℂ)) := by
    simpa only [k0] using ak.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ))
  have pk : Tendsto k (𝓝[≠] (0:ℂ)) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨kz,?_⟩
    filter_upwards [ri,self_mem_nhdsWithin] with u r ne eq
    exact ne ((r.symm.trans (congrArg f eq)).trans f0)
  have agree : (fun u => A (k u)) =ᶠ[𝓝[≠] (0:ℂ)] fun u => (k u/u)^m := by
    filter_upwards [pk.eventually one,pk.eventually two,ri,pk.eventually self_mem_nhdsWithin,
      self_mem_nhdsWithin] with u h h' r kn un
    rw [r] at h
    have eq := h'.symm.trans h
    have nk : k u ≠ 0 := kn
    calc
      A (k u) = (k u)^m * ((k u)⁻¹ ^m * A (k u)) := by rw [←mul_assoc,←mul_pow,mul_inv_cancel₀ nk,one_pow,one_mul]
      _ = _ := by rw [eq,div_pow,div_eq_mul_inv]
  have slopeLim : Tendsto (fun u : ℂ => k u/u) (𝓝[≠] (0:ℂ)) (𝓝 (deriv k 0)) := by
    exact ak.differentiableAt.hasDerivAt.tendsto_slope.congr fun u => by simp [slope_def_field,k0]
  exact tendsto_nhds_unique ((ca.tendsto.comp kz).congr' agree) (slopeLim.pow m)

/-- The original complex height along an inverse-coordinate ray is the
reciprocal ray parameter times a holomorphic unit, with the exact leading
vector measured in the original height plane. -/
theorem inverse_simple_chart_ray_amplitude {k : ℂ → ℂ} (ak : AnalyticAt ℂ k 0)
    (k0 : k 0 = 0) (dk : deriv k 0 ≠ 0) (b : ℂ) (nb : b ≠ 0) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ A 0 = (b*deriv k 0)⁻¹ ∧
      ∀ᶠ u in 𝓝 (0:ℂ), (k (b*u))⁻¹=u⁻¹*A u := by
  obtain ⟨V,av,nv,fac⟩ := (ak.analyticOrderAt_eq_natCast (n:=1)).mp
    (ak.analyticOrderAt_eq_one_of_zero_deriv_ne_zero k0 dk)
  have factor : k =ᶠ[𝓝 (0:ℂ)] fun z => z*V z := by
    change ∀ᶠ u in 𝓝 (0:ℂ), k u = u*V u
    simpa only [sub_zero,pow_one,smul_eq_mul] using fac
  have d : deriv k 0 = V 0 := by
    have h := (hasDerivAt_id (0:ℂ)).mul av.differentiableAt.hasDerivAt
    simpa using (h.congr_of_eventuallyEq factor).deriv
  let A := fun u : ℂ => (b*V (b*u))⁻¹
  have arg : AnalyticAt ℂ (fun u : ℂ => b*u) 0 := analyticAt_const.mul analyticAt_id
  have av' : AnalyticAt ℂ V (b*0) := by simpa using av
  refine ⟨A,(analyticAt_const.mul (av'.comp arg)).inv (by simpa using mul_ne_zero nb nv),?_,?_⟩
  · simp [A,d]
  · have argLim : Tendsto (fun u : ℂ => b*u) (𝓝 0) (𝓝 0) := by
      simpa using arg.continuousAt.tendsto
    filter_upwards [argLim.eventually factor] with u eq
    rw [eq]
    dsimp [A]
    ring

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.inverse_pole_leading_coefficient
#print axioms TwoAxisHelicoid.Paper.inverse_simple_chart_ray_amplitude
