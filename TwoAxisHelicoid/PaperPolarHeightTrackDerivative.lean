import TwoAxisHelicoid.PaperExteriorPolarDerivativeUnits
import TwoAxisHelicoid.PaperMixedHeightGaussJet

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex

/-- The entire fixed physical height track has the same leading derivative
in a polar blow-up. Both the center and the real parameter may vary. -/
theorem polar_height_track_scaled_derivative {ι : Type*} {l : Filter ι}
    (n : ℕ) {G B : ℂ → ℂ} (unit : ContinuousAt B 0)
    (polar : ∀ᶠ z in 𝓝[≠] (0:ℂ), deriv G z⁻¹ = (z⁻¹)^(n+1)*B z)
    {r : ι → ℝ} {w : ι → ℂ} {t : ι → ℝ} {v : ℂ} {q a : ℝ}
    (small : Tendsto r l (𝓝 0)) (nz : ∀ᶠ j in l, r j ≠ 0)
    (center : Tendsto (fun j => (r j : ℂ)*w j) l (𝓝 v)) (hv : v ≠ 0)
    (param : Tendsto t l (𝓝 q)) :
    let scale := fun j => a / (r j)^(n+1)
    let track := fun j => associateHeightTrack (w j) (scale j) (t j)
    Tendsto (fun j => (track j)⁻¹) l (𝓝[≠] (0:ℂ)) ∧
    Tendsto (fun j => ((scale j)⁻¹ • I)*deriv G (track j)) l
      (𝓝 ((I/(a:ℂ))*v^(n+1)*B 0)) := by
  intro scale track
  have rc : Tendsto (fun j => (r j : ℂ)) l (𝓝 0) := by
    simpa only [ofReal_zero,Function.comp_def] using (continuous_ofReal.continuousAt.tendsto.comp small)
  have tc : Tendsto (fun j => (t j : ℂ)) l (𝓝 (q:ℂ)) :=
    continuous_ofReal.continuousAt.tendsto.comp param
  have invScale (j : ι) : (((scale j)⁻¹ : ℝ) : ℂ) = (r j : ℂ)^(n+1)/(a:ℂ) := by
    change (((a/(r j)^(n+1))⁻¹ : ℝ):ℂ) = _
    push_cast
    rw [inv_div]
  have scaled : Tendsto (fun j => (r j : ℂ)*track j) l (𝓝 v) := by
    have rem := ((rc.mul tc).mul ((rc.pow (n+1)).div_const (a:ℂ))).mul_const I
    have lim := center.add rem
    convert lim using 1
    · funext j
      change (r j : ℂ)*(w j+t j • ((scale j)⁻¹ • I)) = _
      rw [Complex.real_smul,Complex.real_smul,invScale]
      ring
    · simp
  have notzero : ∀ᶠ j in l, track j ≠ 0 := by
    filter_upwards [scaled.eventually_ne hv] with j hj eq
    exact hj (by rw [eq,mul_zero])
  have invT : Tendsto (fun j => (track j)⁻¹) l (𝓝 (0:ℂ)) := by
    have lim := rc.div scaled hv
    simp only [zero_div] at lim
    apply lim.congr'
    filter_upwards [nz,notzero] with j hj _
    change (r j : ℂ)/((r j:ℂ)*track j) = _
    rw [div_mul_eq_div_div,div_self (ofReal_ne_zero.mpr hj),one_div]
  have punct : Tendsto (fun j => (track j)⁻¹) l (𝓝[≠] (0:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨invT,notzero.mono fun _ h => inv_ne_zero h⟩
  refine ⟨punct,?_⟩
  have lim := ((scaled.pow (n+1)).const_mul (I/(a:ℂ))).mul (unit.tendsto.comp invT)
  apply lim.congr'
  filter_upwards [punct.eventually polar] with j eq
  simp only [inv_inv] at eq
  change I/(a:ℂ) * ((r j:ℂ)*track j)^(n+1) * B (track j)⁻¹ =
    ((scale j)⁻¹ • I) * deriv G (track j)
  rw [Complex.real_smul,invScale,eq,mul_pow]
  ring

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.polar_height_track_scaled_derivative
