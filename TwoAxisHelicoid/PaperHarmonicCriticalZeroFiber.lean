import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology

/-- If every point of a purely imaginary fiber has zero derivative,
a holomorphic function on a disk meeting that fiber is constant.
The proof uses the open mapping theorem and isolation of critical
points. -/
theorem holomorphic_constant_of_critical_real_zero_fiber {F:ℂ→ℂ}{c z:ℂ}{r:ℝ}
    (an:AnalyticOnNhd ℂ F (ball c r))(hz:z∈ball c r)(zero:(F z).re=0)
    (critical:∀w∈ball c r,(F w).re=0→deriv F w=0):∀w∈ball c r,F w=F z:=by
  let U:=ball c r
  have conn:IsPreconnected U:=(convex_ball c r).isPreconnected
  have extend (germ:∀ᶠ w in 𝓝 z,F w=F z):∀w∈U,F w=F z:=by
    exact fun w hw=>(an.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const conn hz
      (germ.filter_mono nhdsWithin_le_nhds).frequently) hw
  obtain locally|onto:=(an z hz).eventually_constant_or_nhds_le_map_nhds
  · exact extend locally
  obtain vanish|isolated:=(an z hz).deriv.eventually_eq_zero_or_eventually_ne_zero
  · have zeros:EqOn (deriv F) (fun _=>0) U:=an.deriv.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const conn hz
      (vanish.filter_mono nhdsWithin_le_nhds).frequently
    exact fun w hw=>(isOpen_ball.eqOn_of_deriv_eq conn an.differentiableOn (differentiableOn_const (F z))
      (fun a ha=>by rw [deriv_const];exact zeros ha) hz rfl) hw
  have good:∀ᶠ w in 𝓝 z,w∈U ∧ (w≠z→deriv F w≠0):=by
    have ib:=eventually_nhdsWithin_iff.mp isolated
    filter_upwards [isOpen_ball.mem_nhds hz,ib] with w hw h using ⟨hw,h⟩
  let V:={w:ℂ|w∈U ∧ (w≠z→deriv F w≠0)}
  have image:F '' V∈𝓝 (F z):=onto (image_mem_map good)
  obtain ⟨ε,ep,sub⟩:=Metric.mem_nhds_iff.mp image
  let ξ:=F z+(ε/2) • I
  have close:ξ∈ball (F z) ε:=by
    rw [mem_ball,dist_eq_norm]
    simp only [ξ,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (half_pos ep),Complex.norm_I,mul_one]
    linarith
  obtain ⟨w,hw,hit⟩:=sub close
  have realzero:(F w).re=0:=by rw [hit];simp [ξ,zero]
  have ne:w≠z:=by
    intro eq
    have imag:=congrArg Complex.im (eq ▸ hit)
    simp [ξ] at imag
    linarith
  exact False.elim ((hw.2 ne) (critical w hw.1 realzero))

/-- A harmonic function on a disk whose entire zero level consists of
critical points vanishes identically if the zero level is nonempty. -/
theorem harmonic_zero_on_disk_of_only_critical_zeros {h:ℂ→ℝ}{c z:ℂ}{r:ℝ}
    (harm:HarmonicOnNhd h (ball c r))(hz:z∈ball c r)(zero:h z=0)
    (critical:∀w∈ball c r,h w=0→fderiv ℝ h w=0):∀w∈ball c r,h w=0:=by
  obtain ⟨F,an,rep⟩:=harm.exists_analyticOnNhd_ball_re_eq
  have crit(w:ℂ)(hw:w∈ball c r)(h0:(F w).re=0):deriv F w=0:=by
    let D:=fderiv ℂ F w
    let E:=D.restrictScalars ℝ
    have dif:HasFDerivAt F E w:=(an w hw).differentiableAt.hasFDerivAt.restrictScalars ℝ
    have germ:h=ᶠ[𝓝 w] (Complex.reCLM ∘ F):=by
      filter_upwards [isOpen_ball.mem_nhds hw] with q hq using (rep hq).symm
    have eq:Complex.reCLM.comp E=0:=
      ((Complex.reCLM.hasFDerivAt.comp w dif).congr_of_eventuallyEq germ).fderiv.symm.trans
        (critical w hw ((rep hw).symm.trans h0))
    have first:=congrArg (fun A:ℂ→L[ℝ]ℝ=>A 1) eq
    have second:=congrArg (fun A:ℂ→L[ℝ]ℝ=>A I) eq
    change (D 1).re=0 at first
    change (D I).re=0 at second
    have sc:D I=I*D 1:=by simpa only [smul_eq_mul,mul_one] using D.map_smul I (1:ℂ)
    rw [sc,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,neg_eq_zero] at second
    have dz:D 1=0:=Complex.ext first second
    exact dz
  have eq:=holomorphic_constant_of_critical_real_zero_fiber an hz ((rep hz).trans zero) crit
  intro w hw
  exact (rep hw).symm.trans ((congrArg Complex.re (eq w hw)).trans ((rep hz).trans zero))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.holomorphic_constant_of_critical_real_zero_fiber
#print axioms TwoAxisHelicoid.Paper.harmonic_zero_on_disk_of_only_critical_zeros
