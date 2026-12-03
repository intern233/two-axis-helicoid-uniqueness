import TwoAxisHelicoid.PuncturedGaussLogFactorization
import Mathlib.MeasureTheory.Integral.CircleIntegral

namespace TwoAxisHelicoid
open Complex Set Metric Filter MeasureTheory
open scoped Topology

/-- The actual circle period detects the integer in the single-valued
exponential factorization on a punctured disk. The same integer gives
the integral on every circle in the disk. -/
theorem gauss_logarithmic_circle_periods {g : ℂ → ℂ} {R : ℝ} (hR : 0<R)
    (unit : ∀ z : ℂ, 0<‖z‖ → ‖z‖<R → AnalyticAt ℂ g z ∧ g z≠0) :
    ∃ (n : ℤ) (F : ℂ → ℂ),
      (∀ z : ℂ, 0<‖z‖ → ‖z‖<R → AnalyticAt ℂ F z ∧ g z=z^n*exp (F z)) ∧
      ∀ r∈Ioo (0:ℝ) R, (∮ z in C(0,r), logDeriv g z)=(n:ℂ)*(2*Real.pi*I) := by
  obtain ⟨n,F,factor⟩ := punctured_holomorphic_unit_factor hR unit
  let V := ball (0:ℂ) R ∩ {0}ᶜ
  have op : IsOpen V := isOpen_ball.inter isOpen_compl_singleton
  have membership (z : ℂ) (hz : z∈V) : 0<‖z‖ ∧ ‖z‖<R :=
    ⟨norm_pos_iff.mpr hz.2,mem_ball_zero_iff.mp hz.1⟩
  have df : DifferentiableOn ℂ F V := fun z hz =>
    ((factor z (membership z hz).1 (membership z hz).2).1.differentiableAt).differentiableWithinAt
  refine ⟨n,F,?_,?_⟩
  · intro z pos small
    exact ⟨df.analyticOnNhd op z ⟨mem_ball_zero_iff.mpr small,norm_pos_iff.mp pos⟩,(factor z pos small).2⟩
  · intro r hr
    have on (z : ℂ) (hz : z ∈ sphere (0:ℂ) r) : 0<‖z‖ ∧ ‖z‖<R := by
      have eq : ‖z‖=r := by simpa only [mem_sphere,dist_zero_right] using hz
      exact eq.symm ▸ hr
    have c₁ : ContinuousOn (logDeriv g) (sphere (0:ℂ) r) := by
      intro z hz
      obtain ⟨an,ne⟩ := unit z (on z hz).1 (on z hz).2
      exact (an.deriv.continuousAt.div an.continuousAt ne).continuousWithinAt
    have c₂ : ContinuousOn (fun z : ℂ => (n:ℂ)*z⁻¹) (sphere 0 r) := fun z hz =>
      (continuousAt_const.mul (continuousAt_id.inv₀ (norm_pos_iff.mp (on z hz).1))).continuousWithinAt
    have zero : (∮ z in C(0,r), logDeriv g z - (n:ℂ)*z⁻¹)=0 := by
      apply circleIntegral.integral_eq_zero_of_hasDerivWithinAt (f:=F) hr.1.le
      intro z hz
      simpa only [div_eq_mul_inv] using (factor z (on z hz).1 (on z hz).2).1.hasDerivWithinAt
    have invInt : (∮ z in C(0,r), z⁻¹)=2*Real.pi*I := by
      simpa only [sub_zero] using circleIntegral.integral_sub_center_inv (0:ℂ) hr.1.ne'
    rw [circleIntegral.integral_sub (c₁.circleIntegrable hr.1.le) (c₂.circleIntegrable hr.1.le),
      circleIntegral.integral_const_mul,invInt] at zero
    exact sub_eq_zero.mp zero

/-- Arbitrarily small circles of zero measured logarithmic period suffice
to produce one holomorphic logarithm on an entire punctured neighborhood. -/
theorem holomorphic_gauss_log_of_zero_period {g : ℂ → ℂ}
    (regular : ∀ᶠ z in 𝓝[≠] (0:ℂ), AnalyticAt ℂ g z ∧ g z≠0)
    (period : ∀ R : ℝ, 0<R → ∃ r∈Ioo (0:ℝ) R, (∮ z in C(0,r), logDeriv g z)=0) :
    ∃ F : ℂ → ℂ, ∀ᶠ z in 𝓝[≠] (0:ℂ), AnalyticAt ℂ F z ∧ g z=exp (F z) := by
  obtain ⟨R,hR,good⟩ := Metric.mem_nhdsWithin_iff.mp regular
  obtain ⟨n,F,factor,circles⟩ := gauss_logarithmic_circle_periods (g:=g) hR (fun z pos small =>
    good ⟨mem_ball_zero_iff.mpr small,norm_pos_iff.mp pos⟩)
  obtain ⟨r,hr,zr⟩ := period R hR
  have term := circles r hr
  rw [zr] at term
  have coeff : (2*(Real.pi:ℂ)*I)≠0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have nz : (n:ℂ)=0 := (mul_eq_zero.mp term.symm).resolve_right coeff
  have nzero : n=0 := by exact_mod_cast nz
  refine ⟨F,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) hR)] with z ne small
  simpa only [nzero,zpow_zero,one_mul] using factor z (norm_pos_iff.mpr ne) (mem_ball_zero_iff.mp small)

end TwoAxisHelicoid
