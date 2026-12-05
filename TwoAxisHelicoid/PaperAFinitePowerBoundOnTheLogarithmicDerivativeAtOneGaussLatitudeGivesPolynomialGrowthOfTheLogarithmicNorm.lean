import TwoAxisHelicoid.PaperPolynomialControlOfTheGradientOnOneHarmonicLevelControlsTheEntireExteriorByOneAdditionalPower
import TwoAxisHelicoid.PaperHarmonicLogNormGrowth
import TwoAxisHelicoid.PaperGaussMeromorphicAlternative

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology InnerProductSpace
open scoped Topology

/-- The order bound along one Gauss latitude allows arbitrary finite powers at the puncture. -/
theorem polynomial_control_of_a_punctured_gauss_logarithmic_derivative_on_one_prescribed_latitude_controls_the_full_logarithmic_norm {g : ℂ → ℂ} {D : ℝ} (k:ℕ) (c : ℝ) (dp : 0≤D)
    (data : ∀ᶠ z in 𝓝[≠] (0:ℂ), AnalyticAt ℂ g z ∧ g z≠0 ∧
      (Real.log ‖g z‖=c → ‖z‖^(k+2)*‖logDeriv g z‖ ≤ D)) :
    ∃ s C : ℝ, 0<s ∧ 0<C ∧ ∀ z : ℂ, 0<‖z‖ → ‖z‖<s →
      AnalyticAt ℂ g z ∧ g z≠0 ∧ |Real.log ‖g z‖|≤C/‖z‖^(k+1) := by
  obtain ⟨δ,hδ,inside⟩ := Metric.mem_nhdsWithin_iff.mp data
  let G := fun w : ℂ => g w⁻¹
  let r := δ⁻¹
  have rp : 0<r := inv_pos.mpr hδ
  have geo {w : ℂ} (hw : r<‖w‖) : w⁻¹ ∈ ball (0:ℂ) δ ∩ {0}ᶜ := by
    have wp := rp.trans hw
    refine ⟨mem_ball_zero_iff.mpr ?_,inv_ne_zero (norm_pos_iff.mp wp)⟩
    rw [norm_inv]
    simpa only [r,inv_inv] using (inv_lt_inv₀ wp rp).mpr hw
  have ag (w : ℂ) (hw : r<‖w‖) : AnalyticAt ℂ G w ∧ G w≠0 :=
    ⟨(inside (geo hw)).1.comp (analyticAt_id.inv (norm_pos_iff.mp (rp.trans hw))), (inside (geo hw)).2.1⟩
  have grad (w : ℂ) (hw : r<‖w‖) (latitude : Real.log ‖G w‖=c) : ‖logDeriv G w‖ ≤ D*(1+‖w‖)^k := by
    have d : HasDerivAt G (deriv g w⁻¹ * (-(w^2)⁻¹)) w :=
      (inside (geo hw)).1.differentiableAt.hasDerivAt.comp w (hasDerivAt_inv (norm_pos_iff.mp (rp.trans hw)))
    have eq : logDeriv G w = logDeriv g w⁻¹ * (-(w^2)⁻¹) := by
      rw [logDeriv_apply,logDeriv_apply,d.deriv]
      dsimp only [G]
      ring
    rw [eq,norm_mul,norm_neg,norm_inv,norm_pow]
    have wp:=rp.trans hw
    have bd:=(inside (geo hw)).2.2 latitude
    simp only [norm_inv,inv_pow,pow_add] at bd
    have part:‖logDeriv g w⁻¹‖*(‖w‖^2)⁻¹ ≤ D*‖w‖^k:=by
      apply (div_le_iff₀ (pow_pos wp k)).mp
      simpa only [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using bd
    exact part.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ wp.le (by linarith : ‖w‖≤1+‖w‖) k) dp)
  let R := r+1
  have rR : r<R := lt_add_one _
  have hp := rp.trans rR
  let u := fun w => Real.log ‖G w‖
  have har (w : ℂ) (hw : r<‖w‖) : HarmonicAt u w := (ag w hw).1.harmonicAt_log_norm (ag w hw).2
  obtain ⟨C,cc,b⟩ := a_polynomial_bound_on_the_gradient_on_one_level_controls_every_value_of_an_exterior_harmonic_function_by_one_additional_power k rR hp dp c har (by
    intro w hw latitude
    obtain ⟨_,_,_,_,coeff⟩ := local_log_and_log_norm_gradient (ag w (rR.trans hw)).1 (ag w (rR.trans hw)).2
    rw [show scalarComplexCoefficient u w=logDeriv G w from coeff]
    exact grad w (rR.trans hw) latitude)
  let s := min 1 R⁻¹
  have sp : 0<s := lt_min zero_lt_one (inv_pos.mpr hp)
  refine ⟨s,C*3^(k+1)+1,sp,by positivity,?_⟩
  intro z p low
  have outside : R<‖z⁻¹‖ := by
    rw [norm_inv]
    have h := low.trans_le (min_le_right 1 R⁻¹)
    simpa only [inv_inv] using (inv_lt_inv₀ (inv_pos.mpr hp) p).mpr h
  have hreg := inside (geo (rR.trans outside))
  simp only [inv_inv] at hreg
  refine ⟨hreg.1,hreg.2.1,?_⟩
  have e := b z⁻¹ outside
  simp only [u,G,inv_inv,norm_inv] at e
  apply (le_div_iff₀ (pow_pos p _)).mpr
  have z1 : ‖z‖≤1 := low.le.trans (min_le_left _ _)
  have small:(1+2*‖z‖⁻¹)*‖z‖≤3:=by rw [add_mul,mul_assoc,inv_mul_cancel₀ p.ne',mul_one,one_mul];linarith
  calc
    _≤((1+2*‖z‖⁻¹)^(k+1)*C)*‖z‖^(k+1):=mul_le_mul_of_nonneg_right e (pow_nonneg p.le _)
    _=C*((1+2*‖z‖⁻¹)*‖z‖)^(k+1):=by rw [mul_pow];ring
    _≤C*3^(k+1):=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) small _) cc
    _≤_:=le_of_lt (lt_add_one _)

end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.polynomial_control_of_a_punctured_gauss_logarithmic_derivative_on_one_prescribed_latitude_controls_the_full_logarithmic_norm

