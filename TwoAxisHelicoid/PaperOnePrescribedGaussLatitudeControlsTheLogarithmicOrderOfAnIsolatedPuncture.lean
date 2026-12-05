import TwoAxisHelicoid.PaperOnePrescribedHarmonicLevelWithBoundedGradientForcesLinearExteriorGrowth
import TwoAxisHelicoid.PaperHarmonicLogNormGrowth
import TwoAxisHelicoid.PaperGaussMeromorphicAlternative

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology InnerProductSpace
open scoped Topology

/-- A derivative bound imposed only where the true Gauss norm attains one
prescribed value yields an inverse-linear log-norm bound at the puncture. -/
theorem puncture_log_norm_growth_of_one_latitude {g : ℂ → ℂ} {D : ℝ} (c : ℝ) (dp : 0≤D)
    (data : ∀ᶠ z in 𝓝[≠] (0:ℂ), AnalyticAt ℂ g z ∧ g z≠0 ∧
      (Real.log ‖g z‖=c → ‖z‖^2*‖logDeriv g z‖ ≤ D)) :
    ∃ s C : ℝ, 0<s ∧ 0<C ∧ ∀ z : ℂ, 0<‖z‖ → ‖z‖<s →
      AnalyticAt ℂ g z ∧ g z≠0 ∧ |Real.log ‖g z‖|≤C/‖z‖ := by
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
  have grad (w : ℂ) (hw : r<‖w‖) (latitude : Real.log ‖G w‖=c) : ‖logDeriv G w‖ ≤ D := by
    have d : HasDerivAt G (deriv g w⁻¹ * (-(w^2)⁻¹)) w :=
      (inside (geo hw)).1.differentiableAt.hasDerivAt.comp w (hasDerivAt_inv (norm_pos_iff.mp (rp.trans hw)))
    have eq : logDeriv G w = logDeriv g w⁻¹ * (-(w^2)⁻¹) := by
      rw [logDeriv_apply,logDeriv_apply,d.deriv]
      dsimp only [G]
      ring
    rw [eq,norm_mul,norm_neg,norm_inv,norm_pow]
    simpa only [G,norm_inv,inv_pow,mul_comm] using (inside (geo hw)).2.2 latitude
  let R := r+1
  have rR : r<R := lt_add_one _
  have hp := rp.trans rR
  let u := fun w => Real.log ‖G w‖
  have har (w : ℂ) (hw : r<‖w‖) : HarmonicAt u w := (ag w hw).1.harmonicAt_log_norm (ag w hw).2
  obtain ⟨C,cc,b⟩ := exterior_harmonic_linear_growth_of_bounded_gradient_on_one_level rR hp dp c har (by
    intro w hw latitude
    obtain ⟨_,_,_,_,coeff⟩ := local_log_and_log_norm_gradient (ag w (rR.trans hw)).1 (ag w (rR.trans hw)).2
    rw [show scalarComplexCoefficient u w=logDeriv G w from coeff]
    exact grad w (rR.trans hw) latitude)
  let s := min 1 R⁻¹
  have sp : 0<s := lt_min zero_lt_one (inv_pos.mpr hp)
  refine ⟨s,3*C+1,sp,by positivity,?_⟩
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
  apply (le_div_iff₀ p).mpr
  have z1 : ‖z‖≤1 := low.le.trans (min_le_left _ _)
  have h := mul_le_mul_of_nonneg_right e p.le
  have eq : (1+2*‖z‖⁻¹)*C*‖z‖=C*‖z‖+2*C := by field_simp
  rw [eq] at h
  linarith [mul_le_mul_of_nonneg_left z1 cc]

end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.puncture_log_norm_growth_of_one_latitude
