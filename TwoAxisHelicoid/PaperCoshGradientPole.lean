import TwoAxisHelicoid.PaperExteriorRealGrowth
import TwoAxisHelicoid.PaperLogLinearOrder

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology

theorem real_growth_of_exterior_cosh_derivative {F : ℂ → ℂ} {r D : ℝ} (hr : 0≤r) (dp : 0≤D)
    (hol : ∀ w : ℂ, r<‖w‖ → DifferentiableAt ℂ F w)
    (gradient : ∀ w : ℂ, r<‖w‖ → ‖deriv F w‖ ≤ D*(Real.exp (F w).re+Real.exp (-(F w).re))^2) :
    ∃ R c C : ℝ, r<R ∧ 0≤c ∧ 0≤C ∧ ∀ w : ℂ, R<‖w‖ → |(F w).re|≤c+2*‖w‖*C := by
  let R := r+1
  have rR : r<R := lt_add_one _
  have rp := hr.trans_lt rR
  have cont : ContinuousOn F (sphere (0:ℂ) R) := by
    intro w hw
    have eq : ‖w‖=R := by simpa only [mem_sphere,dist_zero_right] using hw
    exact (hol w (eq.symm ▸ rR)).continuousAt.continuousWithinAt
  obtain ⟨A,cap⟩ := (isCompact_sphere (0:ℂ) R).exists_bound_of_continuousOn cont
  let c := |A|+1
  have cp : 0<c := by dsimp only [c]; positivity
  let C := D*(Real.exp c+Real.exp (-c))^2
  have cc : 0≤C := mul_nonneg dp (sq_nonneg _)
  refine ⟨R,c,C,rR,cp.le,cc,exterior_real_growth_from_two_levels rR rp cc cp.le hol ?_ ?_⟩
  · intro z rad
    have v := cap z (by simpa only [mem_sphere,dist_zero_right] using rad)
    exact ((Complex.abs_re_le_norm _).trans v).trans_lt ((le_abs_self A).trans_lt (lt_add_one _))
  · intro z zz eq
    have sign : (F z).re=c ∨ (F z).re= -c := by
      rcases le_total 0 (F z).re with h|h
      · exact Or.inl ((abs_of_nonneg h).symm.trans eq)
      · apply Or.inr
        rw [abs_of_nonpos h] at eq
        linarith
    have val : (Real.exp (F z).re+Real.exp (-(F z).re)) = Real.exp c+Real.exp (-c) := by
      rcases sign with h|h
      · rw [h]
      · rw [h,neg_neg,add_comm]
    simpa only [C,val] using gradient z (rR.trans zz)

/-- A z⁻²-weighted bound on the logarithmic derivative, with the natural
cosh² factor from the shape operator, suffices on any punctured coordinate. -/
theorem simple_log_pole_of_cosh_gradient {F : ℂ → ℂ} {D : ℝ} (dp : 0 ≤ D)
    (data : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ F z ∧
      ‖z‖^2 * ‖deriv F z‖ ≤ D * (Real.exp (F z).re+Real.exp (-(F z).re))^2)
    (high : ∀ A : ℝ, ∃ᶠ z in 𝓝[≠] (0:ℂ), A < (F z).re) :
    MeromorphicAt F 0 ∧ meromorphicOrderAt F 0 = ((-1:ℤ):WithTop ℤ) ∧
    MeromorphicAt (deriv F) 0 ∧ meromorphicOrderAt (deriv F) 0 = ((-2:ℤ):WithTop ℤ) := by
  obtain ⟨δ,hδ,inside⟩ := Metric.mem_nhdsWithin_iff.mp data
  let G := fun w : ℂ => F w⁻¹
  let r := δ⁻¹
  have rp : 0<r := inv_pos.mpr hδ
  have geo {w : ℂ} (hw : r<‖w‖) : w⁻¹ ∈ ball (0:ℂ) δ ∩ {0}ᶜ := by
    have wp := rp.trans hw
    refine ⟨mem_ball_zero_iff.mpr ?_,inv_ne_zero (norm_pos_iff.mp wp)⟩
    rw [norm_inv]
    simpa only [r,inv_inv] using (inv_lt_inv₀ wp rp).mpr hw
  have dG (w : ℂ) (hw : r<‖w‖) : HasDerivAt G (deriv F w⁻¹ * (-(w^2)⁻¹)) w :=
    (inside (geo hw)).1.hasDerivAt.comp w (hasDerivAt_inv (norm_pos_iff.mp (rp.trans hw)))
  have grad (w : ℂ) (hw : r<‖w‖) : ‖deriv G w‖ ≤ D*(Real.exp (G w).re+Real.exp (-(G w).re))^2 := by
    rw [(dG w hw).deriv,norm_mul,norm_neg,norm_inv,norm_pow]
    have e := (inside (geo hw)).2
    simpa only [G,norm_inv,inv_pow,mul_comm] using e
  obtain ⟨R,c,C,rR,cp,cc,b⟩ := real_growth_of_exterior_cosh_derivative rp.le dp (fun w h => (dG w h).differentiableAt) grad
  have hp := rp.trans rR
  let s := min 1 R⁻¹
  have sp : 0<s := lt_min zero_lt_one (inv_pos.mpr hp)
  have outside {z : ℂ} (zp : 0<‖z‖) (zs : ‖z‖<s) : R<‖z⁻¹‖ := by
    rw [norm_inv]
    have h := zs.trans_le (min_le_right 1 R⁻¹)
    simpa only [inv_inv] using (inv_lt_inv₀ (inv_pos.mpr hp) zp).mpr h
  apply simple_log_pole_of_linear_real_growth sp (C := c+2*C+1) (by positivity) _ _ high
  · intro z p low
    have k := (inside (geo (rR.trans (outside p low)))).1
    simpa only [inv_inv] using k
  · intro z p low
    have e := b z⁻¹ (outside p low)
    simp only [G,inv_inv,norm_inv] at e
    apply (le_div_iff₀ p).mpr
    have z1 : ‖z‖≤1 := low.le.trans (min_le_left _ _)
    have h := mul_le_mul_of_nonneg_right e p.le
    rw [add_mul,show 2 * ‖z‖⁻¹*C*‖z‖=2*C by field_simp] at h
    linarith [mul_le_mul_of_nonneg_left z1 cp]

end TwoAxisHelicoid.Paper
