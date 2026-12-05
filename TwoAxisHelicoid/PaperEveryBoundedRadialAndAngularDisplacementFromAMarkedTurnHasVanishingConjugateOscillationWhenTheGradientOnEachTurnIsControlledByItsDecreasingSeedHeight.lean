import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff
theorem bounded_radial_and_fractional_turn_displacements_have_vanishing_companion_oscillation_for_a_smooth_quadrant_with_seed_dependent_directional_gradient_control (v:ℂ→ℝ)(cv:Continuous v)(m:ℕ→ℝ)
    (mn:∀i,0≤m i)(anti:Antitone m)(null:Tendsto m atTop (𝓝 0)){k A:ℝ}(kn:k≠0)(ap:0≤A)
    (grad:∀z:ℂ,0<z.re → 0<z.im/k → DifferentiableAt ℝ v z ∧
      ∀w:ℂ,|fderiv ℝ v z w|≤A*Real.exp (z.re/2)*m ⌊z.im/k⌋₊*‖w‖)
    {B:ℝ}(u t:ℕ→ℝ)(bounds:∀j,0<u j ∧ u j≤B ∧ t j∈Icc (0:ℝ) 1):
    Tendsto (fun j:ℕ=>v ⟨u j,k*((j:ℝ)+t j)⟩-v ⟨0,k*(j:ℝ)⟩) atTop (𝓝 0):=by
  let M:=A*Real.exp (B/2)*(B+|k|)
  have estimate(j:ℕ)(jp:0<j):
      |v ⟨u j,k*((j:ℝ)+t j)⟩-v ⟨0,k*(j:ℝ)⟩|≤M*m j:=by
    let p:ℂ:=⟨0,k*(j:ℝ)⟩
    let w:ℂ:=⟨u j,k*t j⟩
    let γ(s:ℝ):ℂ:=p+s • w
    have ds(s:ℝ):HasDerivAt γ w s:=by
      simpa only [one_smul,γ,id_eq] using ((hasDerivAt_id s).smul_const w).const_add p
    have cs:Continuous γ:=continuous_iff_continuousAt.mpr (fun s=>(ds s).continuousAt)
    have re(s:ℝ):(γ s).re=s*u j:=by simp [γ,p,w]
    have im(s:ℝ):(γ s).im/k=(j:ℝ)+s*t j:=by simp only [γ,Complex.add_im,Complex.smul_im,smul_eq_mul,p,w,add_div];field_simp
    have pos(s:ℝ)(hs:s∈Ioo (0:ℝ) 1):0<(γ s).re ∧ 0<(γ s).im/k:=by rw [re,im];exact ⟨mul_pos hs.1 (bounds j).1,add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr jp) (mul_nonneg hs.1.le (bounds j).2.2.1)⟩
    have deriv₀(s:ℝ)(hs:s∈Ioo (0:ℝ) 1):HasDerivAt (v ∘ γ) (fderiv ℝ v (γ s) w) s:=((grad _ (pos s hs).1 (pos s hs).2).1.hasFDerivAt.comp_hasDerivAt s (ds s))
    obtain ⟨s,hs,d⟩:=exists_hasDerivAt_eq_slope (v ∘ γ) (fun s=>fderiv ℝ v (γ s) w) zero_lt_one (cv.comp cs).continuousOn deriv₀
    have g:γ 1=⟨u j,k*((j:ℝ)+t j)⟩:=by apply Complex.ext <;> simp [γ,p,w,mul_add]
    have g₀:γ 0=p:=by simp [γ]
    simp only [Function.comp_apply,g,g₀,sub_zero,div_one] at d
    have slope:|fderiv ℝ v (γ s) w|≤A*Real.exp (B/2)*m j*(B+|k|):=by
      have r:(γ s).re≤B:=by rw [re];exact (mul_le_of_le_one_left (bounds j).1.le hs.2.le).trans (bounds j).2.1
      have idx:j≤⌊(γ s).im/k⌋₊:=Nat.le_floor (by rw [im];exact le_add_of_nonneg_right (mul_nonneg hs.1.le (bounds j).2.2.1))
      have nw:‖w‖≤B+|k|:=by
        have plus:w=(u j:ℂ)+(k*t j:ℝ) • I:=by apply Complex.ext <;> simp [w]
        rw [plus]
        apply (norm_add_le _ _).trans
        rw [Complex.norm_real,Real.norm_of_nonneg (bounds j).1.le,norm_smul,Complex.norm_I,mul_one,Real.norm_eq_abs,abs_mul,abs_of_nonneg (bounds j).2.2.1]
        exact add_le_add (bounds j).2.1 (mul_le_of_le_one_right (abs_nonneg k) (bounds j).2.2.2)
      apply ((grad _ (pos s hs).1 (pos s hs).2).2 w).trans
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ap) (anti idx) (mn _) (mul_nonneg ap (Real.exp_pos _).le)) nw (norm_nonneg _) (mul_nonneg (mul_nonneg ap (Real.exp_pos _).le) (mn j))
    change |v ⟨u j,k*((j:ℝ)+t j)⟩-v p|≤M*m j
    rw [←d];exact slope.trans_eq (by dsimp [M];ring)
  apply squeeze_zero_norm' _ (show Tendsto (fun j=>M*m j) atTop (𝓝 0) by simpa using (tendsto_const_nhds (x:=M)).mul null)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with j jp
  simpa only [Real.norm_eq_abs] using estimate j jp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.bounded_radial_and_fractional_turn_displacements_have_vanishing_companion_oscillation_for_a_smooth_quadrant_with_seed_dependent_directional_gradient_control
