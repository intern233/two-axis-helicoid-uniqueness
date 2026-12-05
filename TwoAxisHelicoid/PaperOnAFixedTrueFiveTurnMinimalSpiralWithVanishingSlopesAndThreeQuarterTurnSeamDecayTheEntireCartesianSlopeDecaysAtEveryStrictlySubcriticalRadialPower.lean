import TwoAxisHelicoid.PaperIfTheFiveTurnSlopeEnvelopeFailsASubcriticalRadialEstimateItsMaximizingCirclesHaveVanishingNormalizedTurnSeamAndCarryActualCentralTurnPeaks
import TwoAxisHelicoid.PaperTheActualAngularMomentAtInfinityExcludesEveryGenuineSubcriticalRadialGaussPeakWithNegligibleTurnSeamsOnAThreeTurnPhysicalMinimalStrip
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Metric Topology
open scoped Topology ContDiff

private theorem unit_log_window_coordinate_errors {z w:ℂ}{x:ℝ}(hw:w∈ball (z+(x:ℂ)) 1):
    |w.re-(z.re+x)|<1 ∧ |w.im-z.im|<1:=by
  have v:‖w-(z+(x:ℂ))‖<1:=by simpa only [dist_eq_norm] using mem_ball.mp hw
  constructor
  · simpa using (Complex.abs_re_le_norm (w-(z+(x:ℂ)))).trans_lt v
  · simpa using (Complex.abs_im_le_norm (w-(z+(x:ℂ)))).trans_lt v

/-- Absolute power decay in a fixed unbounded physical five-turn window.  The
constant may depend on the true graph and the specified exponent. -/
theorem a_true_minimal_logarithmic_five_turn_strip_with_vanishing_cartesian_slopes_and_three_quarter_turn_seam_decay_has_uniform_absolute_slope_decay_at_every_exponent_up_to_three_quarters
    (h:ℂ→ℝ){β S:ℝ}(bp:0<β)(slow:β≤3/4)(sp:0≤S):
    let k:=2*Real.pi
    let J:=Icc (-2*k) (3*k)
    let p:=materialCartesianSlopeOfLogHeight h 1
    let Z:=physicalSpiralLogPoint
    (∀w:ℂ,0≤w.re→w.im∈J→ ContDiffAt ℝ ∞ h w ∧ coordinateMeanCurvature (logarithmicGraph h) w=0 ∧ ‖p w‖≤1/3) →
    (∀v>0,∃R≥0,∀x≥R,∀t∈J,‖p (Z x t)‖≤v) →
    (∀x≥0,∀t∈Icc (-2*k) (2*k),‖p (Z x (t+k))-p (Z x t)‖≤S*Real.exp (-(3/4)*x)) →
    ∃L:ℝ,∀x≥0,∀t∈J,‖p (Z x t)‖≤L*Real.exp (-β*x):=by
  intro k J p Z data flat jump
  have kp:3<k:=by dsimp [k];linarith only [Real.pi_gt_three]
  have zx (x t:ℝ):(Z x t).re=x ∧ (Z x t).im=t:=by simp [Z,physicalSpiralLogPoint,Complex.equivRealProdCLM_symm_apply]
  have identify (z:ℂ):Z z.re z.im=z:=by apply Complex.ext <;> simp [zx]
  let P:=fun x t=>p (Z x t)
  let A:Set ℝ:={v|∃x≥0,∃t∈J,v=‖P x t‖*Real.exp (β*x)}
  suffices bounded:BddAbove A by
    obtain ⟨L,cap⟩:=bounded
    refine ⟨L,?_⟩
    intro x hx t ht
    have le:=cap (show ‖P x t‖*Real.exp (β*x)∈A from ⟨x,hx,t,ht,rfl⟩)
    rw [show -β*x=-(β*x) by ring,Real.exp_neg,←div_eq_mul_inv]
    exact (le_div_iff₀ (Real.exp_pos _)).mpr le
  by_contra bad
  have size (x:ℝ)(hx:0≤x)(t:ℝ)(ht:t∈J):‖P x t‖≤1/3:=(data _ (by rwa [(zx x t).1]) (by rwa [(zx x t).2])).2.2
  obtain ⟨x,b,xb,xt,bt,seamt,upper,marks⟩:=failure_of_subcritical_decay_selects_true_central_turn_peaks_with_a_common_forward_slope_bound_and_negligible_normalized_seam P (by linarith : 0<k) bp slow sp size flat jump bad
  let l:Ultrafilter ℕ:=Ultrafilter.of atTop
  have finer:(l:Filter ℕ)≤atTop:=Ultrafilter.of_le _
  let Ω:Set ℂ:={z| -1<z.re} ∩ ({z| -1<z.im} ∩ {z|z.im<k+1})
  have op:IsOpen Ω:=(isOpen_lt continuous_const Complex.continuous_re).inter ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))
  have cv:Convex ℝ Ω:=(convex_halfSpace_re_gt _).inter ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))
  let seam:=fun i=>S*Real.exp (-(3/4)*x i)
  let a:=fun i=>(x i:ℂ)
  have expa (i:ℕ):Complex.exp (a i)=(Real.exp (x i):ℂ):=(Complex.ofReal_exp _).symm
  have bpos (i:ℕ):0<b i:=(xb i).2
  have ps (i:ℕ):0≤ seam i:=mul_nonneg sp (Real.exp_pos _).le
  apply subcritical_forward_bounded_physical_gauss_peaks_are_impossible_on_true_minimal_logarithmic_half_strips_with_negligible_material_seam_and_vanishing_far_slopes l (fun _=>h) a b seam (fun i=>Real.exp (x i)) bpos (fun _=>Real.exp_pos _) expa (B:=2*Real.exp β) (C:=2) (by positivity) (by norm_num) bp.le (by linarith) (bt.mono_left finer) ps (seamt.mono_left finer) op cv
  · intro D dp
    filter_upwards [(xt.eventually_ge_atTop (D+2)).filter_mono finer] with i xi z hz zd w hw
    obtain ⟨re,im⟩:=unit_log_window_coordinate_errors hw
    obtain ⟨wl,wh⟩:=abs_lt.mp re
    obtain ⟨tl,th⟩:=abs_lt.mp im
    have zr:|z.re|≤D:=(Complex.abs_re_le_norm z).trans zd
    have zr':=abs_le.mp zr
    have zp:z.im∈Ioo (-k) (2*k):=hz
    have wp:0≤w.re:=by linarith only [wl,xi,zr'.1]
    have wj:w.im∈J:=⟨by linarith only [tl,zp.1,kp],by linarith only [th,zp.2,kp]⟩
    obtain ⟨sm,mi,_⟩:=data w wp wj
    refine ⟨sm,mi,?_⟩
    have dec:max (x i-w.re) 0≤|z.re|+1:=max_le (by linarith only [wl,neg_abs_le z.re]) (by positivity)
    have ev:=Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left dec bp.le)
    have uf:=upper i w.re wp w.im wj
    change ‖p (Z w.re w.im)‖≤_ at uf
    rw [identify] at uf
    refine uf.trans ((mul_le_mul_of_nonneg_left ev (by positivity [bpos i])).trans_eq ?_)
    rw [mul_add,mul_one,Real.exp_add];ring
  · intro z hz hz'
    let τ:ℂ:=(k:ℂ)*I
    have wz (i:ℕ):Z (x i+z.re) z.im=z+a i:=by apply Complex.ext <;> simp [zx,a,add_comm]
    have wz' (i:ℕ):Z (x i+z.re) (z.im+k)=(z+τ)+a i:=by apply Complex.ext <;> simp [zx,τ,a,add_comm]
    have jt:z.im∈Icc (-2*k) (2*k):=⟨by linarith only [hz.1,kp],hz.2.le⟩
    have rate:Tendsto (fun i=>Real.exp (-(3/4)*z.re)*(seam i/b i)) (l:Filter ℕ) (𝓝 0):=by simpa [seam] using (seamt.mono_left finer).const_mul (Real.exp (-(3/4)*z.re))
    apply squeeze_zero' (Eventually.of_forall (fun i=>div_nonneg (norm_nonneg _) (bpos i).le)) _ rate
    filter_upwards [(xt.eventually_ge_atTop (-z.re)).filter_mono finer] with i xi
    have u:=jump (x i+z.re) (by linarith) z.im jt
    rw [wz',wz,mul_add,Real.exp_add] at u
    have t:=div_le_div_of_nonneg_right u (bpos i).le
    convert t using 1; dsimp [seam]; ring
  · filter_upwards [(xt.eventually_ge_atTop 3).filter_mono finer,marks.filter_mono finer] with i xi mark
    have shift (r t:ℝ):Z r t+a i=Z (r+x i) t:=by apply Complex.ext <;> simp [zx,a]
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro z hz w hw
      obtain ⟨re,im⟩:=unit_log_window_coordinate_errors hw
      obtain ⟨wl,_⟩:=abs_lt.mp re
      obtain ⟨tl,th⟩:=abs_lt.mp im
      change -1<z.re ∧ -1<z.im ∧ z.im<k+1 at hz
      exact data w (by linarith only [wl,hz.1,xi]) ⟨by linarith only [tl,hz.2.1,kp],by linarith only [th,hz.2.2,kp]⟩
    · intro r hr t ht
      change Z r t∈Ω ∧ ‖p (Z r t+a i)‖≤2*b i
      refine ⟨?_,?_⟩
      · change -1<(Z r t).re ∧ -1<(Z r t).im ∧ (Z r t).im<k+1
        rw [(zx r t).1,(zx r t).2]; exact ⟨by linarith only [hr],by linarith only [ht.1],by linarith only [ht.2]⟩
      rw [shift]
      have up:=upper i (r+x i) (by linarith only [hr,xi]) t ⟨by linarith only [ht.1,kp],by linarith only [ht.2,kp]⟩
      simpa only [show max (x i-(r+x i)) 0=0 by rw [max_eq_right];linarith,mul_zero,Real.exp_zero,mul_one] using up
    · intro r hr
      change ‖p (Z r k+a i)-p (Z r 0+a i)‖≤ seam i*Real.exp (-(3/4)*r)
      simp only [shift]
      have u:=jump (r+x i) (by linarith only [hr,xi]) 0 ⟨by linarith,by linarith⟩
      rw [zero_add,mul_add,Real.exp_add] at u
      convert u using 1; dsimp [seam]; ring
    · intro v vp
      obtain ⟨R,rp,ub⟩:=flat v vp
      refine ⟨R,rp,?_⟩
      intro t ht
      change ‖p (Z R t+a i)‖≤v
      rw [shift]
      exact ub _ (by linarith only [xi]) t ⟨by linarith only [ht.1,kp],by linarith only [ht.2,kp]⟩
    · obtain ⟨t,ht,hit⟩:=mark
      refine ⟨t,ht,?_⟩
      change b i≤2*‖p (Z 0 t+a i)‖
      rw [shift,zero_add];exact hit
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_true_minimal_logarithmic_five_turn_strip_with_vanishing_cartesian_slopes_and_three_quarter_turn_seam_decay_has_uniform_absolute_slope_decay_at_every_exponent_up_to_three_quarters
