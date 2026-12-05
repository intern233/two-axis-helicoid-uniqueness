import TwoAxisHelicoid.PaperIfTheFiveTurnSlopeEnvelopeFailsASubcriticalRadialEstimateItsMaximizingCirclesHaveVanishingNormalizedTurnSeamAndCarryActualCentralTurnPeaks
import TwoAxisHelicoid.PaperTheActualAngularMomentAtInfinityExcludesEveryGenuineSubcriticalRadialGaussPeakWithNegligibleTurnSeamsOnAThreeTurnPhysicalMinimalStrip
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Metric Topology
open scoped Topology ContDiff

private theorem moving_coordinate_errors {z w:ℂ}{x:ℝ}(hw:w∈ball (z+(x:ℂ)) 1):
    |w.re-(z.re+x)|<1 ∧ |w.im-z.im|<1:=by
  have v:‖w-(z+(x:ℂ))‖<1:=by simpa only [dist_eq_norm] using mem_ball.mp hw
  constructor
  · simpa using (Complex.abs_re_le_norm (w-(z+(x:ℂ)))).trans_lt v
  · simpa using (Complex.abs_im_le_norm (w-(z+(x:ℂ)))).trans_lt v

theorem normalized_subcritical_gauss_peaks_cannot_escape_on_a_moving_family_of_actual_minimal_five_turn_spirals_centered_at_their_own_positive_inner_radii
    (h:ℕ→ℂ→ℝ)(off:ℕ→ℂ)(R x b S:ℕ→ℝ){β:ℝ}(bp:0<β)(slow:β≤3/4)
    (rp:∀i,0<R i)(anchor:∀i,Complex.exp (off i)=(R i:ℂ))(sp:∀i,0≤S i)(bpos:∀i,0<b i)
    (xt:Tendsto x atTop atTop)(bt:Tendsto b atTop (𝓝 0))(seamt:Tendsto (fun i=>S i*Real.exp (-(3/4)*x i)/b i) atTop (𝓝 0)):
    let k:=2*Real.pi
    let J:=Icc (-2*k) (3*k)
    let p:=fun i z=>materialCartesianSlopeOfLogHeight (h i) 1 (z+off i)
    let Z:=physicalSpiralLogPoint
    (∀i,∀w:ℂ,0≤w.re→w.im∈J→ ContDiffAt ℝ ∞ (h i) (w+off i) ∧ coordinateMeanCurvature (logarithmicGraph (h i)) (w+off i)=0 ∧ ‖p i w‖≤1/3) →
    (∀i,∀v>0,∃T≥0,∀y≥T,∀t∈J,‖p i (Z y t)‖≤v) →
    (∀i,∀y≥0,∀t∈Icc (-2*k) (2*k),‖p i (Z y (t+k))-p i (Z y t)‖≤S i*Real.exp (-(3/4)*y)) →
    (∀i,∀y≥0,∀t∈J,‖p i (Z y t)‖≤2*b i*Real.exp (β*max (x i-y) 0)) →
    (∀ᶠ i in atTop,∃t∈Icc 0 k,b i≤2*‖p i (Z (x i) t)‖) → False:=by
  intro k J p Z data flat jump upper marks
  have kp:3<k:=by dsimp [k];linarith only [Real.pi_gt_three]
  have zx (x t:ℝ):(Z x t).re=x ∧ (Z x t).im=t:=by simp [Z,physicalSpiralLogPoint,Complex.equivRealProdCLM_symm_apply]
  have identify (z:ℂ):Z z.re z.im=z:=by apply Complex.ext <;> simp [zx]
  let l:Ultrafilter ℕ:=Ultrafilter.of atTop
  have finer:(l:Filter ℕ)≤atTop:=Ultrafilter.of_le _
  let Ω:Set ℂ:={z| -1<z.re} ∩ ({z| -1<z.im} ∩ {z|z.im<k+1})
  have op:IsOpen Ω:=(isOpen_lt continuous_const Complex.continuous_re).inter ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))
  have cv:Convex ℝ Ω:=(convex_halfSpace_re_gt _).inter ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))
  let seam:=fun i=>S i*Real.exp (-(3/4)*x i)
  let a:=fun i=>(x i:ℂ)+off i
  have expa (i:ℕ):Complex.exp (a i)=((Real.exp (x i)*R i:ℝ):ℂ):=by simp only [a,Complex.exp_add,anchor i,Complex.ofReal_mul,Complex.ofReal_exp]
  have ps (i:ℕ):0≤ seam i:=mul_nonneg (sp i) (Real.exp_pos _).le
  apply subcritical_forward_bounded_physical_gauss_peaks_are_impossible_on_true_minimal_logarithmic_half_strips_with_negligible_material_seam_and_vanishing_far_slopes l h a b seam (fun i=>Real.exp (x i)*R i) bpos (fun i=>mul_pos (Real.exp_pos _) (rp i)) expa (B:=2*Real.exp β) (C:=2) (by positivity) (by norm_num) bp.le (by linarith) (bt.mono_left finer) ps (seamt.mono_left finer) op cv
  · intro D dp
    filter_upwards [(xt.eventually_ge_atTop (D+2)).filter_mono finer] with i xi z hz zd w hw
    let u:=w-off i
    have wu:u+off i=w:=sub_add_cancel ..
    have hu:u∈ball (z+(x i:ℂ)) 1:=by
      rw [mem_ball,dist_eq_norm] at hw ⊢
      simpa only [show u-(z+(x i:ℂ))=w-(z+a i) by dsimp [u,a];abel] using hw
    obtain ⟨re,im⟩:=moving_coordinate_errors hu
    obtain ⟨wl,wh⟩:=abs_lt.mp re
    obtain ⟨tl,th⟩:=abs_lt.mp im
    have zr:|z.re|≤D:=(Complex.abs_re_le_norm z).trans zd
    have zr':=abs_le.mp zr
    have zp:z.im∈Ioo (-k) (2*k):=hz
    have wp:0≤u.re:=by linarith only [wl,xi,zr'.1]
    have wj:u.im∈J:=⟨by linarith only [tl,zp.1,kp],by linarith only [th,zp.2,kp]⟩
    obtain ⟨sm,mi,_⟩:=data i u wp wj
    rw [←wu]
    refine ⟨sm,mi,?_⟩
    have dec:max (x i-u.re) 0≤|z.re|+1:=max_le (by linarith only [wl,neg_abs_le z.re]) (by positivity)
    have ev:=Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left dec bp.le)
    have uf:=upper i u.re wp u.im wj
    change ‖p i (Z u.re u.im)‖≤_ at uf
    rw [identify] at uf
    refine uf.trans ((mul_le_mul_of_nonneg_left ev (by positivity [bpos i])).trans_eq ?_)
    rw [mul_add,mul_one,Real.exp_add];ring
  · intro z hz hz'
    let τ:ℂ:=(k:ℂ)*I
    have wz (i:ℕ):Z (x i+z.re) z.im+off i=z+a i:=by apply Complex.ext <;> simp [zx,a,add_comm,add_left_comm]
    have wz' (i:ℕ):Z (x i+z.re) (z.im+k)+off i=(z+τ)+a i:=by apply Complex.ext <;> simp [zx,τ,a,add_comm,add_left_comm,add_assoc]
    have jt:z.im∈Icc (-2*k) (2*k):=⟨by linarith only [hz.1,kp],hz.2.le⟩
    have rate:Tendsto (fun i=>Real.exp (-(3/4)*z.re)*(seam i/b i)) (l:Filter ℕ) (𝓝 0):=by simpa [seam] using (seamt.mono_left finer).const_mul (Real.exp (-(3/4)*z.re))
    apply squeeze_zero' (Eventually.of_forall (fun i=>div_nonneg (norm_nonneg _) (bpos i).le)) _ rate
    filter_upwards [(xt.eventually_ge_atTop (-z.re)).filter_mono finer] with i xi
    have u:=jump i (x i+z.re) (by linarith) z.im jt
    dsimp only [p] at u
    rw [wz',wz,mul_add,Real.exp_add] at u
    have t:=div_le_div_of_nonneg_right u (bpos i).le
    convert t using 1; dsimp [seam]; ring
  · filter_upwards [(xt.eventually_ge_atTop 3).filter_mono finer,marks.filter_mono finer] with i xi mark
    have shift (r t:ℝ):Z r t+a i=Z (r+x i) t+off i:=by apply Complex.ext <;> simp [zx,a,add_assoc]
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro z hz w hw
      let u:=w-off i
      have wu:u+off i=w:=sub_add_cancel ..
      have hu:u∈ball (z+(x i:ℂ)) 1:=by
        rw [mem_ball,dist_eq_norm] at hw ⊢
        simpa only [show u-(z+(x i:ℂ))=w-(z+a i) by dsimp [u,a];abel] using hw
      obtain ⟨re,im⟩:=moving_coordinate_errors hu
      obtain ⟨wl,_⟩:=abs_lt.mp re
      obtain ⟨tl,th⟩:=abs_lt.mp im
      change -1<z.re ∧ -1<z.im ∧ z.im<k+1 at hz
      rw [←wu]
      exact data i u (by linarith only [wl,hz.1,xi]) ⟨by linarith only [tl,hz.2.1,kp],by linarith only [th,hz.2.2,kp]⟩
    · intro r hr t ht
      change Z r t∈Ω ∧ ‖materialCartesianSlopeOfLogHeight (h i) 1 (Z r t+a i)‖≤2*b i
      refine ⟨?_,?_⟩
      · change -1<(Z r t).re ∧ -1<(Z r t).im ∧ (Z r t).im<k+1
        rw [(zx r t).1,(zx r t).2]; exact ⟨by linarith only [hr],by linarith only [ht.1],by linarith only [ht.2]⟩
      rw [shift]
      have up:=upper i (r+x i) (by linarith only [hr,xi]) t ⟨by linarith only [ht.1,kp],by linarith only [ht.2,kp]⟩
      simpa only [show max (x i-(r+x i)) 0=0 by rw [max_eq_right];linarith,mul_zero,Real.exp_zero,mul_one] using up
    · intro r hr
      change ‖materialCartesianSlopeOfLogHeight (h i) 1 (Z r k+a i)-materialCartesianSlopeOfLogHeight (h i) 1 (Z r 0+a i)‖≤ seam i*Real.exp (-(3/4)*r)
      simp only [shift]
      have u:=jump i (r+x i) (by linarith only [hr,xi]) 0 ⟨by linarith,by linarith⟩
      rw [zero_add,mul_add,Real.exp_add] at u
      convert u using 1; dsimp [seam]; ring
    · intro v vp
      obtain ⟨T,tp,ub⟩:=flat i v vp
      refine ⟨T,tp,?_⟩
      intro t ht
      change ‖materialCartesianSlopeOfLogHeight (h i) 1 (Z T t+a i)‖≤v
      rw [shift]
      exact ub _ (by linarith only [xi]) t ⟨by linarith only [ht.1,kp],by linarith only [ht.2,kp]⟩
    · obtain ⟨t,ht,hit⟩:=mark
      refine ⟨t,ht,?_⟩
      change b i≤2*‖materialCartesianSlopeOfLogHeight (h i) 1 (Z 0 t+a i)‖
      rw [shift,zero_add];exact hit
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.normalized_subcritical_gauss_peaks_cannot_escape_on_a_moving_family_of_actual_minimal_five_turn_spirals_centered_at_their_own_positive_inner_radii
