import TwoAxisHelicoid.PaperSpinPlanarThreeBoundaryDisks
import TwoAxisHelicoid.PaperSpinSaddleExteriorComponents

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex Metric Manifold
open scoped Manifold ContDiff

def spinQuarticLobe (b : Bool) (t : ℝ) : ℂ :=
  let y:=spinMorseArmSign b * Real.sqrt (1-t^2)
  ⟨-t*y,y⟩
def spinQuarticLobeRead (z : ℂ) := -z.re/z.im

theorem spinQuarticLobe_sq {t : ℝ} (b : Bool) (ht : t^2<1) : (spinQuarticLobe b t).im^2=1-t^2 := by
  change (spinMorseArmSign b*Real.sqrt (1-t^2))^2=1-t^2
  rw [mul_pow,spinMorseArm_sign_sq,one_mul,Real.sq_sqrt (by linarith)]

theorem spinQuarticLobe_im_ne {t : ℝ} (b : Bool) (ht : t^2<1) : (spinQuarticLobe b t).im≠0 := by
  intro he
  have g:=spinQuarticLobe_sq b ht
  rw [he,zero_pow (by decide : 2≠0)] at g
  linarith

theorem spinQuarticLobe_height {t : ℝ} (b : Bool) (ht : t^2<1) : spinPlanarMorseHeight (spinQuarticLobe b t)=0 := by
  let y:=(spinQuarticLobe b t).im
  have eq:y^2=1-t^2:=spinQuarticLobe_sq b ht
  change (-t*y)^2+y^4-y^2=0
  rw [show y^4=(y^2)^2 by ring,mul_pow,neg_sq,eq]
  ring

theorem spinQuarticLobe_read {t : ℝ} (b : Bool) (ht : t^2<1) : spinQuarticLobeRead (spinQuarticLobe b t)=t := by
  change -(-t*(spinQuarticLobe b t).im)/(spinQuarticLobe b t).im=t
  rw [neg_mul,neg_neg,mul_div_cancel_right₀ _ (spinQuarticLobe_im_ne b ht)]

theorem spinQuarticLobe_read_write {z : ℂ} (h : spinPlanarMorseHeight z=0) (nz : z.im≠0) :
    (spinQuarticLobeRead z)^2=1-z.im^2 ∧
    spinQuarticLobe (decide (0<z.im)) (spinQuarticLobeRead z)=z := by
  change z.re^2+z.im^4-z.im^2=0 at h
  have eq:(spinQuarticLobeRead z)^2=1-z.im^2:=by
    rw [spinQuarticLobeRead,div_pow,neg_sq,div_eq_iff (pow_ne_zero 2 nz)]
    linarith only [h,show (1-z.im^2)*z.im^2=z.im^2-z.im^4 by ring]
  refine ⟨eq,?_⟩
  have im:(spinQuarticLobe (decide (0<z.im)) (spinQuarticLobeRead z)).im=z.im:=by
    change spinMorseArmSign _*Real.sqrt (1-(spinQuarticLobeRead z)^2)=z.im
    rw [eq,sub_sub_cancel,Real.sqrt_sq_eq_abs,spinMorseArm_sign_read]
  apply Complex.ext _ im
  change -(spinQuarticLobeRead z)*(spinQuarticLobe _ _).im=z.re
  rw [im,spinQuarticLobeRead,neg_div,neg_neg,div_mul_cancel₀ _ nz]

theorem spinQuarticLobe_smooth (b : Bool) {t : ℝ} (ht : t^2<1) : ContDiffAt ℝ ∞ (spinQuarticLobe b) t := by
  have hs:ContDiffAt ℝ ∞ (fun r:ℝ=>spinMorseArmSign b*Real.sqrt (1-r^2)) t :=
    contDiffAt_const.mul ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt (by change 1-t^2≠0;linarith))
  exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp t ((contDiffAt_id.neg.mul hs).prodMk hs)

theorem spinQuarticLobe_regular (b : Bool) {t : ℝ} (ht : t^2<1) : SmoothRegularSurfaceGerm (spinQuarticLobe b) t := by
  have sm:=spinQuarticLobe_smooth b ht
  have ds:=sm.differentiableAt (by simp)
  have rd: DifferentiableAt ℝ spinQuarticLobeRead (spinQuarticLobe b t):=
    by
      have p:ContDiffAt ℝ ∞ (fun z:ℂ=> -z.re) (spinQuarticLobe b t):=Complex.reCLM.contDiff.contDiffAt.neg
      have q:ContDiffAt ℝ ∞ (fun z:ℂ=> z.im) (spinQuarticLobe b t):=Complex.imCLM.contDiff.contDiffAt
      exact (p.div q (spinQuarticLobe_im_ne b ht)).differentiableAt (by simp)
  have ev:spinQuarticLobeRead ∘ spinQuarticLobe b =ᶠ[𝓝 t] id:=by
    filter_upwards [(continuous_id.pow 2).continuousAt (Iio_mem_nhds ht)] with u hu
    exact spinQuarticLobe_read b hu
  have vel : deriv (spinQuarticLobe b) t≠0:=by
    intro bad
    have d:HasDerivAt (spinQuarticLobeRead ∘ spinQuarticLobe b) 0 t:=by
      simpa only [bad,map_zero] using rd.hasFDerivAt.comp_hasDerivAt t ds.hasDerivAt
    have eq:=d.congr_of_eventuallyEq ev.symm
    have one:=eq.unique (hasDerivAt_id t)
    norm_num at one
  exact ⟨sm.contMDiffAt,vel⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinQuarticLobe_read_write
#print axioms TwoAxisHelicoid.Paper.spinQuarticLobe_regular
