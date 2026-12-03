import TwoAxisHelicoid.ExponentialPowerRay
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace TwoAxisHelicoid
open Complex Filter Set Topology
open scoped Topology RealInnerProductSpace

private theorem exponential_power_polar (m : ℤ) (μ : ℂ) {t : ℝ} (ht : 0<t) :
    exponentialPowerRay m μ t=‖exponentialPowerRay m μ t‖*exp (((μ.im*t:ℝ):ℂ)*I) := by
  have split : μ*(t:ℂ)=((μ.re*t:ℝ):ℂ)+((μ.im*t:ℝ):ℂ)*I := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  rw [exponentialPowerRay_norm _ _ ht,exponentialPowerRay,split,exp_add]
  simp only [ofReal_mul,ofReal_exp,mul_assoc]

/-- A nonzero exponential-power position asymptote provides a continuous
lift of the true polar angle on the tail. Its difference from the linear
angle tends to the argument of the leading coefficient. -/
theorem growing_ray_continuous_angle {W : ℝ → ℂ} (m : ℤ) {μ q : ℂ} (nq : q≠0)
    (cw : ∀ᶠ t in atTop, ContinuousAt W t)
    (ratio : Tendsto (fun t => W t/exponentialPowerRay m μ t) atTop (𝓝 q)) :
    ∃ θ : ℝ → ℝ, (∀ᶠ t in atTop, ContinuousAt θ t ∧ W t=‖W t‖*exp ((θ t:ℂ)*I)) ∧
      Tendsto (fun t => θ t-μ.im*t) atTop (𝓝 q.arg) := by
  let U := exponentialPowerRay m μ
  let V := fun t : ℝ => W t/U t/q
  let θ := fun t : ℝ => μ.im*t+q.arg+(V t).arg
  have limit : Tendsto V atTop (𝓝 1) := by simpa only [div_self nq] using ratio.div_const q
  have angle := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp limit
  refine ⟨θ,?_,?_⟩
  · filter_upwards [cw,eventually_gt_atTop (0:ℝ),limit.eventually (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)] with t ct ht slit
    have un : U t≠0 := mul_ne_zero (ofReal_ne_zero.mpr (zpow_ne_zero _ ht.ne')) (exp_ne_zero _)
    have cu := (exponentialPowerRay_derivatives m μ ht).1.continuousAt
    have cv : ContinuousAt V t := (ct.div cu un).div_const q
    refine ⟨((continuousAt_const.mul continuousAt_id).add_const q.arg).add ((Complex.continuousAt_arg slit).comp cv),?_⟩
    have factor : W t=U t*q*V t := by dsimp only [V]; field_simp [un,nq]
    calc
      W t = U t*q*V t := factor
      _ = (‖U t*q*V t‖:ℂ)*exp ((θ t:ℂ)*I) := by
        simp only [θ,norm_mul,ofReal_mul,ofReal_add,add_mul,exp_add]
        calc
          _ = ((‖U t‖:ℂ)*exp (((μ.im*t:ℝ):ℂ)*I))*((‖q‖:ℂ)*exp ((q.arg:ℂ)*I))*
              ((‖V t‖:ℂ)*exp (((V t).arg:ℂ)*I)) := by
                rw [←exponential_power_polar _ _ ht,norm_mul_exp_arg_mul_I,norm_mul_exp_arg_mul_I]
          _ = _ := by push_cast; ring
      _ = _ := by rw [←factor]
  · have al : Tendsto (fun t => (V t).arg) atTop (𝓝 0) := by simpa only [Function.comp_def,Complex.arg_one] using angle
    have sum := al.const_add q.arg
    rw [add_zero] at sum
    exact sum.congr fun t => by dsimp only [θ]; ring

/-- Relative radial velocity tending to a complex number with positive real
part makes the actual radius strictly increasing, even if the curve spirals. -/
theorem growing_ray_eventually_increasing_radius {W D U : ℝ → ℂ} {q μ : ℂ}
    (nq : q≠0) (pos : 0<μ.re) (esc : Tendsto (fun t => ‖U t‖) atTop atTop)
    (regular : ∀ᶠ t in atTop, HasDerivAt W (D t) t)
    (wr : Tendsto (fun t => W t/U t) atTop (𝓝 q))
    (dr : Tendsto (fun t => D t/U t) atTop (𝓝 (μ*q))) :
    Tendsto (fun t => ‖W t‖) atTop atTop ∧ ∃ a : ℝ, StrictMonoOn (fun t => ‖W t‖) (Ici a) := by
  have grow : Tendsto (fun t => ‖W t‖) atTop atTop := by
    apply (esc.atTop_mul_pos (norm_pos_iff.mpr nq) wr.norm).congr'
    filter_upwards [esc.eventually_gt_atTop 0] with t ht
    rw [norm_div]
    field_simp [ht.ne']
  have rat : Tendsto (fun t => D t/W t) atTop (𝓝 μ) := by
    have a := dr.div wr nq
    rw [mul_div_cancel_right₀ _ nq] at a
    apply a.congr'
    filter_upwards [esc.eventually_gt_atTop 0] with t ht
    change (D t/U t)/(W t/U t)=D t/W t
    exact div_div_div_cancel_right₀ (norm_pos_iff.mp ht) _ _
  have realpos : ∀ᶠ t in atTop, 0<(D t/W t).re := (continuous_re.continuousAt.tendsto.comp rat).eventually (lt_mem_nhds pos)
  have good : ∀ᶠ t in atTop, HasDerivAt (fun x => ‖W x‖^2) (2*inner ℝ (W t) (D t)) t ∧ 0<2*inner ℝ (W t) (D t) := by
    filter_upwards [regular,realpos,grow.eventually_gt_atTop 0] with t dt rp npos
    have nw : W t≠0 := norm_pos_iff.mp npos
    have alg (x y : ℂ) : inner ℝ x (y*x) = y.re*normSq x := by
      simp only [Complex.inner,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
      ring
    have eq := alg (W t) (D t/W t)
    rw [div_mul_cancel₀ _ nw] at eq
    exact ⟨dt.norm_sq,by rw [eq]; exact mul_pos (by norm_num) (mul_pos rp (Complex.normSq_pos.mpr nw))⟩
  obtain ⟨a,ha⟩ := eventually_atTop.mp good
  have sm : StrictMonoOn (fun t => ‖W t‖^2) (Ici a) :=
    strictMonoOn_of_deriv_pos (convex_Ici _) (fun x hx => (ha x hx).1.continuousAt.continuousWithinAt)
      (fun x hx => by have eq := ha x (interior_subset hx); rw [eq.1.deriv]; exact eq.2)
  exact ⟨grow,a,fun x hx y hy ord => (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sm hx hy ord)⟩
end TwoAxisHelicoid
