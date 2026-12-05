import TwoAxisHelicoid.PaperARealHeightAndItsPhysicalConjugateWithRelativeGradientBoundsHaveVanishingDisplacementOnAnyBoundedPathStartingAtAHeightTendingToZero
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Metric Topology
open scoped Topology
theorem every_finite_radial_and_fractional_turn_displacement_of_a_true_quadrant_conjugate_is_bounded_by_a_fixed_multiple_of_its_height_at_that_exact_marked_turn
    (h v:ℂ→ℝ)(ch:Continuous h)(cv:Continuous v){k K:ℝ}(kn:k≠0)(kp:0≤K)
    (field:∀z:ℂ,0<z.re → 0<z.im/k → 0≤h z ∧ DifferentiableAt ℝ h z ∧ DifferentiableAt ℝ v z ∧
      ∀d:ℂ,|fderiv ℝ h z d|≤K*h z*‖d‖ ∧ |fderiv ℝ v z d|≤K*h z*‖d‖)
    {M u t:ℝ}(up:0<u)(ub:u≤M)(t0:0≤t)(t1:t≤1)(j:ℕ)(jp:0<j)(hp:0≤h ⟨0,k*(j:ℝ)⟩):
    |v ⟨u,k*((j:ℝ)+t)⟩-v ⟨0,k*(j:ℝ)⟩| ≤ (K*(M+|k|)*Real.exp (K*(M+|k|)))*h ⟨0,k*(j:ℝ)⟩:=by
  let p:ℂ:=⟨0,k*(j:ℝ)⟩
  let w:ℂ:=⟨u,k*t⟩
  let γ(s:ℝ):ℂ:=p+s • w
  have ds(s:ℝ):HasDerivAt γ w s:=by simpa only [one_smul,γ,id_eq] using ((hasDerivAt_id s).smul_const w).const_add p
  have cg:Continuous γ:=continuous_iff_continuousAt.mpr (fun s=>(ds s).continuousAt)
  have re(s:ℝ):(γ s).re=s*u:=by simp [γ,p,w]
  have im(s:ℝ):(γ s).im/k=(j:ℝ)+s*t:=by simp only [γ,Complex.add_im,Complex.smul_im,smul_eq_mul,p,w,add_div];field_simp
  have pos(s:ℝ)(hs:s∈Ioo (0:ℝ) 1):0<(γ s).re ∧ 0<(γ s).im/k:=by
    rw [re,im];exact ⟨mul_pos hs.1 up,add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr jp) (mul_nonneg hs.1.le t0)⟩
  have endpt:γ 1=⟨u,k*((j:ℝ)+t)⟩:=by apply Complex.ext <;> simp [γ,p,w,mul_add]
  have start:γ 0=p:=by simp [γ]
  have nw:‖w‖ ≤ M+|k|:=by
    have plus:w=(u:ℂ)+(k*t:ℝ) • I:=by apply Complex.ext <;> simp [w]
    rw [plus]
    apply (norm_add_le _ _).trans
    rw [Complex.norm_real,Real.norm_of_nonneg up.le,norm_smul,Complex.norm_I,mul_one,Real.norm_eq_abs,abs_mul,abs_of_nonneg t0]
    exact add_le_add ub (mul_le_of_le_one_right (abs_nonneg k) t1)
  let A:=K*(M+|k|)
  have ap:0≤A:=mul_nonneg kp (add_nonneg (up.le.trans ub) (abs_nonneg _))
  let dh(s:ℝ):=fderiv ℝ h (γ s) w
  let dv(s:ℝ):=fderiv ℝ v (γ s) w
  have bounds(s:ℝ)(hs:s∈Ioo (0:ℝ) 1):HasDerivAt (h∘γ) (dh s) s ∧ HasDerivAt (v∘γ) (dv s) s ∧ dh s≤A*h (γ s) ∧ |dv s|≤A*h (γ s):=by
    obtain ⟨zh,zq⟩:=pos s hs
    obtain ⟨hn,hd,vd,est⟩:=field _ zh zq
    have cap:K*h (γ s)*‖w‖≤A*h (γ s):=by
      calc _ ≤ K*h (γ s)*(M+|k|):=mul_le_mul_of_nonneg_left nw (mul_nonneg kp hn)
           _=A*h (γ s):=by dsimp only [A];ring
    exact ⟨hd.hasFDerivAt.comp_hasDerivAt s (ds s),vd.hasFDerivAt.comp_hasDerivAt s (ds s),(le_abs_self _).trans ((est w).1.trans cap),(est w).2.trans cap⟩
  have hh:(0:ℝ)≤(h∘γ) 0:=by simpa only [comp_apply,start,p] using hp
  have est:=on_a_unit_parameter_interval_a_relative_height_differential_bound_controls_the_entire_companion_displacement_by_the_starting_height_times_an_explicit_gronwall_factor (h∘γ) (v∘γ) dh dv ap hh (ch.comp cg).continuousOn (cv.comp cg).continuousOn (fun s hs=>(bounds s hs).1) (fun s hs=>(bounds s hs).2.1) (fun s hs=>(bounds s hs).2.2.1) (fun s hs=>(bounds s hs).2.2.2)
  simpa only [A,comp_apply,start,endpt,p] using est
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_finite_radial_and_fractional_turn_displacement_of_a_true_quadrant_conjugate_is_bounded_by_a_fixed_multiple_of_its_height_at_that_exact_marked_turn
