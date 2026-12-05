import TwoAxisHelicoid.PaperTheRadialChangeOfTheAngularIntegralOfTheGaussCoordinateAgainstTheLogarithmicHorizontalDifferentialIsControlledByPhysicalFullTurnDifferences
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Topology MeasureTheory
open scoped Interval ContDiff
/-- For an actual circle with horizontal radius r, a small relative horizontal
position and derivative error suffices to read off a Gauss value from the
logarithmic angular integral. -/
theorem the_complex_angular_moment_on_a_nearly_flat_physical_circle_recovers_its_marked_gauss_coordinate_up_to_the_normal_and_horizontal_errors
    {k r δ η M:ℝ}(kp:0<k)(rp:0<r)(small:η≤1/2)(mp:0≤M)
    (W Wθ G Q:ℝ→ℂ)(g:ℂ)(bound:‖g‖≤M)
    (field:∀t∈Icc (0:ℝ) k,‖Q t‖=r ∧ ‖W t-Q t‖≤η*r ∧ ‖Wθ t-I*Q t‖≤η*r ∧ ‖G t-g‖≤δ)
    (integrable:IntervalIntegrable (fun t=>G t/W t*Wθ t) volume 0 k):
    ‖(∫t in 0..k,G t/W t*Wθ t)-(k:ℂ)*I*g‖≤k*(4*δ+10*M*η):=by
  let v(t:ℝ):=G t/W t*Wθ t
  have est(t:ℝ)(ht:t∈Icc (0:ℝ) k):‖v t-I*g‖≤4*δ+10*M*η:=by
    obtain ⟨norm,pos,der,angle⟩:=field t ht
    have p₀:0<‖Q t‖:=norm ▸ rp
    have v₀:‖I*Q t‖=r:=by rw [norm_mul,norm_I,one_mul,norm]
    have err:η*r≤r/2:=by nlinarith only [mul_le_mul_of_nonneg_right small rp.le]
    have wlo:r/2≤‖W t‖:=by
      have n:=norm_sub_norm_le (Q t) (W t)
      rw [norm,norm_sub_rev] at n
      linarith only [n,pos,err]
    have whi:‖Wθ t‖≤2*r:=by
      have n:=norm_sub_norm_le (Wθ t) (I*Q t)
      rw [v₀] at n
      linarith only [n,der,err,rp]
    have comp:=normalized_holomorphic_radial_form_difference_is_controlled_by_its_three_actual_full_turn_differences rp mp bound
      (show r/2≤‖Q t‖ by rw [norm];linarith only [rp]) wlo (show ‖I*Q t‖≤2*r by rw [v₀];linarith only [rp]) whi (g₁:=G t)
    have id:g/Q t*(I*Q t)=I*g:=by field_simp [norm_pos_iff.mp p₀]
    rw [id] at comp
    apply comp.trans
    have d:2*‖Wθ t-I*Q t‖/r≤2*η:= (div_le_iff₀ rp).mpr (by linarith only [der])
    have p:8*‖W t-Q t‖/r≤8*η:=(div_le_iff₀ rp).mpr (by linarith only [pos])
    have z:=mul_le_mul_of_nonneg_left (add_le_add d p) mp
    nlinarith only [z,angle]
  have eq:(∫ t in 0..k,v t)-(k:ℂ)*I*g=∫ t in 0..k,v t-I*g:=by
    rw [intervalIntegral.integral_sub integrable intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,Complex.real_smul]
    ring
  change ‖(∫ t in 0..k,v t)-(k:ℂ)*I*g‖≤_
  rw [eq]
  have ib:=intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) (f:=fun t=>v t-I*g) kp.le (g:=fun _=>4*δ+10*M*η)
    (Filter.Eventually.of_forall fun t ht=>est t ⟨ht.1.le,ht.2⟩) intervalIntegrable_const
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using ib

theorem gauss_marks_at_two_physical_radii_stay_close_if_their_true_angular_moments_are_near_and_their_radial_seam_has_small_cost
    {k e₀ e₁ B:ℝ}(kp:0<k){g₀ g₁ A₀ A₁:ℂ}
    (lo:‖A₀-(k:ℂ)*I*g₀‖≤k*e₀)(hi:‖A₁-(k:ℂ)*I*g₁‖≤k*e₁)(seam:‖A₁-A₀‖≤B):
    ‖g₁-g₀‖≤e₀+e₁+B/k:=by
  have eq:(k:ℂ)*I*(g₁-g₀)=((k:ℂ)*I*g₁-A₁)+(A₁-A₀)+(A₀-(k:ℂ)*I*g₀):=by ring
  have bound:= (norm_add_le (((k:ℂ)*I*g₁-A₁)+(A₁-A₀)) (A₀-(k:ℂ)*I*g₀)).trans (add_le_add (norm_add_le _ _) (le_refl _))
  rw [←eq,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg kp.le,norm_I,mul_one,norm_sub_rev ((k:ℂ)*I*g₁) A₁] at bound
  have target:k*‖g₁-g₀‖≤k*e₁+B+k*e₀:=bound.trans (add_le_add (add_le_add hi seam) lo)
  have result:(e₀+e₁+B/k)*k=k*e₁+B+k*e₀:=by field_simp;ring
  exact le_of_mul_le_mul_right (by simpa only [mul_comm ‖g₁-g₀‖ k] using target.trans_eq result.symm) kp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_complex_angular_moment_on_a_nearly_flat_physical_circle_recovers_its_marked_gauss_coordinate_up_to_the_normal_and_horizontal_errors
#print axioms TwoAxisHelicoid.Paper.gauss_marks_at_two_physical_radii_stay_close_if_their_true_angular_moments_are_near_and_their_radial_seam_has_small_cost
