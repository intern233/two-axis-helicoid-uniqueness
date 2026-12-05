import TwoAxisHelicoid.PaperAnExplicitGenuineHolomorphicHalfplaneParametrizationStaysInsideTheOneSidedQuadraticExteriorHornAndHasAnExactInverseOnEverySufficientlyHighVerticalSamplingColumn
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology
def genuineQuadraticColumnRoot(A L y:ℝ):ℂ:=Complex.sqrt (I*((L:ℂ)+(y:ℂ)*I)-(A:ℂ)^2/4)
theorem the_true_quadratic_horn_sampling_root_has_large_positive_imaginary_part
    (A L y:ℝ)(ap:0<A)(lp:0<L)(high:4*A^2≤y):2*A≤(genuineQuadraticColumnRoot A L y).im:=by
  let x:ℂ:=I*((L:ℂ)+(y:ℂ)*I)-(A:ℂ)^2/4
  have i:x.im=L:=by simp [x,pow_two,Complex.mul_re,Complex.mul_im]
  have r:x.re= -y-A^2/4:=by simp [x,pow_two,Complex.mul_re,Complex.mul_im]
  obtain ⟨_,si,eq,_⟩:=the_genuine_square_root_of_any_strict_upper_halfplane_point_has_positive_real_and_imaginary_components_with_exact_squared_relations (show 0<x.im by rwa [i])
  rw [r] at eq
  change 2*A≤(Complex.sqrt x).im
  nlinarith [sq_nonneg (Complex.sqrt x).re,sq_nonneg ((Complex.sqrt x).im-2*A)]
/-- The exact inverse of the analytic halfplane-to-horn map distorts the height difference of any two sufficiently high vertical samples by at most one quarter of their height separation, uniformly along the whole unbounded column. -/
theorem the_exact_high_cylinder_column_preimages_in_the_full_holomorphic_halfplane_have_vertical_gaps_between_three_quarters_and_five_quarters_of_the_true_angular_gaps
    (A L y y':ℝ)(ap:0<A)(lp:0<L)(high:4*A^2≤y)(ord:y≤y'):
    let w:=genuineQuadraticHornColumnPreimage A L y
    let w':=genuineQuadraticHornColumnPreimage A L y'
    3*(y'-y)/4≤w'.im-w.im ∧ w'.im-w.im≤5*(y'-y)/4:=by
  let s:=genuineQuadraticColumnRoot A L y
  let s':=genuineQuadraticColumnRoot A L y'
  have h:2*A≤s.im:=the_true_quadratic_horn_sampling_root_has_large_positive_imaginary_part _ _ _ ap lp high
  have h':2*A≤s'.im:=the_true_quadratic_horn_sampling_root_has_large_positive_imaginary_part _ _ _ ap lp (high.trans ord)
  have low:4*A≤‖s'+s‖:=by
    have z:=Complex.im_le_norm (s'+s)
    rw [Complex.add_im] at z
    linarith
  have rel:(s'-s)*(s'+s)= -((y'-y:ℝ):ℂ):=by
    have t:(s'-s)*(s'+s)=s'^2-s^2:=by ring
    rw [t,show s'^2=_ from complex_sqrt_square _,show s^2=_ from complex_sqrt_square _]
    push_cast
    linear_combination (norm:=ring_nf) ((y':ℂ)-(y:ℂ))*Complex.I_sq
  have product:=congrArg norm rel
  rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ord)] at product
  have diff:A*‖s'-s‖≤(y'-y)/4:=by nlinarith [mul_le_mul_of_nonneg_left low (norm_nonneg (s'-s))]
  have v:A*|s'.im-s.im|≤(y'-y)/4:=by
    have d:=Complex.abs_im_le_norm (s'-s)
    rw [Complex.sub_im] at d
    exact (mul_le_mul_of_nonneg_left d ap.le).trans diff
  have f(t:ℝ):(genuineQuadraticHornColumnPreimage A L t).im=t+A^2/2-A*(genuineQuadraticColumnRoot A L t).im:=by simp [genuineQuadraticHornColumnPreimage,genuineQuadraticColumnRoot,pow_two,Complex.mul_im,Complex.mul_re]
  dsimp only
  rw [f,f]
  change 3*(y'-y)/4≤(y'+A^2/2-A*s'.im)-(y+A^2/2-A*s.im) ∧ (y'+A^2/2-A*s'.im)-(y+A^2/2-A*s.im)≤5*(y'-y)/4
  have b₁:=mul_le_mul_of_nonneg_left (le_abs_self (s'.im-s.im)) ap.le
  have b₂:=mul_le_mul_of_nonneg_left (neg_abs_le (s'.im-s.im)) ap.le
  constructor <;>nlinarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_exact_high_cylinder_column_preimages_in_the_full_holomorphic_halfplane_have_vertical_gaps_between_three_quarters_and_five_quarters_of_the_true_angular_gaps
