import TwoAxisHelicoid.PaperContinuousHolomorphicNonzeroSquare
import TwoAxisHelicoid.PaperAFullRightHalfPlanePositiveHolomorphicFunctionWithFiniteRealSamplingBudgetHasImaginaryPartialSumsEscapingToOneInfinityOnEverySeparatedCoarselyLinearColumn
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology
def genuineQuadraticHornMap (B A:ℝ)(w:ℂ):ℂ:=(B:ℂ)+w+(A:ℂ)*Complex.sqrt (I*w)
def genuineQuadraticHornColumnPreimage (A L y:ℝ):ℂ:=
  let T:ℂ:=(L:ℂ)+(y:ℂ)*I
  T+I*((A:ℂ)^2/2)-(A:ℂ)*Complex.sqrt (I*T-(A:ℂ)^2/4)
theorem the_genuine_square_root_of_any_strict_upper_halfplane_point_has_positive_real_and_imaginary_components_with_exact_squared_relations
    {z:ℂ}(pos:0<z.im):let s:=Complex.sqrt z
    0<s.re ∧ 0<s.im ∧ s.re^2-s.im^2=z.re ∧ 2*s.re*s.im=z.im:=by
  let s:=Complex.sqrt z
  have sq:s^2=z:=complex_sqrt_square z
  have nn:0≤s.re:=by change 0≤(z^(2⁻¹:ℂ)).re;rw [Complex.cpow_inv_two_re];exact Real.sqrt_nonneg _
  have m:=congrArg Complex.im sq
  have r:=congrArg Complex.re sq
  simp only [pow_two,Complex.mul_re,Complex.mul_im] at r m
  have rp:0<s.re:=by by_contra h;have zero:s.re=0:=le_antisymm (le_of_not_gt h) nn;rw [zero] at m;nlinarith
  have ip:0<s.im:=by by_contra h;nlinarith [mul_nonpos_of_nonneg_of_nonpos rp.le (le_of_not_gt h)]
  exact ⟨rp,ip,by linarith,by linarith⟩
/-- The map is holomorphic on the full right halfplane. Its image is to the right of the chosen line and above the exact negative parabolic wall of coefficient 1/A². -/
theorem the_explicit_holomorphic_quadratic_horn_map_sends_the_entire_right_halfplane_to_the_actual_parabolic_region
    (B A:ℝ)(ap:0<A):AnalyticOnNhd ℂ (genuineQuadraticHornMap B A) {w|0<w.re} ∧
    ∀w,0<w.re→B<(genuineQuadraticHornMap B A w).re ∧
      -((genuineQuadraticHornMap B A w).re-B)^2/A^2<(genuineQuadraticHornMap B A w).im:=by
  have upper(w:ℂ)(wp:0<w.re):0<(I*w).im:=by simpa [Complex.mul_im] using wp
  constructor
  · intro w hw
    have slit:I*w∈Complex.slitPlane:=Or.inr (upper w hw).ne'
    have sq:AnalyticAt ℂ Complex.sqrt (I*w):=Complex.differentiableOn_sqrt.analyticAt (Complex.isOpen_slitPlane.mem_nhds slit)
    exact (analyticAt_const.add analyticAt_id).add (analyticAt_const.mul (sq.comp (analyticAt_const.mul analyticAt_id)))
  · intro w wp
    let s:=Complex.sqrt (I*w)
    obtain ⟨sr,si,rs,is'⟩:=the_genuine_square_root_of_any_strict_upper_halfplane_point_has_positive_real_and_imaginary_components_with_exact_squared_relations (upper w wp)
    have rx:(genuineQuadraticHornMap B A w).re=B+w.re+A*s.re:=by simp [genuineQuadraticHornMap,s,Complex.mul_re]
    have iy:(genuineQuadraticHornMap B A w).im=w.im+A*s.im:=by simp [genuineQuadraticHornMap,s,Complex.mul_im]
    rw [rx,iy]
    have eq:s.re^2-s.im^2= -w.im:=by simpa [Complex.mul_re,s] using rs
    constructor
    · nlinarith [mul_pos ap sr]
    · rw [neg_div,neg_lt,lt_div_iff₀ (sq_pos_of_pos ap)]
      nlinarith [sq_nonneg w.re,mul_pos (mul_pos ap sr) wp,mul_pos (sq_pos_of_pos ap) (sq_pos_of_pos si),mul_pos (sq_pos_of_pos ap) (mul_pos ap si)]
/-- The algebraic inverse on a vertical target column stays in a fixed nondegenerate horizontal strip and lands at exactly the requested complex sample, without angle or height error. -/
theorem every_sufficiently_high_target_on_a_vertical_quadratic_horn_column_has_an_exact_right_halfplane_preimage_of_uniform_horizontal_width
    (B A L y:ℝ)(ap:0<A)(lp:0<L)(high:4*A^2≤y):
    let w:=genuineQuadraticHornColumnPreimage A L y
    L/2≤w.re ∧ w.re≤L ∧ genuineQuadraticHornMap B A w=((B+L:ℝ):ℂ)+(y:ℂ)*I:=by
  let T:ℂ:=(L:ℂ)+(y:ℂ)*I
  let ξ:=I*T-(A:ℂ)^2/4
  let s:=Complex.sqrt ξ
  let w:=genuineQuadraticHornColumnPreimage A L y
  have im:ξ.im=L:=by simp [ξ,T,pow_two,Complex.mul_re,Complex.mul_im]
  have re:ξ.re= -y-A^2/4:=by simp [ξ,T,pow_two,Complex.mul_re,Complex.mul_im]
  have pos:0<ξ.im:=im▸lp
  obtain ⟨sr,si,rs,ii⟩:=the_genuine_square_root_of_any_strict_upper_halfplane_point_has_positive_real_and_imaginary_components_with_exact_squared_relations pos
  change s.re^2-s.im^2=ξ.re at rs
  change 2*s.re*s.im=ξ.im at ii
  rw [im] at ii
  rw [re] at rs
  have height:2*A≤s.im:=by nlinarith [sq_nonneg s.re,sq_nonneg (s.im-2*A)]
  have wr:w.re=L-A*s.re:=by simp [w,genuineQuadraticHornColumnPreimage,T,s,ξ,pow_two,Complex.mul_re,Complex.mul_im]
  have low:L/2≤w.re:=by rw [wr];nlinarith [mul_le_mul_of_nonneg_left height sr.le]
  have hi:w.re≤L:=by rw [wr];nlinarith [mul_nonneg ap.le sr.le]
  refine ⟨low,hi,?_⟩
  have sq:s^2=ξ:=complex_sqrt_square ξ
  let u:=s-I*(A:ℂ)/2
  have uq:u^2=I*w:=by
    change (s-I*(A:ℂ)/2)^2=I*(T+I*((A:ℂ)^2/2)-(A:ℂ)*s)
    change s^2=I*T-(A:ℂ)^2/4 at sq
    linear_combination sq-(A:ℂ)^2/4*Complex.I_sq
  have up:0<u.re:=by simpa [u,Complex.mul_re] using sr
  have iw:0<(I*w).im:=by simp [Complex.mul_im];linarith
  have pp:0<(Complex.sqrt (I*w)).re:=(the_genuine_square_root_of_any_strict_upper_halfplane_point_has_positive_real_and_imaginary_components_with_exact_squared_relations iw).1
  have root:Complex.sqrt (I*w)=u:=by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((complex_sqrt_square (I*w)).trans uq.symm) with yes|no
    · exact yes
    · have bad:=congrArg Complex.re no
      rw [Complex.neg_re] at bad
      linarith
  change (B:ℂ)+w+(A:ℂ)*Complex.sqrt (I*w)=_
  rw [root]
  change (B:ℂ)+(T+I*((A:ℂ)^2/2)-(A:ℂ)*s)+(A:ℂ)*(s-I*(A:ℂ)/2)=_
  dsimp only [T]
  push_cast
  ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_explicit_holomorphic_quadratic_horn_map_sends_the_entire_right_halfplane_to_the_actual_parabolic_region
#print axioms TwoAxisHelicoid.Paper.every_sufficiently_high_target_on_a_vertical_quadratic_horn_column_has_an_exact_right_halfplane_preimage_of_uniform_horizontal_width
