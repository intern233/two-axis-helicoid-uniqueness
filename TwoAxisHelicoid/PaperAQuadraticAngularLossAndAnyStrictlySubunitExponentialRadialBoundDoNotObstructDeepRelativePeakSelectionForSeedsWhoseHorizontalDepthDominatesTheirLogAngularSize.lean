import TwoAxisHelicoid.PaperAWeightedPeakSelectionOnIncreasingHorizontalHalfPlanesControlsAllTranslatedAngularDeficitsByTheSameSubcriticalExponentialAndKeepsTheirCentersDeep
import TwoAxisHelicoid.PaperPolynomialAngularFactorsInAnOrderedHeightGapAreUniformlyAbsorbedByAnyPositiveExponentialOfDistanceFromAnActualLogarithmicSeed
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Metric Topology
open scoped Topology
theorem a_quadratic_angular_loss_and_subcritical_radial_exponential_growth_still_allow_deep_exponential_peak_selection_at_logarithmic_seeds_whose_depth_dominates_their_log_size
    {ι:Type*}{l:Filter ι}(p:ℂ→ℝ)(s:ι→ℂ){θ α c B:ℝ}(a0:0≤α)(atθ:α<θ)(cp:0<c)(bp:0≤B)
    (domain:∀i,1≤(s i).re)(hit:∀i,c≤p (s i))
    (budget:∀z:ℂ,1≤z.re → p z≤B*(1+‖z‖)^2*Real.exp (α*z.re))
    (seeds:Tendsto (fun i=>(1+‖s i‖)^2*Real.exp (-(θ/2)*(s i).re)) l (𝓝 0)):
    ∃w:ι→ℂ,(∀i,1≤(w i).re ∧ c/2<p (w i)) ∧ Tendsto (fun i=>(w i).re) l atTop ∧
        ∀(i:ι)(z:ℂ),1≤z.re → p z ≤ 2*p (w i)*Real.exp (θ*dist z (w i)):=by
  have tp:0<θ:=a0.trans_lt atθ
  have axis(z w:ℂ):z.re ≤ w.re+dist z w:=by
    have q:=Complex.re_le_norm (z-w)
    rw [Complex.sub_re,←dist_eq_norm] at q
    linarith
  obtain ⟨C,cp₀,Cbound⟩:=the_square_polynomial_size_of_any_logarithmic_coordinate_is_bounded_by_its_reference_size_times_an_arbitrarily_small_exponential_of_the_distance (sub_pos.mpr atθ)
  obtain ⟨S,sp,Sbound⟩:=the_square_polynomial_size_of_any_logarithmic_coordinate_is_bounded_by_its_reference_size_times_an_arbitrarily_small_exponential_of_the_distance (half_pos tp)
  apply bounded_weighted_angular_deficits_with_vanishing_near_boundary_weight_have_true_deep_selected_peaks_and_a_single_relative_subcritical_exponential_bound_around_each_selected_peak p s tp.le cp domain hit
  · intro i
    let w:=s i
    refine ⟨B*(C*(1+‖w‖)^2)*Real.exp (α*w.re),?_⟩
    intro y hy;obtain ⟨z,hz,rfl⟩:=hy
    let d:=dist z w
    have g:=budget z hz
    have upper: B*(1+‖z‖)^2*Real.exp (α*z.re) ≤ B*(C*(1+‖w‖)^2*Real.exp ((θ-α)*d))*Real.exp (α*(w.re+d)):=by
      apply mul_le_mul (mul_le_mul_of_nonneg_left (Cbound w z) bp) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (axis z w) a0)) (Real.exp_pos _).le (by positivity)
    apply (mul_le_mul_of_nonneg_right (g.trans upper) (Real.exp_pos _).le).trans_eq
    have law:Real.exp ((θ-α)*d)*Real.exp (α*(w.re+d))*Real.exp (-θ*d)=Real.exp (α*w.re):=by rw [←Real.exp_add,←Real.exp_add];congr 1;ring
    calc B*(C*(1+‖w‖)^2*Real.exp ((θ-α)*d))*Real.exp (α*(w.re+d))*Real.exp (-θ*d)=B*(C*(1+‖w‖)^2)*(Real.exp ((θ-α)*d)*Real.exp (α*(w.re+d))*Real.exp (-θ*d)):=by ring
         _=_:=by rw [law]
  · intro M
    let D:=B*S*Real.exp (α*M+θ/2*M)
    have lim:Tendsto (fun i=>D*((1+‖s i‖)^2*Real.exp (-(θ/2)*(s i).re))) l (𝓝 0):=by simpa using seeds.const_mul D
    filter_upwards [lim.eventually_lt_const (half_pos cp)] with i bound z hz zm
    let w:=s i
    let d:=dist z w
    have reverse: w.re ≤ z.re+d:=by simpa only [d,dist_comm] using axis w z
    have exponent: α*z.re+θ/2*d-θ*d≤α*M+θ/2*M-(θ/2)*w.re:=by
      nlinarith only [mul_le_mul_of_nonneg_left zm a0,mul_le_mul_of_nonneg_left (reverse.trans (add_le_add zm le_rfl)) (half_pos tp).le]
    have rt:=mul_le_mul_of_nonneg_right (budget z hz) (Real.exp_pos (-θ*d)).le
    apply rt.trans_lt (lt_of_le_of_lt _ bound)
    calc B*(1+‖z‖)^2*Real.exp (α*z.re)*Real.exp (-θ*d) ≤ B*(S*(1+‖w‖)^2*Real.exp (θ/2*d))*Real.exp (α*z.re)*Real.exp (-θ*d):=by gcongr;exact Sbound w z
      _=(B*S*(1+‖w‖)^2)*Real.exp (α*z.re+θ/2*d-θ*d):=by rw [sub_eq_add_neg,Real.exp_add,Real.exp_add,neg_mul];ring
      _≤(B*S*(1+‖w‖)^2)*Real.exp (α*M+θ/2*M-(θ/2)*w.re):=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr exponent) (by positivity)
      _=D*((1+‖s i‖)^2*Real.exp (-(θ/2)*(s i).re)):=by dsimp only [D,w];rw [sub_eq_add_neg,Real.exp_add,neg_mul];ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_quadratic_angular_loss_and_subcritical_radial_exponential_growth_still_allow_deep_exponential_peak_selection_at_logarithmic_seeds_whose_depth_dominates_their_log_size
