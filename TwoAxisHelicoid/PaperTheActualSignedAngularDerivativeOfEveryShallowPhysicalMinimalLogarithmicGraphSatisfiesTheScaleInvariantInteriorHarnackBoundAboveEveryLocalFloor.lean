import TwoAxisHelicoid.PaperEachSignedAngularFiniteDifferenceOfOneActualShallowMinimalLogarithmicGraphAboveAnyLocalAngularDerivativeFloorSatisfiesTheTrueUniformInteriorHarnackInequality
import Mathlib.Analysis.Calculus.Deriv.Slope
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology ContDiff
theorem the_signed_angular_derivative_of_a_genuine_shallow_physical_minimal_log_graph_satisfies_the_universal_scale_independent_harnack_inequality_above_any_weak_lower_bound
    (h:ℂ→ℝ)(a:ℂ){r:ℝ}(rp:0<r)(s:ℝ)(su:|s|=1)(b:ℝ)
    (field:∀z∈ball a (2*r),ContDiffAt ℝ 2 h z ∧ coordinateMeanCurvature (logarithmicGraph h) z=0 ∧ sublinearSepGradSq h z≤Real.exp (2*z.re)/4)
    (floor:∀z∈ball a (2*r),b≤fderiv ℝ h z (s • I))
    {x w:ℂ}(hx:x∈ball a (r/2))(hw:w∈ball a (r/2)):
    fderiv ℝ h x (s • I)-b≤ minimalGraphSeparationHarnackConstant*(fderiv ℝ h w (s • I)-b):=by
  let d:=s • I
  let A(z:ℂ):=fderiv ℝ h z d
  let D(z:ℂ)(t:ℝ):=(h (z+t • d)-h z)/t
  have smooth(z:ℂ)(hz:z∈ball a (r/2)):DifferentiableAt ℝ h z:=(field z (ball_subset_ball (by linarith : r/2≤2*r) hz)).1.differentiableAt (by norm_num)
  have lim(z:ℂ)(hz:z∈ball a (r/2)):Tendsto (D z) (𝓝[>] (0:ℝ)) (𝓝 (A z)):=by
    have dr:=along_each_true_logarithmic_angular_line_the_height_has_its_exact_directional_derivative h z d 0 (by simpa using smooth z hz)
    have dlim:=(hasDerivAt_iff_tendsto_slope_left_right.mp dr).2
    have ee:slope (fun t:ℝ=>h (z+t • d)) 0=D z:=by funext t;simp only [D,slope_def_field,zero_smul,add_zero,sub_zero]
    simpa only [ee,A,zero_smul,add_zero] using dlim
  have fld(z:ℂ)(hz:z∈ball a (2*r)):ContDiffAt ℝ 2 h z ∧ SublinearSepLogMinimal h z ∧ sublinearSepGradSq h z≤Real.exp (2*z.re)/4:=by
    obtain ⟨sm,curv,sg⟩:=field z hz
    exact ⟨sm,the_logarithmic_minimal_graph_equation_at_one_point_follows_from_its_rescaled_spatial_mean_curvature_at_that_point sm curv,sg⟩
  have every(b':ℝ)(bb:b'<b):A x-b'≤ minimalGraphSeparationHarnackConstant*(A w-b'):=by
    apply le_of_tendsto_of_tendsto ((lim x hx).sub_const b') ((lim w hw).sub_const b' |>.const_mul minimalGraphSeparationHarnackConstant)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos rp))] with t tp ts
    exact on_a_true_small_slope_minimal_logarithmic_graph_every_positive_signed_angular_increment_above_a_local_linear_floor_obeys_the_same_scale_independent_harnack_bound h a rp s su b' fld (fun z hz=>bb.trans_le (floor z hz)) tp ts hx hw
  have left:Tendsto (fun t:ℝ=>A x-t) (𝓝[<] b) (𝓝 (A x-b)):=(continuous_const.sub continuous_id).continuousWithinAt.tendsto
  have right:Tendsto (fun t:ℝ=>minimalGraphSeparationHarnackConstant*(A w-t)) (𝓝[<] b) (𝓝 (minimalGraphSeparationHarnackConstant*(A w-b))):=(continuous_const.mul (continuous_const.sub continuous_id)).continuousWithinAt.tendsto
  have near:∀ᶠ t in 𝓝[<] b,t<b:=self_mem_nhdsWithin
  exact le_of_tendsto_of_tendsto left right (near.mono fun t ht=>every t ht)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_signed_angular_derivative_of_a_genuine_shallow_physical_minimal_log_graph_satisfies_the_universal_scale_independent_harnack_inequality_above_any_weak_lower_bound
