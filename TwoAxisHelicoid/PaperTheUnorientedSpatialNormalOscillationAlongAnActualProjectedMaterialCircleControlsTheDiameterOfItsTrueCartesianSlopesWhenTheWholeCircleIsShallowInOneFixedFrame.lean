import TwoAxisHelicoid.PaperAllPhysicalOriginalPointsOnEachTrackedFixedCylinderInsideTheTrueHeightConeHaveArbitrarilySmallUnorientedGaussOscillationIndependentOfTheHorizonAndOfTheFixedFrameTrackingError

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace

private theorem signed_fixed_frame_slope_difference {m n n':E3}(mu:‖m‖=1){p q:ℂ}{σ:ℝ}
    (near:‖n-n'‖≤σ)(vert:1/2≤|inner ℝ n m|)(small:‖q‖≤1)
    (one:concentrationPlaneProjection mu n=(-(inner ℝ n m)) • p)
    (two:concentrationPlaneProjection mu n'=(-(inner ℝ n' m)) • q):
    ‖p-q‖≤4*σ:=by
  let P:=concentrationPlaneProjection mu
  let A:=inner ℝ n m
  let B:=inner ℝ n' m
  have cs:|A-B|≤σ:=by simpa only [A,B,inner_sub_left,mu,mul_one] using (abs_real_inner_le_norm (n-n') m).trans (by simpa only [mu,mul_one] using near)
  have delta:‖P (n-n')‖≤σ:=((concentrationPlaneProjection_properties mu).2.2.1 _).trans near
  have payment:‖(B-A) • q‖≤σ:=by
    rw [norm_smul,Real.norm_eq_abs,abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left small (abs_nonneg _)).trans (by rwa [mul_one])
  have identity:A • (p-q)=-(P (n-n'))+(B-A) • q:=by
    rw [map_sub,show P n=(-A) • p from one,show P n'=(-B) • q from two,neg_smul,neg_smul,sub_smul,smul_sub]
    abel
  have prod:|A| *‖p-q‖≤2*σ:=by
    rw [←Real.norm_eq_abs,←norm_smul,identity]
    exact (norm_add_le _ _).trans (by rw [norm_neg];linarith only [delta,payment])
  have low:=mul_le_mul_of_nonneg_right vert (norm_nonneg (p-q))
  change (1/2:ℝ)*‖p-q‖≤|A| *‖p-q‖ at low
  linarith only [prod,low]

/-- This estimate uses the actual fixed-frame normal-slope identity. It
is invariant under either choice of orientation of either material normal. -/
theorem the_actual_cartesian_slopes_of_two_shallow_material_graphs_in_one_fixed_frame_differ_by_at_most_four_times_the_unoriented_spatial_normal_error
    {m n n':E3}(mu:‖m‖=1){p q:ℂ}{σ:ℝ}
    (near:‖n-n'‖≤σ ∨ ‖n+n'‖≤σ)(vert:1/2≤|inner ℝ n m|)(small:‖q‖≤1)
    (one:concentrationPlaneProjection mu n=(-(inner ℝ n m)) • p)
    (two:concentrationPlaneProjection mu n'=(-(inner ℝ n' m)) • q):
    ‖p-q‖≤4*σ:=by
  rcases near with h|h
  · exact signed_fixed_frame_slope_difference mu h vert small one two
  · exact signed_fixed_frame_slope_difference (n':= -n') mu (by simpa only [sub_neg_eq_add] using h) vert small one (by simpa only [map_neg,inner_neg_left,neg_neg,neg_smul] using congrArg Neg.neg two)

/-- A common sampled normal to within τ gives diameter at most 8τ for
the true original Cartesian slopes in a transverse fixed frame. -/
theorem all_true_shallow_cartesian_slopes_over_a_single_physical_circle_have_diameter_at_most_eight_times_their_common_unoriented_normal_tolerance
    {m v n n':E3}(mu:‖m‖=1){p q:ℂ}{τ:ℝ}
    (first:‖n-v‖≤τ ∨ ‖n+v‖≤τ)(second:‖n'-v‖≤τ ∨ ‖n'+v‖≤τ)
    (vert:1/2≤|inner ℝ n m|)(small:‖q‖≤1)
    (one:concentrationPlaneProjection mu n=(-(inner ℝ n m)) • p)
    (two:concentrationPlaneProjection mu n'=(-(inner ℝ n' m)) • q):
    ‖p-q‖≤8*τ:=by
  have near:‖n-n'‖≤2*τ ∨ ‖n+n'‖≤2*τ:=by
    rcases first with a|a <;> rcases second with b|b
    · left;calc
        ‖n-n'‖=‖(n-v)-(n'-v)‖:=by congr 1;abel
        _≤_ :=(norm_sub_le _ _).trans (by linarith)
    · right;calc
        ‖n+n'‖=‖(n-v)+(n'+v)‖:=by congr 1;abel
        _≤_ :=(norm_add_le _ _).trans (by linarith)
    · right;calc
        ‖n+n'‖=‖(n+v)+(n'-v)‖:=by congr 1;abel
        _≤_ :=(norm_add_le _ _).trans (by linarith)
    · left;calc
        ‖n-n'‖=‖(n+v)-(n'+v)‖:=by congr 1;abel
        _≤_ :=(norm_sub_le _ _).trans (by linarith)
  exact (the_actual_cartesian_slopes_of_two_shallow_material_graphs_in_one_fixed_frame_differ_by_at_most_four_times_the_unoriented_spatial_normal_error mu near vert small one two).trans_eq (by ring)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_true_shallow_cartesian_slopes_over_a_single_physical_circle_have_diameter_at_most_eight_times_their_common_unoriented_normal_tolerance
