import TwoAxisHelicoid.PaperAUniformThreeQuarterCartesianSlopeRateHoldsAcrossAllUniformlyFlatteningActualFiveTurnMinimalSpiralsRelativeToEachIndividualSlopeAndTurnSeamScale
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Metric Topology
open scoped Topology ContDiff

theorem the_true_physical_angular_height_speed_never_exceeds_the_horizontal_radius_times_the_cartesian_slope
    {h:ℂ→ℝ}{z:ℂ}(d:DifferentiableAt ℝ h z):
    |fderiv ℝ h z I|≤Real.exp z.re*‖materialCartesianSlopeOfLogHeight h 1 z‖:=by
  have sq:=the_actual_material_cartesian_height_slope_has_squared_norm_equal_to_the_normalized_log_height_gradient_squared_divided_by_the_squared_exponential_radius (R:=1) zero_lt_one z d
  simp only [div_one] at sq
  have e:0<Real.exp z.re:=Real.exp_pos _
  have eq:=(eq_div_iff (pow_ne_zero 2 e.ne')).mp sq
  unfold sublinearSepGradSq at eq
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg e.le (norm_nonneg _))).mp
  rw [sq_abs,mul_pow,mul_comm ((Real.exp _)^2),eq]
  linarith only [sq_nonneg (fderiv ℝ h z 1)]

theorem uniform_fourth_root_bound_for_the_actual_angular_height_speed_on_each_member_of_a_uniformly_flattening_family_relative_to_its_own_inner_radius_and_turn_seam_charge
    {ι:Type*}(h:ι→ℂ→ℝ)(off:ι→ℂ)(R D S:ι→ℝ)
    (rp:∀j,0<R j)(anchor:∀j,Complex.exp (off j)=(R j:ℂ))
    (dp:∀j,0<D j)(sp:∀j,0≤S j)(sd:∀j,S j≤D j):
    let k:=2*Real.pi
    let J:=Icc (-2*k) (3*k)
    let Z:=physicalSpiralLogPoint
    let p:=fun j z=>materialCartesianSlopeOfLogHeight (h j) 1 (z+off j)
    (∀j,∀w:ℂ,0≤w.re→w.im∈J→ ContDiffAt ℝ ∞ (h j) (w+off j) ∧ coordinateMeanCurvature (logarithmicGraph (h j)) (w+off j)=0 ∧ ‖p j w‖≤1/3 ∧ ‖p j w‖≤D j) →
    (∀v>0,∃T≥0,∀j,∀y≥T,∀t∈J,‖p j (Z y t)‖≤v) →
    (∀j,∀y≥0,∀t∈Icc (-2*k) (2*k),‖p j (Z y (t+k))-p j (Z y t)‖≤S j*Real.exp (-(3/4)*y)) →
    ∃L>0,∀j,∀y≥0,∀t∈J,|fderiv ℝ (h j) (Z y t+off j) I|≤L*(R j*D j)*Real.exp (y/4):=by
  intro k J Z p data flat jump
  obtain ⟨L,lp,all⟩:=uniform_subcritical_cartesian_slope_decay_for_all_uniformly_flattening_actual_minimal_five_turn_strips_relative_to_each_individual_slope_and_turn_seam_charge h off R D S (β:=3/4) (by norm_num) le_rfl rp anchor dp sp sd data flat jump
  refine ⟨L,lp,?_⟩
  intro j y hy t ht
  have zx:(Z y t).re=y ∧ (Z y t).im=t:=by simp [Z,physicalSpiralLogPoint,Complex.equivRealProdCLM_symm_apply]
  have d:=(data j (Z y t) (by rwa [zx.1]) (by rwa [zx.2])).1.differentiableAt (by simp)
  have rr:Real.exp (off j).re=R j:=by
    rw [←Complex.norm_exp,anchor,Complex.norm_real,Real.norm_of_nonneg (rp j).le]
  have rate:=(the_true_physical_angular_height_speed_never_exceeds_the_horizontal_radius_times_the_cartesian_slope d).trans (mul_le_mul_of_nonneg_left (all j y hy t ht) (Real.exp_pos _).le)
  rw [Complex.add_re,zx.1,Real.exp_add,rr] at rate
  refine rate.trans_eq ?_
  calc
    _=L*(R j*D j)*(Real.exp y*Real.exp (-(3/4*y))):=by ring
    _=L*(R j*D j)*Real.exp (y/4):=by rw [←Real.exp_add];congr 2;ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.uniform_fourth_root_bound_for_the_actual_angular_height_speed_on_each_member_of_a_uniformly_flattening_family_relative_to_its_own_inner_radius_and_turn_seam_charge
