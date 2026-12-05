import TwoAxisHelicoid.PaperTheActualOneTurnHorizontalConjugateDisplacementOnTheExternalMaterialGraphIsBoundedByTheProductOfItsInitialSlopeAndItsActualSeparationSlope
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex
theorem any_actual_angular_sector_with_three_quarters_radial_slope_decay_has_one_horizontal_normalization_independent_of_angle_and_quadratically_controlled_by_its_initial_slope_bound
    (f p:ℂ→ℂ)(z:ℂ)(R:ℝ){a b A:ℝ}(ab:a≤b)
    (regular:∀t,0≤t→∀s∈Icc a b,DifferentiableAt ℝ f (normalizedMaterialLogRay z t s))
    (law:∀t,0≤t→∀s∈Icc a b,∀v,fderiv ℝ f (normalizedMaterialLogRay z t s) v=horizontalGraphConjugateError (p (normalizedMaterialLogRay z t s)) (v*materialHorizontalLogProjection R (normalizedMaterialLogRay z t s)))
    (slopes:∀t,0≤t→∀s∈Icc a b,‖p (normalizedMaterialLogRay z t s)‖≤A*Real.exp (-(3/4)*t)):
    ∃v:ℂ,∀s∈Icc a b,Tendsto (fun t:ℝ=>f (normalizedMaterialLogRay z t s)) atTop (𝓝 v) ∧
      ∀t,0≤t→‖f (normalizedMaterialLogRay z t s)-v‖≤4*A^2*‖materialHorizontalLogProjection R z‖*Real.exp (-(1/2)*t):=by
  let Z:=normalizedMaterialLogRay z
  let E:=materialHorizontalLogProjection R
  let S(t:ℝ):=Real.exp (-(3/4)*t)
  let T (t:ℝ):=Real.exp (-(1/2)*t)
  have st(t:ℝ):S t*S t*Real.exp t=T t:=by
    dsimp only [S,T]
    rw [←Real.exp_add,←Real.exp_add]
    congr 1
    ring
  have ra(t s:ℝ)(ht:0≤t)(hs:s∈Icc a b):
      HasDerivAt (fun x:ℝ=>f (Z x s)) (fderiv ℝ f (Z t s) 1) t:=(regular _ ht _ hs).hasFDerivAt.comp_hasDerivAt t (normalizedMaterialLogRay_kinematics z t s R).1
  have an(t s:ℝ)(ht:0≤t)(hs:s∈Icc a b):
      HasDerivAt (fun u:ℝ=>f (Z t u)) (fderiv ℝ f (Z t s) I) s:=(regular _ ht _ hs).hasFDerivAt.comp_hasDerivAt s (normalizedMaterialLogRay_kinematics z t s R).2.1
  have abs(t s:ℝ)(ht:0≤t)(hs:s∈Icc a b)(v:ℂ)(vn:‖v‖=1):‖fderiv ℝ f (Z t s) v‖≤2*A^2*‖E z‖*T t:=by
    rw [law _ ht _ hs]
    have h:=the_true_horizontal_graph_conjugate_error_has_quadratic_absolute_bound (p (Z t s)) (v*E (Z t s))
    rw [norm_mul,vn,one_mul,(normalizedMaterialLogRay_kinematics z t s R).2.2] at h
    apply h.trans
    have bnd:‖p (Z t s)‖^2≤(A*S t)^2:=pow_le_pow_left₀ (norm_nonneg _) (slopes _ ht _ hs) _
    calc
      _≤2*(A*S t)^2*(‖E z‖*Real.exp t):=by gcongr
      _=2*A^2*‖E z‖*T t:=by rw [←st];ring
  have aI:a∈Icc a b:=⟨le_rfl,ab⟩
  have bI:b∈Icc a b:=⟨ab,le_rfl⟩
  let C:=2*A^2*‖E z‖
  have cp:0≤C:=by positivity
  have rad(s:ℝ)(hs:s∈Icc a b)(t:ℝ)(ht:0≤t):DifferentiableAt ℝ (fun x=>f (Z x s)) t ∧ ‖deriv (fun x=>f (Z x s)) t‖≤C*T t:=by
    exact ⟨(ra t s ht hs).differentiableAt,(ra t s ht hs).deriv ▸ abs t s ht hs 1 norm_one⟩
  have ang(t:ℝ)(ht:0≤t)(s:ℝ)(hs:s∈Icc a b):DifferentiableAt ℝ (fun x=>f (Z t x)) s ∧ ‖deriv (fun x=>f (Z t x)) s‖≤C*T t:=by
    exact ⟨(an t s ht hs).differentiableAt,(an t s ht hs).deriv ▸ abs t s ht hs I Complex.norm_I⟩
  have diff(t:ℝ)(ht:0≤t):‖deriv (fun x=>f (Z x a)) t-deriv (fun x=>f (Z x b)) t‖≤(2*C)*T t:=by
    exact (norm_sub_le _ _).trans (by linarith only [(rad _ aI _ ht).2,(rad _ bI _ ht).2])
  obtain ⟨⟨v,same⟩,_⟩:=the_radial_limits_of_one_horizontal_correction_on_a_full_angular_strip_coincide_and_the_edge_displacement_is_controlled_solely_by_the_true_difference_velocity (fun t s=>f (Z t s)) ab cp (show 0≤2*C by positivity) (by norm_num:(0:ℝ)<1/2) (by norm_num:(0:ℝ)<1/2) rad ang diff
  refine ⟨v,fun s hs=>⟨(same s hs).1,?_⟩⟩
  intro t ht
  have eq:C/(1/2)=4*A^2*‖E z‖:=by dsimp [C];ring
  exact eq ▸ (same s hs).2 t ht
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_actual_angular_sector_with_three_quarters_radial_slope_decay_has_one_horizontal_normalization_independent_of_angle_and_quadratically_controlled_by_its_initial_slope_bound
