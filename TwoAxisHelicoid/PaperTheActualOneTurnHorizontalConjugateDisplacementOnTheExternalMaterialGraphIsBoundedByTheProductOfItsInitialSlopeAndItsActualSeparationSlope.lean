import TwoAxisHelicoid.PaperOnTheActualLogarithmicProjectionTheHorizontalConjugateCorrectionAndItsOneTurnDifferenceAreControlledByTheTruePhysicalSlopesAndTrueSeparationGradient
import TwoAxisHelicoid.PaperOnePhysicalHorizontalCorrectionOnAnEntireExternalAngularStripHasAUniqueCommonRadialLimitAndItsTwoEdgeCoordinatesDifferByTheIntegratedTrueSeparationVelocity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex MeasureTheory InnerProductSpace
open scoped Topology RealInnerProductSpace
def normalizedMaterialLogRay(z:ℂ)(t s:ℝ):ℂ:=z+(t:ℂ)+(s:ℂ)*I
theorem normalizedMaterialLogRay_kinematics (z:ℂ)(t s R:ℝ):
    HasDerivAt (fun x:ℝ=>normalizedMaterialLogRay z x s) 1 t ∧ HasDerivAt (normalizedMaterialLogRay z t) I s ∧
      ‖materialHorizontalLogProjection R (normalizedMaterialLogRay z t s)‖=‖materialHorizontalLogProjection R z‖*Real.exp t:=by
  have realder(x:ℝ):HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 x:=by
    change HasDerivAt (fun t=>Complex.ofRealCLM t) (Complex.ofRealCLM 1) x
    exact Complex.ofRealCLM.hasDerivAt
  constructor
  · exact ((realder t).const_add z).add_const ((s:ℂ)*I)
  constructor
  · change HasDerivAt (fun s:ℝ=>z+(t:ℂ)+(s:ℂ)*I) I s
    simpa only [one_mul] using (((realder s).mul_const I).const_add (z+(t:ℂ)))
  · simp [materialHorizontalLogProjection,normalizedMaterialLogRay,Complex.norm_exp,Complex.mul_re,Real.exp_add]
    ring
/-- A true quarter-power radial height Harnack estimate and its corresponding positive separation gradient bound already suffice. Both turn edges have the same actual conjugate normalization, and their initial horizontal coordinate displacement is at most eight times radius times initial slope size times initial separation-slope size. -/
theorem on_a_true_unwrapped_graph_the_horizontal_one_turn_coordinate_displacement_is_at_most_eight_times_the_initial_radius_times_the_product_of_the_true_slope_and_the_true_separation_slope_bounds
    (f p:ℂ→ℂ)(z:ℂ)(R:ℝ){a b A D:ℝ}(ab:a≤b)(ap:0≤A)(dp:0≤D)
    (regular:∀t,0≤t→∀s∈Icc a b,DifferentiableAt ℝ f (normalizedMaterialLogRay z t s))
    (law:∀t,0≤t→∀s∈Icc a b,∀v,fderiv ℝ f (normalizedMaterialLogRay z t s) v=horizontalGraphConjugateError (p (normalizedMaterialLogRay z t s)) (v*materialHorizontalLogProjection R (normalizedMaterialLogRay z t s)))
    (slopes:∀t,0≤t→∀s∈Icc a b,‖p (normalizedMaterialLogRay z t s)‖≤A*Real.exp (-(3/4)*t))
    (unit:∀t,0≤t→‖p (normalizedMaterialLogRay z t b)‖≤1)
    (same:∀t,0≤t→materialHorizontalLogProjection R (normalizedMaterialLogRay z t a)=materialHorizontalLogProjection R (normalizedMaterialLogRay z t b))
    (gap:∀t,0≤t→‖p (normalizedMaterialLogRay z t a)-p (normalizedMaterialLogRay z t b)‖≤D*Real.exp (-(3/4)*t)):
    (∃v:ℂ,∀s∈Icc a b,Tendsto (fun t:ℝ=>f (normalizedMaterialLogRay z t s)) atTop (𝓝 v) ∧
      ∀t,0≤t→‖f (normalizedMaterialLogRay z t s)-v‖≤4*A^2*‖materialHorizontalLogProjection R z‖*Real.exp (-(1/2)*t)) ∧
      ‖f (normalizedMaterialLogRay z 0 a)-f (normalizedMaterialLogRay z 0 b)‖≤8*A*D*‖materialHorizontalLogProjection R z‖:=by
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
  have db(t:ℝ)(ht:0≤t):
      ‖deriv (fun x:ℝ=>f (Z x a)) t-deriv (fun x:ℝ=>f (Z x b)) t‖≤4*A*D*‖E z‖*T t:=by
    rw [(ra t a ht aI).deriv,(ra t b ht bI).deriv,law _ ht _ aI,law _ ht _ bI,one_mul,one_mul,←same t ht]
    have e:=the_horizontal_graph_conjugate_error_tensor_is_lipschitz_in_two_unit_slopes_with_constant_proportional_to_their_sum (p (Z t a)) (p (Z t b)) (E (Z t a)) (unit _ ht)
    apply e.trans
    rw [(normalizedMaterialLogRay_kinematics z t a R).2.2]
    have u:‖p (Z t a)‖+‖p (Z t b)‖≤2*(A*S t):=by linarith only [slopes _ ht _ aI,slopes _ ht _ bI]
    have g:‖p (Z t a)-p (Z t b)‖≤D*S t:=gap _ ht
    calc
      _≤2*(2*(A*S t))*(D*S t)*(‖E z‖*Real.exp t):=by gcongr
      _=_:=by rw [←st];ring
  have res:=the_radial_limits_of_one_horizontal_correction_on_a_full_angular_strip_coincide_and_the_edge_displacement_is_controlled_solely_by_the_true_difference_velocity (fun t s=>f (Z t s)) ab (C:=2*A^2*‖E z‖) (D:=4*A*D*‖E z‖) (κ:=1/2) (η:=1/2) (by positivity) (by positivity) (by norm_num) (by norm_num)
    (fun s hs t ht=>⟨(ra t s ht hs).differentiableAt,by rw [(ra t s ht hs).deriv];exact abs t s ht hs 1 norm_one⟩)
    (fun t ht s hs=>⟨(an t s ht hs).differentiableAt,by rw [(an t s ht hs).deriv];exact abs t s ht hs I Complex.norm_I⟩) db
  have e1:(2*A^2*‖E z‖)/(1/2)=4*A^2*‖E z‖:=by ring
  have e2:(4*A*D*‖E z‖)/(1/2)=8*A*D*‖E z‖:=by ring
  simpa only [e1,e2,E,Z] using res
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_a_true_unwrapped_graph_the_horizontal_one_turn_coordinate_displacement_is_at_most_eight_times_the_initial_radius_times_the_product_of_the_true_slope_and_the_true_separation_slope_bounds
