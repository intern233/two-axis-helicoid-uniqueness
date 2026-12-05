import TwoAxisHelicoid.PaperTheTrueHorizontalPrimitiveOnAPhysicalRadialStripHasUniformRelativePositionErrorAndExponentiallyDecayingFullTurnDisplacement
import TwoAxisHelicoid.PaperOnTheActualLogarithmicProjectionTheHorizontalConjugateCorrectionAndItsOneTurnDifferenceAreControlledByTheTruePhysicalSlopesAndTrueSeparationGradient
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex MeasureTheory
open scoped Interval ContDiff
/-- Physical log coordinates on the universal cover of a planar annulus. -/
def physicalSpiralLogPoint (x t:ℝ):ℂ:=Complex.equivRealProdCLM.symm (x,t)

theorem physical_spiral_log_rays_and_circles_have_their_true_unit_coordinate_derivatives(x t:ℝ):
    HasDerivAt (fun s=>physicalSpiralLogPoint s t) 1 x ∧ HasDerivAt (physicalSpiralLogPoint x) I t:=by
  constructor
  · simpa only [physicalSpiralLogPoint,Complex.equivRealProdCLM_symm_apply,Complex.ofRealCLM_apply,Complex.ofReal_one] using (Complex.ofRealCLM.hasDerivAt (x:=x)).add_const ((t:ℂ)*I)
  · have eq:physicalSpiralLogPoint x=fun s:ℝ=>(x:ℂ)+(s:ℂ)*I:=by funext s;simp [physicalSpiralLogPoint,Complex.equivRealProdCLM_symm_apply]
    rw [eq]
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using ((Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const I).const_add (x:ℂ)

theorem material_log_projection_over_a_spiral_has_norm_the_physical_radius_and_derivative_complex_multiplication(R x t:ℝ)(rp:0≤R):
    ‖materialHorizontalLogProjection R (physicalSpiralLogPoint x t)‖=R*Real.exp x ∧
    ∀z v:ℂ,fderiv ℝ (materialHorizontalLogProjection R) z v=v*materialHorizontalLogProjection R z:=by
  constructor
  · simp [materialHorizontalLogProjection,Complex.norm_exp,physicalSpiralLogPoint,Complex.equivRealProdCLM_symm_apply,Real.norm_of_nonneg rp,mul_comm]
  · intro z v
    have d:=((Complex.hasDerivAt_exp z).mul_const (R:ℂ)).hasFDerivAt.restrictScalars ℝ
    rw [show fderiv ℝ (materialHorizontalLogProjection R) z=_ from d.fderiv]
    change v*(Complex.exp z*(R:ℂ))=_
    rfl

/-- The additive freedom of the physical horizontal primitive is fixed at the
inner cut. The bound comes from its actual tensor on two intersecting paths. -/
theorem the_actual_horizontal_graph_differential_with_initial_mark_at_its_projection_has_uniform_quadratic_relative_position_and_tangential_errors_on_a_finite_physical_spiral
    (W p:ℂ→ℂ){R e T k:ℝ}(rp:0<R)(ep:0≤e)(small:2*e^2≤1)(kp:0≤k):
    let Z:=physicalSpiralLogPoint
    let Q:=materialHorizontalLogProjection R
    W (Z 0 0)=Q (Z 0 0) →
    (∀x∈Icc (0:ℝ) T,∀t∈Icc (0:ℝ) k,let z:=Z x t
      ContDiffAt ℝ 2 W z ∧ ‖p z‖≤e ∧ ∀v,fderiv ℝ W z v=v*Q z-horizontalGraphConjugateError (p z) (v*Q z)) →
    ∀x∈Icc (0:ℝ) T,∀t∈Icc (0:ℝ) k,let z:=Z x t;let r:=R*Real.exp x
      ‖Q z‖=r ∧ ‖W z-Q z‖≤((1+k)*(2*e^2))*r ∧ ‖fderiv ℝ W z I-I*Q z‖≤((1+k)*(2*e^2))*r ∧ ‖fderiv ℝ W z 1‖≤2*r:=by
  intro Z Q mark data x hx t ht
  have jq:=material_log_projection_over_a_spiral_has_norm_the_physical_radius_and_derivative_complex_multiplication R 0 0 rp.le
  have cq:ContDiff ℝ ∞ Q:=(Complex.contDiff_exp.mul contDiff_const)
  let H:=fun z=>W z-Q z
  let V:=fun (v:ℂ)(z:ℂ)=>fderiv ℝ H z v
  have j(y:ℝ)(hy:y∈Icc (0:ℝ) T)(s:ℝ)(hs:s∈Icc (0:ℝ) k)(v:ℂ)(vn:‖v‖=1):
      ‖V v (Z y s)‖≤2*e^2*(R*Real.exp y):=by
    let z:=Z y s
    obtain ⟨hw,pe,law⟩:=data y hy s hs
    have f:=((hw.differentiableAt (by decide)).hasFDerivAt.sub (cq.differentiable (by simp) z).hasFDerivAt)
    change ‖fderiv ℝ H z v‖≤_
    rw [show fderiv ℝ H z=_ from f.fderiv]
    change ‖fderiv ℝ W z v-fderiv ℝ Q z v‖≤_
    rw [law v,jq.2 z v,sub_sub_cancel_left,norm_neg]
    have e₁:=the_true_horizontal_graph_conjugate_error_has_quadratic_absolute_bound (p z) (v*Q z)
    rw [norm_mul,vn,one_mul,(material_log_projection_over_a_spiral_has_norm_the_physical_radius_and_derivative_complex_multiplication R y s rp.le).1] at e₁
    exact e₁.trans (mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (p z)] : 2*‖p z‖^2≤2*e^2) (by positivity))
  have smooth(y s:ℝ)(hy:y∈Icc (0:ℝ) T)(hs:s∈Icc (0:ℝ) k):ContDiffAt ℝ 2 H (Z y s):=
    (data y hy s hs).1.sub (cq.contDiffAt.of_le (by simp))
  have cv(y s:ℝ)(hy:y∈Icc (0:ℝ) T)(hs:s∈Icc (0:ℝ) k)(v:ℂ):ContinuousAt (fun z:ℂ=>V v z) (Z y s):=
    (ContinuousLinearMap.apply ℝ ℂ v).continuous.continuousAt.comp ((smooth y s hy hs).fderiv_right (m:=1) (by norm_num)).continuousAt
  have sz:(0:ℝ)∈Icc (0:ℝ) k:=⟨le_rfl,kp⟩
  have rad(y:ℝ)(hy:y∈Icc (0:ℝ) x):= (Icc_subset_Icc_right hx.2) hy
  have ang(s:ℝ)(hs:s∈Icc (0:ℝ) t):= (Icc_subset_Icc_right ht.2) hs
  have rI:IntervalIntegrable (fun y=>V 1 (Z y 0)) volume 0 x:=by
    apply ContinuousOn.intervalIntegrable_of_Icc hx.1
    intro y hy
    exact ((cv y 0 (rad y hy) sz 1).comp (f:=fun y=>Z y 0) (physical_spiral_log_rays_and_circles_have_their_true_unit_coordinate_derivatives y 0).1.continuousAt).continuousWithinAt
  have aI:IntervalIntegrable (fun s=>V I (Z x s)) volume 0 t:=by
    apply ContinuousOn.intervalIntegrable_of_Icc ht.1
    intro s hs
    exact ((cv x s hx (ang s hs) I).comp (f:=Z x) (physical_spiral_log_rays_and_circles_have_their_true_unit_coordinate_derivatives x s).2.continuousAt).continuousWithinAt
  have pos:=horizontal_primitive_position_error_over_an_actual_radial_segment_and_angular_arc_is_uniform_relative_to_the_final_horizontal_radius rp (show 0≤2*e^2 by positivity) hx.1 ht.1
    (fun y=>H (Z y 0)) (fun y=>V 1 (Z y 0)) (fun s=>H (Z x s)) (fun s=>V I (Z x s)) (sub_eq_zero.mpr mark) rfl
    (fun y hy=>((smooth y 0 (rad y hy) sz).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt y (physical_spiral_log_rays_and_circles_have_their_true_unit_coordinate_derivatives y 0).1) rI
    (fun s hs=>((smooth x s hx (ang s hs)).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s (physical_spiral_log_rays_and_circles_have_their_true_unit_coordinate_derivatives x s).2) aI
    (fun y hy=>by rw [mul_assoc];exact j y (rad y hy) 0 sz 1 norm_one) (fun s hs=>j x hx s (ang s hs) I norm_I)
  obtain ⟨_,pe,law⟩:=data x hx t ht
  have qr:=(material_log_projection_over_a_spiral_has_norm_the_physical_radius_and_derivative_complex_multiplication R x t rp.le).1
  have err(v:ℂ)(vn:‖v‖=1):‖horizontalGraphConjugateError (p (Z x t)) (v*Q (Z x t))‖≤2*e^2*(R*Real.exp x):=by
    apply (the_true_horizontal_graph_conjugate_error_has_quadratic_absolute_bound _ _).trans
    rw [norm_mul,vn,one_mul,qr]
    gcongr
  have inc:0≤2*e^2*(R*Real.exp x):=by positivity
  refine ⟨qr,pos.trans ?_,?_,?_⟩
  · gcongr;exact ht.2
  · rw [law I,sub_sub_cancel_left,norm_neg]
    exact (err I norm_I).trans (by nlinarith only [mul_nonneg kp inc])
  · rw [law 1,one_mul]
    have e1:=err 1 norm_one
    rw [one_mul] at e1
    have bound:=norm_sub_le (Q (Z x t)) (horizontalGraphConjugateError (p (Z x t)) (Q (Z x t)))
    rw [qr] at bound
    linarith only [bound,e1,mul_le_mul_of_nonneg_right small (show 0≤R*Real.exp x by positivity)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_horizontal_graph_differential_with_initial_mark_at_its_projection_has_uniform_quadratic_relative_position_and_tangential_errors_on_a_finite_physical_spiral
