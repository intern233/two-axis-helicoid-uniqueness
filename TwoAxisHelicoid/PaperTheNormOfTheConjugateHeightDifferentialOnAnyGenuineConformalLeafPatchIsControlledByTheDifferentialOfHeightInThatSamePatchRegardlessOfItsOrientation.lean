import TwoAxisHelicoid.PaperConformalPhysicalFluxPrimitive
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace Complex
open scoped Topology RealInnerProductSpace ContDiff
/-- A change of regular conformal parameters on a genuine immersed surface carries quarter-turns to quarter-turns up to an isometry of the parameter directions, including orientation reversing changes. -/
theorem two_true_conformal_immersed_derivatives_in_the_same_tangent_plane_transport_every_quarter_turn_through_a_parameter_vector_of_exactly_the_original_length
    (A B:ℂ→L[ℝ]E3)(T:ℂ→L[ℝ]ℂ)(same:A.comp T=B)
    (ac:inner ℝ (A 1) (A I)=0 ∧ ‖A 1‖=‖A I‖)(bc:inner ℝ (B 1) (B I)=0 ∧ ‖B 1‖=‖B I‖)(reg:Injective B)(v:ℂ):
    ∃u:ℂ,T u=I*T v ∧ ‖u‖=‖v‖:=by
  have inj:Injective T:=by intro x y eq;apply reg;rw [←same];exact congrArg A eq
  have onto:Surjective T:=LinearMap.injective_iff_surjective.mp (show Injective T.toLinearMap from inj)
  obtain ⟨u,turn⟩:=onto (I*T v)
  have norms(k:ℂ):‖B k‖=‖A 1‖*‖T k‖:=by rw [←same];exact complex_linear_parameter_conformal_speed A ac.1 ac.2 _
  have out:‖B u‖=‖B v‖:=by rw [norms u,norms v,turn,norm_mul,Complex.norm_I,one_mul]
  have bpos:‖B 1‖≠0:=by
    intro eq
    have zero:B 1=B 0:=(norm_eq_zero.mp eq).trans (map_zero B).symm
    exact one_ne_zero (reg zero)
  rw [complex_linear_parameter_conformal_speed B bc.1 bc.2 u,complex_linear_parameter_conformal_speed B bc.1 bc.2 v] at out
  exact ⟨u,turn,mul_left_cancel₀ bpos out⟩
/-- For any holomorphic height potential in a true global conformal parameter, the absolute differential of its physical conjugate in every other conformal patch is bounded by the norm of the real height differential in that very patch. No orientation choice on the transition occurs in the estimate. -/
theorem on_any_genuine_change_of_conformal_leaf_parameters_the_absolute_directional_derivative_of_the_same_conjugate_is_bounded_by_the_norm_of_the_local_height_gradient
    (Z X:ℂ→E3)(g F:ℂ→ℂ){z:ℂ}(dg:DifferentiableAt ℝ g z)(dZ:DifferentiableAt ℝ Z (g z))
    (same:Z ∘ g=ᶠ[𝓝 z] X)(gconf:inner ℝ (fderiv ℝ Z (g z) 1) (fderiv ℝ Z (g z) I)=0 ∧ ‖fderiv ℝ Z (g z) 1‖=‖fderiv ℝ Z (g z) I‖)
    (xconf:inner ℝ (fderiv ℝ X z 1) (fderiv ℝ X z I)=0 ∧ ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z I‖)(reg:Injective (fderiv ℝ X z))(dF:DifferentiableAt ℂ F (g z)):
    let h:ℂ→ℝ:=reCLM ∘ F ∘ g
    let f:ℂ→ℝ:=imCLM ∘ F ∘ g
    DifferentiableAt ℝ f z ∧ ∀v:ℂ,|fderiv ℝ f z v|≤‖fderiv ℝ h z‖*‖v‖:=by
  intro h f
  let T:=fderiv ℝ g z
  let A:=fderiv ℝ Z (g z)
  let B:=fderiv ℝ X z
  let D:=fderiv ℂ F (g z)
  have link:A.comp T=B:=((dZ.hasFDerivAt.comp z dg.hasFDerivAt).congr_of_eventuallyEq same.symm).fderiv.symm
  have cf:HasFDerivAt (F ∘ g) ((D.restrictScalars ℝ).comp T) z:=(dF.hasFDerivAt.restrictScalars ℝ).comp z dg.hasFDerivAt
  have re:=reCLM.hasFDerivAt.comp z cf
  have im:=imCLM.hasFDerivAt.comp z cf
  refine ⟨im.differentiableAt,?_⟩
  intro v
  obtain ⟨u,turn,ns⟩:=two_true_conformal_immersed_derivatives_in_the_same_tangent_plane_transport_every_quarter_turn_through_a_parameter_vector_of_exactly_the_original_length A B T link gconf xconf reg v
  have real:fderiv ℝ h z u=(D (T u)).re:=by rw [show fderiv ℝ h z=_ from re.fderiv];rfl
  have imag:fderiv ℝ f z v=(D (T v)).im:=by rw [show fderiv ℝ f z=_ from im.fderiv];rfl
  have val:fderiv ℝ h z u= -fderiv ℝ f z v:=by
    rw [real,imag,turn,show D (I*T v)=I*D (T v) from D.map_smul I (T v)]
    simp
  have diag:= (fderiv ℝ h z).le_opNorm u
  rw [show ‖fderiv ℝ h z u‖=|fderiv ℝ h z u| from Real.norm_eq_abs _,val,abs_neg,ns] at diag
  exact diag
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.two_true_conformal_immersed_derivatives_in_the_same_tangent_plane_transport_every_quarter_turn_through_a_parameter_vector_of_exactly_the_original_length
#print axioms TwoAxisHelicoid.Paper.on_any_genuine_change_of_conformal_leaf_parameters_the_absolute_directional_derivative_of_the_same_conjugate_is_bounded_by_the_norm_of_the_local_height_gradient
