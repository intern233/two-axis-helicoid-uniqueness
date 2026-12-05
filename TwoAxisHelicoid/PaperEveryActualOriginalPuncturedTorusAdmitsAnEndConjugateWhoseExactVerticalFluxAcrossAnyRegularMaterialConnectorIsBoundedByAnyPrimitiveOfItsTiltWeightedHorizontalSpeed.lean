import TwoAxisHelicoid.PaperTheExactVerticalConjugateDifferentialOfTheOriginalSurfaceIsBoundedByTheProductOfTheHorizontalTiltOfItsTrueUnitNormalAndTheHorizontalProjectionSpeedAlone
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology InnerProductSpace Complex Matrix
open scoped Topology RealInnerProductSpace ContDiff Matrix

/-- An increasing primitive majorizing the absolute derivative bounds the actual endpoint change, with no regularity assumption on the derivative itself. -/
theorem a_differentiable_real_primitive_whose_derivative_dominates_the_absolute_scalar_slope_bounds_the_whole_endpoint_difference
    {f g:ℝ→ℝ}{a b:ℝ}(ord:a≤b)(data:∀t∈Icc a b,DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ g t ∧ |deriv f t|≤deriv g t):
    |f b-f a|≤g b-g a:=by
  let S:=Icc a b
  have dom:interior S⊆S:=interior_subset
  have m₁:MonotoneOn (fun t=>g t+f t) S:=monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun t ht=>((data t ht).2.1.add (data t ht).1).continuousAt.continuousWithinAt)
    (fun t ht=>((data t (dom ht)).2.1.add (data t (dom ht)).1).differentiableWithinAt)
    (by intro t ht;obtain ⟨df,dg,law⟩:=data t (dom ht);rw [deriv_fun_add dg df];linarith only [(abs_le.mp law).1])
  have m₂:MonotoneOn (fun t=>g t-f t) S:=monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun t ht=>((data t ht).2.1.sub (data t ht).1).continuousAt.continuousWithinAt)
    (fun t ht=>((data t (dom ht)).2.1.sub (data t (dom ht)).1).differentiableWithinAt)
    (by intro t ht;obtain ⟨df,dg,law⟩:=data t (dom ht);rw [deriv_fun_sub dg df];linarith only [(abs_le.mp law).2])
  have a₁:=m₁ (left_mem_Icc.mpr ord) (right_mem_Icc.mpr ord) ord
  have a₂:=m₂ (left_mem_Icc.mpr ord) (right_mem_Icc.mpr ord) ord
  exact abs_le.mpr ⟨by linarith only [a₁],by linarith only [a₂]⟩

/-- The conjugate and the ambient normal are produced on the genuine original surface once and for all, before choosing a scale, direction, connector, or majorant. Only the weighted horizontal projected speed of the chosen connector enters the flux bound. -/
theorem every_original_punctured_torus_has_a_true_conjugate_whose_vertical_flux_on_every_exterior_regular_connector_is_bounded_by_every_primitive_of_its_tilt_weighted_horizontal_speed
    (s:PaperSurface):
    ∃(K:Set s.carrier)(Y:s.carrier→Fin 3→ℝ)(N:E3→E3),IsCompact K ∧ IsGeometricUnitNormalField s.image N ∧
      (∀(q:ℂ→s.carrier)(w:ℂ),q w∉K→DifferentiableAt ℝ (s.position ∘ q) w→
        DifferentiableAt ℝ (Y ∘ q) w ∧ ∀v:ℂ,fderiv ℝ (Y ∘ q) w v= -(surfaceCartesianEquiv (N (coordinateToEuclidean (s.position (q w)))) ⨯₃ fderiv ℝ (s.position ∘ q) w v)) ∧
      ∀(n:E3)(un:‖n‖=1)(a:ℝ)(p:ℝ→s.carrier){l r:ℝ},l≤r→∀g:ℝ→ℝ,
        let P:=concentrationPlaneProjection un
        let X:=fun v:ℝ=>a • coordinateToEuclidean (s.position (p v))
        let F:=fun v:ℝ=>inner ℝ n (a • coordinateToEuclidean (Y (p v)))
        (∀t∈Icc l r,p t∉K ∧ DifferentiableAt ℝ (s.position ∘ p) t ∧ DifferentiableAt ℝ g t ∧
          ‖P (N (coordinateToEuclidean (s.position (p t))))‖*‖deriv (P ∘ X) t‖≤deriv g t)→|F r-F l|≤g r-g l:=by
  obtain ⟨K,Y,N,kc,normal,full⟩:=an_arbitrary_original_surface_has_an_actual_end_conjugate_with_a_single_ambient_geometric_normal_for_all_material_parameters s
  have law(q:ℂ→s.carrier)(w:ℂ)(off:q w∉K)(dx:DifferentiableAt ℝ (s.position ∘ q) w):DifferentiableAt ℝ (Y ∘ q) w ∧ ∀v:ℂ,fderiv ℝ (Y ∘ q) w v= -(surfaceCartesianEquiv (N (coordinateToEuclidean (s.position (q w)))) ⨯₃ fderiv ℝ (s.position ∘ q) w v):=⟨(full q w off dx).1,fun v=>((full q w off dx).2 v).1⟩
  refine ⟨K,Y,N,kc,normal,law,?_⟩
  intro n un a p l r lr g P X F test
  apply a_differentiable_real_primitive_whose_derivative_dominates_the_absolute_scalar_slope_bounds_the_whole_endpoint_difference lr
  intro t ht
  obtain ⟨off,dx,dg,bound⟩:=test t ht
  obtain ⟨df,est⟩:=the_vertical_component_of_the_actual_original_end_conjugate_is_differentiable_along_every_regular_material_path_and_its_slope_is_controlled_by_horizontal_speed_times_true_normal_tilt s law un a p off dx
  exact ⟨df,dg,est.trans bound⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_differentiable_real_primitive_whose_derivative_dominates_the_absolute_scalar_slope_bounds_the_whole_endpoint_difference
#print axioms TwoAxisHelicoid.Paper.every_original_punctured_torus_has_a_true_conjugate_whose_vertical_flux_on_every_exterior_regular_connector_is_bounded_by_every_primitive_of_its_tilt_weighted_horizontal_speed

