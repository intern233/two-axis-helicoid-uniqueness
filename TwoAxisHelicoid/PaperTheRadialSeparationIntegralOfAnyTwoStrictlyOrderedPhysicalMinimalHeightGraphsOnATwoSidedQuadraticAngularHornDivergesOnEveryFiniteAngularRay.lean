import TwoAxisHelicoid.PaperEachQuadraticAngularHornContainsAllUnitLogarithmicNeighborhoodsOfAnEntireTranslatedStrictlySuperlinearParabolicWedge
import TwoAxisHelicoid.PaperEveryTrueSmallSlopeMinimalLogarithmicGraphOverAUnitLogDiskHasAllMixedLogarithmicHeightHessiansAtItsCenterControlledByOneUniversalConstantTimesThePhysicalRadius
import TwoAxisHelicoid.PaperThePhysicalLogarithmicMinimalGraphDifferenceHasExponentiallyEuclideanCoefficientsAtEverySublinearSlopePowerWithTheActualCartesianRadiusHessianBound
import TwoAxisHelicoid.PaperTheDivergenceFormLogarithmicMinimalSurfaceEquationItselfImpliesThePrecisePolynomialPhysicalEquationForEverySmoothHeightGerm
import TwoAxisHelicoid.PaperFiniteSeparationContradiction
import TwoAxisHelicoid.PaperTheActualPointwiseZeroMeanCurvatureOfALogarithmicMaterialGraphImpliesTheLogarithmicMinimalGraphEquationArbitrarilyCloseToItsConeBoundary
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex MeasureTheory
open scoped Topology ContDiff Interval

theorem the_radial_integral_of_the_positive_separation_of_two_true_minimal_log_graphs_on_a_full_quadratic_angular_horn_diverges_on_every_fixed_ray_under_sublinear_slope_growth {L K β:ℝ}(lp:0<L)(kp:0≤K)(b1:β<1)(f g:ℂ→ℝ)
    (order:∀z∈primaryQuadraticAngularHorn L,g z<f z)
    (geom:∀h∈({f,g}:Set (ℂ→ℝ)),∀z∈primaryQuadraticAngularHorn L,ContDiffAt ℝ ∞ h z ∧
      coordinateMeanCurvature (logarithmicGraph h) z=0 ∧ ∀b:ℂ,|fderiv ℝ h z b|≤K*Real.exp (β*z.re)*‖b‖ ∧
        |fderiv ℝ h z b|≤(Real.exp z.re/4)*‖b‖)
    (θ:ℝ):∃X≥(2:ℝ),∀x>X,Tendsto (fun r:ℝ=>∫s in (0:ℝ)..r,f ⟨x+s,θ⟩-g ⟨x+s,θ⟩) atTop atTop:=by
  obtain ⟨X,x2,buf⟩:=an_entire_strictly_superlinear_parabolic_wedge_together_with_all_its_translated_unit_logarithmic_disks_fits_inside_every_quadratic_angular_horn lp θ
  let w:ℂ:=(θ:ℂ)*I
  let V:=parabolicWedge X (1/2)
  let u(z:ℂ):=f (w+z)
  let v(z:ℂ):=g (w+z)
  have small(z:ℂ)(zv:z∈V):closedBall (w+z) 1⊆primaryQuadraticAngularHorn L:=by simpa only [w,add_comm] using buf z zv
  have inc(z:ℂ)(zv:z∈V):w+z∈primaryQuadraticAngularHorn L:=small _ zv (mem_closedBall_self zero_le_one)
  have re(z:ℂ):(w+z).re=z.re:=by simp [w]
  have tr(i:Fin 2)(h:ℂ→ℝ):parabolicD i (fun z=>h (w+z))=(fun z=>parabolicD i h (w+z)):=by
    funext z;unfold parabolicD;rw [fderiv_comp_add_left]
  have deriv(h:ℂ→ℝ)(m:h∈({f,g}:Set (ℂ→ℝ)))(z:ℂ)(zv:z∈V):
      ContDiffAt ℝ ∞ (fun t=>h (w+t)) z ∧ physicalLogMinimalEquation (fun t=>h (w+t)) z ∧
      ∀i,|parabolicD i (fun t=>h (w+t)) z|≤K*Real.exp (β*z.re):=by
    obtain ⟨sh,mh,sl⟩:=geom h m _ (inc _ zv)
    have pde:=the_divergence_form_logarithmic_minimal_graph_equation_implies_the_exact_nondegenerate_polynomial_physical_height_equation sh (the_logarithmic_minimal_graph_equation_at_one_point_follows_from_its_rescaled_spatial_mean_curvature_at_that_point (sh.of_le (by simp)) mh)
    refine ⟨sh.comp z (contDiffAt_const.add contDiffAt_id),?_,?_⟩
    · unfold physicalLogMinimalEquation at pde ⊢
      simp only [tr,re] at pde ⊢
      exact pde
    · intro i
      rw [tr,←re z]
      have nm:‖parabolicBasis i‖=1:=by fin_cases i <;> simp [parabolicBasis]
      simpa only [parabolicD,nm,mul_one] using (sl (parabolicBasis i)).1
  have F(z:ℂ)(hz:z∈V):=deriv f (by simp) z hz
  have G(z:ℂ)(hz:z∈V):=deriv g (by simp) z hz
  let d:=fun z=>u z-v z
  let a:=logSheetPrincipal u
  let b:=logSheetDrift u v
  have coeff:parabolicExponentialCoefficients a b X (1/2):=by
    apply the_difference_of_two_physical_logarithmic_minimal_graphs_has_exponentially_euclidean_coefficients_under_every_strictly_sublinear_power_slope_bound_and_linear_radius_hessian_bound (H:=90000) (by norm_num) kp b1
    · exact Eventually.of_forall (fun x z hz eq i=>eq ▸ ⟨(F z hz).2.2 i,(G z hz).2.2 i⟩)
    · apply Eventually.of_forall
      intro x z hz eq i j
      have gg:=geom g (by simp)
      have bound:=the_actual_mixed_logarithmic_height_hessian_of_any_minimal_logarithmic_graph_is_bounded_by_one_universal_constant_times_the_physical_radius_on_each_unit_log_disk (a:=w+z) (fun t ht=>(gg t (small z hz (ball_subset_closedBall ht))).1)
        (fun t ht=>(gg t (small z hz (ball_subset_closedBall ht))).2.1) (fun t=>((gg _ (inc z hz)).2.2 t).2)
        (parabolicBasis i) (parabolicBasis j) (by fin_cases i <;> simp [parabolicBasis]) (by fin_cases j <;> simp [parabolicBasis])
      change |parabolicD i (parabolicD j (fun t=>g (w+t))) z|≤_
      rw [tr,tr]
      rw [re,eq] at bound
      exact bound
  have sm:ContDiffOn ℝ 2 d V:=fun z hz=>(((F _ hz).1.sub (G _ hz).1).of_le (by simp)).contDiffWithinAt
  have ord(z:ℂ)(hz:z∈V):0<d z:=sub_pos.mpr (order _ (inc _ hz))
  have sol(z:ℂ)(hz:z∈V):parabolicOp a b d z=0:=physical_log_minimal_difference_equation (F _ hz).1 (G _ hz).1 (F _ hz).2.1 (G _ hz).2.1
  refine ⟨X,x2,?_⟩
  intro x xx
  have xp:0<x:=by linarith
  have limit:=parabolic_positive_separation_integral (by norm_num : (0:ℝ)<1/2) a b d sm ord sol coeff xp xx
  have coord(q:ℝ):w+(q:ℂ)=(⟨q,θ⟩:ℂ):=by apply Complex.ext <;> simp [w]
  simpa only [d,u,v,coord] using limit
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_radial_integral_of_the_positive_separation_of_two_true_minimal_log_graphs_on_a_full_quadratic_angular_horn_diverges_on_every_fixed_ray_under_sublinear_slope_growth
