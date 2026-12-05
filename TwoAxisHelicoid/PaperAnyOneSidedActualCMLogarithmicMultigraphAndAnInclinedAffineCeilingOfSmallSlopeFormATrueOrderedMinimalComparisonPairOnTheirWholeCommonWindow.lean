import TwoAxisHelicoid.PaperAnyAffinePlaneOfSmallCartesianSlopeIsAnActualMinimalLogarithmicComparisonGraphInTheEntireTruePolarChartWithItsPreciseSquaredPhysicalSlope
import TwoAxisHelicoid.PaperAnOrderedPairOfActualMinimalGraphsOnALogarithmicRectangleControlsConsecutiveSeparationUniformlyUpToItsOuterAngularCollar
import TwoAxisHelicoid.PaperTheActualPointwiseZeroMeanCurvatureOfALogarithmicMaterialGraphImpliesTheLogarithmicMinimalGraphEquationArbitrarilyCloseToItsConeBoundary
import TwoAxisHelicoid.AlmostFlatSubsectorStrip
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Metric Topology Complex
open scoped Topology ContDiff
theorem an_actual_colding_minicozzi_material_multigraph_and_any_affine_plane_strictly_to_one_side_of_it_form_an_ordered_minimal_logarithmic_graph_pair_with_their_true_cartesian_slopes
    {M:Type*}[TopologicalSpace M]{X:M→Fin 3→ℝ}{κ:M→ℝ}{T:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)}
    {Ψ:ℂ→M}{u:ℂ→ℝ}{a R α ε:ℝ}{N:ℕ}(G:AlmostFlatMultigraph X κ T Ψ u a R α N ε)(small:ε^2≤1/4)
    (b:ℝ)(P:ℂ→L[ℝ]ℝ)(tilt:(P 1)^2+(P I)^2≤1/4):
    let U:=almostFlatLogRegion a R α N
    let v:=fun z:ℂ=>b+P (Complex.exp z)
    ((∀z∈U,u z<v z)→CMLogSeparationPair u v U)
    ∧ ((∀z∈U,v z<u z)→CMLogSeparationPair v u U):=by
  intro U v
  have op:IsOpen U:=by
    change IsOpen ({z:ℂ|Real.log a < z.re}∩({z:ℂ|z.re < Real.log R}∩({z:ℂ|α < z.im}∩{z:ℂ|z.im < α+2*Real.pi*(N:ℝ)})))
    exact (isOpen_lt continuous_const Complex.continuous_re).inter ((isOpen_lt Complex.continuous_re continuous_const).inter ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)))
  obtain ⟨smo,plane⟩:=the_logarithmic_lift_of_every_affine_plane_solves_the_true_minimal_graph_equation_and_its_logarithmic_gradient_is_exactly_its_cartesian_slope_times_the_physical_radius b P
  have smooth(z:ℂ)(hz:z∈U):ContDiffAt ℝ 2 u z:=(G.smooth z hz).of_le (by simp)
  have min(z:ℂ)(hz:z∈U):SublinearSepLogMinimal u z:=the_logarithmic_minimal_graph_equation_at_one_point_follows_from_its_rescaled_spatial_mean_curvature_at_that_point (smooth z hz) (G.minimal z hz)
  have norm(z:ℂ)(hz:z∈U):fderiv ℝ u z 1 ^ 2+fderiv ℝ u z I ^ 2 ≤ Real.exp (2*z.re)/4:=(G.gradient z hz).trans (by linarith only [mul_le_mul_of_nonneg_right small (Real.exp_pos (2*z.re)).le])
  have normP(z:ℂ):fderiv ℝ v z 1 ^ 2+fderiv ℝ v z I ^ 2 ≤ Real.exp (2*z.re)/4:=by
    rw [(plane z).2];linarith only [mul_le_mul_of_nonneg_right tilt (Real.exp_pos (2*z.re)).le]
  exact ⟨fun low=>⟨op,smooth,fun z _=>smo.contDiffAt.of_le (by simp),min,fun z _=>(plane z).1,norm,fun z _=>normP z,low⟩,
    fun hi=>⟨op,fun z _=>smo.contDiffAt.of_le (by simp),smooth,fun z _=>(plane z).1,min,fun z _=>normP z,norm,hi⟩⟩
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.an_actual_colding_minicozzi_material_multigraph_and_any_affine_plane_strictly_to_one_side_of_it_form_an_ordered_minimal_logarithmic_graph_pair_with_their_true_cartesian_slopes
