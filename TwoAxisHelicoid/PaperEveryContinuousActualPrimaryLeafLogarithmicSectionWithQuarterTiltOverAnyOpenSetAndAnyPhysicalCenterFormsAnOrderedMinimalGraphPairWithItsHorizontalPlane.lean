import TwoAxisHelicoid.PaperQuarterTiltOfTheTrueSpatialDerivativesOfAnExponentialNormalProjectionGermBoundsItsActualLogarithmicMinimalGraphSlope
import TwoAxisHelicoid.PaperAnOrderedPairOfActualMinimalGraphsOnALogarithmicRectangleControlsConsecutiveSeparationUniformlyUpToItsOuterAngularCollar
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
theorem BlowdownRegularAtlas.the_positive_height_of_a_continuous_actual_leaf_section_in_exponential_plane_coordinates_at_any_physical_center_forms_an_ordered_minimal_logarithmic_pair_with_zero
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    {x:E3}(reg:x∈L\S){m:E3}(unit:‖m‖=1)(w:E3){U:Set ℂ}(op:IsOpen U):
    letI:=A.intrinsicLeafTopology reg
    ∀(Z:ℂ→IntrinsicBlowdownLeaf A x),ContinuousOn Z U →
    (∀z∈U,concentrationPlaneProjection unit ((Z z).position-w)=Complex.exp z) →
    (∀z∈U,0< inner ℝ ((Z z).position-w) m) →
    (∀z∈U,∀v∈A.tangentPlane (Z z).position,|inner ℝ (coordinateToEuclidean v) m|≤‖coordinateToEuclidean v‖/4) →
    CMLogSeparationPair (fun _=>0) (fun z=>inner ℝ ((Z z).position-w) m) U := by
  let _:=A.intrinsicLeafTopology reg
  intro Z cz project pos tilt
  let P:=concentrationPlaneProjection unit
  let X:=fun t=> (Z t).position
  let Y:=fun t=>X t-w
  let h:=fun t=>inner ℝ (Y t) m
  have decomp:=(the_signed_true_plane_frame_at_a_column_preserves_every_physical_distance_and_its_radian_fibers_are_exactly_the_colding_minicozzi_band_map unit (Or.inl (rfl:(1:ℝ)=1))).1
  have fields(z:ℂ)(zu:z∈U):
      AnalyticAt ℝ h z ∧ SublinearSepLogMinimal h z ∧ fderiv ℝ h z 1 ^ 2 + fderiv ℝ h z I ^ 2 ≤ Real.exp (2*z.re)/4 := by
    have near:∀ᶠ t in 𝓝 z,P (Y t)=Complex.exp t:=by
      filter_upwards [op.mem_nhds zu] with t ht
      exact project t ht
    have bnear:∀ᶠ t in 𝓝 z,P (X t)=Complex.exp t+P w:=by
      filter_upwards [near] with t ht
      change P (X t-w)=_ at ht
      rw [map_sub] at ht
      exact (sub_eq_iff_eq_add.mp ht)
    have kernel(v)(vt:v∈A.tangentPlane (Z z).position)(zero:P (coordinateToEuclidean v)=0):v=0:=by
      let u:=coordinateToEuclidean v
      have dec:=decomp u
      rw [show concentrationPlaneProjection unit u=0 from zero] at dec
      have jzero:concentrationPlaneInclusion unit 0=0 := by
        change ((normalReferencePlaneCoordinates unit) 0:E3)=0
        simp
      rw [jzero,zero_add] at dec
      have eq:=congrArg norm dec
      rw [norm_smul,Real.norm_eq_abs,unit,mul_one] at eq
      have small:=tilt z zu v vt
      have un:‖u‖=0:=by linarith only [show |inner ℝ u m|≤‖u‖/4 from small,eq,norm_nonneg u]
      have uv:=congrArg surfaceCartesianEquiv (norm_eq_zero.mp un)
      simpa only [u,surfaceCartesian_toEuclidean,map_zero] using uv
    obtain ⟨ax,mx,tangent⟩:=A.a_continuous_primary_leaf_lift_of_an_analytic_projected_germ_is_an_actual_analytic_minimal_parametrization_with_all_derivatives_in_its_true_tangent_plane reg P Z ((cz z zu).continuousAt (op.mem_nhds zu)) _ ((analyticAt_cexp.restrictScalars (𝕜:=ℝ)).add analyticAt_const) bnear kernel
    have ay:AnalyticAt ℝ Y z:=ax.sub analyticAt_const
    have my:coordinateMeanCurvature (surfaceCartesianEquiv ∘ Y) z=0:=by
      simpa only [Function.comp_def,Y,X,map_sub,one_smul] using coordinate_minimal_dilation_translation (a:=1) one_ne_zero (surfaceCartesianEquiv w) mx
    obtain ⟨ah,pde⟩:=the_true_height_of_any_analytic_minimal_spatial_germ_projected_by_the_complex_exponential_solves_the_logarithmic_minimal_graph_equation unit ay my near
    refine ⟨ah,pde,a_quarter_tilt_of_all_actual_spatial_derivatives_in_exponential_plane_coordinates_bounds_the_cartesian_slope_of_the_physical_height_by_one_half unit ay near ?_⟩
    intro v
    have dY:fderiv ℝ Y z=fderiv ℝ X z:=by
      change fderiv ℝ (fun t=>X t-w) z=_
      rw [fderiv_sub_const]
    rw [dY]
    simpa only [surfaceEuclidean_toCartesian] using tilt z zu _ (tangent v)
  refine ⟨op,fun _ _=>contDiffAt_const,fun z zu=>(fields z zu).1.contDiffAt,?_,fun z zu=>(fields z zu).2.1,?_,fun z zu=>(fields z zu).2.2,pos⟩
  · intro z _
    have fx:sublinearSepLogFluxX (fun _=>0)=(fun _=>0):=by funext q; simp [sublinearSepLogFluxX]
    have fy:sublinearSepLogFluxY (fun _=>0)=(fun _=>0):=by funext q; simp [sublinearSepLogFluxY]
    simp [SublinearSepLogMinimal,fx,fy]
  · intro z _
    simp
    positivity
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.the_positive_height_of_a_continuous_actual_leaf_section_in_exponential_plane_coordinates_at_any_physical_center_forms_an_ordered_minimal_logarithmic_pair_with_zero
