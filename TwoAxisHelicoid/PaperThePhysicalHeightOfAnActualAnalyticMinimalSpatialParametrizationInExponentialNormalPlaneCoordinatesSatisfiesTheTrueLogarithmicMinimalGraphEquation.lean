import TwoAxisHelicoid.PaperAnyContinuousLiftToTheSameTruePrimaryLeafOfARealAnalyticTransverseProjectionParametrizationIsItselfAnalyticMinimalAndDifferentiatesIntoTheActualTangentPlane
import TwoAxisHelicoid.PaperProperRotation
import TwoAxisHelicoid.PaperTheSignedTrueColumnBandFrameIsAnActualGlobalOrthogonalSpatialIsometryAndItsPhysicalBandFibersRecoverBothOriginalProjectionAndCartesianHeight
import TwoAxisHelicoid.PaperTheActualPointwiseZeroMeanCurvatureOfALogarithmicMaterialGraphImpliesTheLogarithmicMinimalGraphEquationArbitrarilyCloseToItsConeBoundary
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace Matrix ContDiff

theorem the_true_height_of_any_analytic_minimal_spatial_germ_projected_by_the_complex_exponential_solves_the_logarithmic_minimal_graph_equation
    {m:E3}(unit:‖m‖=1){Y:ℂ→E3}{z:ℂ}(ay:AnalyticAt ℝ Y z)
    (minimal:coordinateMeanCurvature (surfaceCartesianEquiv ∘ Y) z=0)
    (proj:∀ᶠ t in 𝓝 z,concentrationPlaneProjection unit (Y t)=Complex.exp t):
    let h:=fun t=>inner ℝ (Y t) m
    AnalyticAt ℝ h z ∧ SublinearSepLogMinimal h z := by
  intro h
  let H:=innerSL ℝ m
  have same(t:ℂ):H (Y t)=h t:=by
    change inner ℝ m (Y t)=inner ℝ (Y t) m
    exact real_inner_comm (Y t) m
  have ah:AnalyticAt ℝ h z:=((H.analyticAt _).comp ay).congr (Filter.Eventually.of_forall same)
  obtain ⟨T,coords⟩:=the_signed_cartesian_frame_of_a_genuine_column_is_a_global_orthogonal_spatial_isometry unit (e:=-1) (Or.inr rfl)
  let E:=paperRotationCoordinates T
  have frame(x:E3):E (surfaceCartesianEquiv x)=signedTrueColumnCartesianFrame unit (-1) x:=by
    change surfaceCartesianEquiv (T (coordinateToEuclidean (surfaceCartesianEquiv x)))=_
    rw [surfaceEuclidean_toCartesian,coords,surfaceCartesian_toEuclidean]
  have gram:(fun t:ℂ=>0+E ((surfaceCartesianEquiv ∘ Y) t)) =ᶠ[𝓝 z] logarithmicGraph h:=by
    filter_upwards [proj] with t pt
    rw [zero_add,Function.comp_apply,frame]
    change ![(concentrationPlaneProjection unit (Y t)).re,(concentrationPlaneProjection unit (Y t)).im,-(-1:ℝ)*inner ℝ (Y t) m]=![(Complex.exp t).re,(Complex.exp t).im,h t]
    rw [pt,neg_neg,one_mul]
  have zero:=coordinate_minimal_orthogonal_affine E (paperRotationCoordinates_inner T) (0:Fin 3→ℝ) minimal
  exact ⟨ah,the_logarithmic_minimal_graph_equation_at_one_point_follows_from_its_rescaled_spatial_mean_curvature_at_that_point ah.contDiffAt ((coordinateMeanCurvature_congr gram).symm.trans zero)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_true_height_of_any_analytic_minimal_spatial_germ_projected_by_the_complex_exponential_solves_the_logarithmic_minimal_graph_equation
