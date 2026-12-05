import TwoAxisHelicoid.PaperPositiveLeafNormalizedCurvatureChart
import TwoAxisHelicoid.CM4LemmaII21
import TwoAxisHelicoid.TubeGreenDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Manifold Bundle
open scoped Topology ContDiff RealInnerProductSpace NNReal ENNReal Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
private local instance (N:TopologicalSpace.Opens ℂ) : LocallyCompactSpace N:=N.isOpen.locallyCompactSpace
private local instance (N:TopologicalSpace.Opens ℂ) : SigmaCompactSpace N:=by infer_instance
private local instance:PreconnectedSpace (cm1OpenDisk 1):=isPreconnected_iff_preconnectedSpace.mp (convex_ball (0:ℂ) 1).isPreconnected

/-- The fixed complex disk chart supplies the global unit normal and conformal
atlas needed for the intrinsic-to-extrinsic minimal disk estimate. -/
theorem actual_physical_disk_cm_chart_data
    (Z:ℂ→E3)(geo:∀z∈complexUnitDisk,HarmonicAt Z z ∧
      (inner ℝ (fderiv ℝ Z z 1) (fderiv ℝ Z z I)=0 ∧ ‖fderiv ℝ Z z 1‖=‖fderiv ℝ Z z I‖) ∧ Injective (fderiv ℝ Z z)):
    let D:=cm1OpenDisk 1
    let Y:=physicalDiskCartesian Z
    (∀x:D,∀y∈(chartAt ℂ x).target,ConformalCoordinateDerivatives (Y ∘ (chartAt ℂ x).symm) y) ∧
    ∃N:D→E3,Continuous N ∧ (∀q,‖N q‖=1) ∧
      ∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0:=by
  intro D Y
  let T:=surfaceCartesianEquiv ∘ Z
  have sm(z:ℂ)(hz:z∈D):ContDiffAt ℝ ∞ T z:=by
    apply contDiffAt_pi.mpr
    intro j
    exact (_root_.HarmonicAt.analyticAt (((geo _ hz).1.comp_CLM surfaceCartesianEquiv.toContinuousLinearMap).comp_CLM (ContinuousLinearMap.proj j))).contDiffAt
  have inj(z:ℂ)(hz:z∈D):Injective (fderiv ℝ T z):=by
    rw [show fderiv ℝ T z=surfaceCartesianEquiv.toContinuousLinearMap.comp (fderiv ℝ Z z) from
      (surfaceCartesianEquiv.hasFDerivAt.comp z ((geo _ hz).1.1.differentiableAt (by simp)).hasFDerivAt).fderiv]
    exact surfaceCartesianEquiv.injective.comp (geo _ hz).2.2
  refine ⟨?_,fun q:D=>euclideanUnitChartNormal T q,?_,fun q=>euclideanUnitChartNormal_unit (inj _ q.property),?_⟩
  · intro x y hy
    have germ:=open_surface_chart_germ D x T hy
    have mem:y∈D:=by rw [←open_surface_chart_inverse_value D x hy];exact ((chartAt ℂ x).symm y).property
    have dt:=(sm y mem).differentiableAt (by simp)
    change ConformalCoordinateDerivatives ((fun p:D=>T p) ∘ (chartAt ℂ x).symm) y
    rw [conformalCoordinateDerivatives_iff_dot (dt.congr_of_eventuallyEq germ),germ.fderiv_eq]
    exact (conformalCoordinateDerivatives_iff_dot dt).mp
      (euclidean_coordinate_data_of_harmonic_conformal (geo _ mem).1 (geo _ mem).2.1).2
  · exact continuous_iff_continuousAt.mpr fun q=>(euclideanUnitChartNormal_contDiffAt ((sm _ q.property).of_le (by simp)) (inj _ q.property)).continuousAt.comp continuous_subtype_val.continuousAt
  · intro q v
    have germ:=open_surface_chart_germ D q T ((chartAt ℂ q).map_source (mem_chart_source ℂ q))
    change inner ℝ (coordinateToEuclidean (fderiv ℝ ((fun p:D=>T p) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (euclideanUnitChartNormal T q)=0
    rw [germ.fderiv_eq,real_inner_comm]
    exact tube_unit_normal_tangent (inj _ q.property) v
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_physical_disk_cm_chart_data
