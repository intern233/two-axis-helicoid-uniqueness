import TwoAxisHelicoid.PaperEveryTrueHeightIsRealAnalyticInTransversePhysicalProjectionCoordinates
import TwoAxisHelicoid.PaperPhysicalPlanarDiskFamily
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
/-- A continuous transverse section of the actual material projection has an
analytic physical height on its whole open domain, including after dilation. -/
theorem a_true_continuous_transverse_projection_section_of_a_dilated_material_surface_has_analytic_height
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){m:E3}(unit:‖m‖=1)
    {a:ℝ}(pos:0<a){U:Set ℂ}(op:IsOpen U){φ:ℂ→s.carrier}(cf:ContinuousOn φ U)
    (proj:∀z∈U,concentrationPlaneProjection unit (a • coordinateToEuclidean (s.position (φ z)))=z)
    (tr:∀z∈U,inner ℝ m (N (coordinateToEuclidean (s.position (φ z))))≠0):
    ∀z∈U,AnalyticAt ℝ (fun w=>inner ℝ m (a • coordinateToEuclidean (s.position (φ w)))) z:=by
  let P:=concentrationPlaneProjection unit
  let X:=coordinateToEuclidean ∘ s.position
  let h:=innerSL ℝ m
  have iso(v:E3):‖fixedNormalProjection m v‖=‖P v‖:=by
    change ‖fixedNormalProjection m v‖=‖(normalReferencePlaneCoordinates unit).symm ((normalReferencePlane m).orthogonalProjectionOnto v)‖
    rw [LinearIsometryEquiv.norm_map]
    change _=‖((normalReferencePlane m).orthogonalProjectionOnto v:E3)‖
    rw [normalReferencePlane_projection unit]
  have divide(z:ℂ)(hz:z∈U):P (X (φ z))=a⁻¹ • z:=by
    have e:=proj z hz
    rw [map_smul] at e
    simpa only [P,X,Function.comp_apply,inv_smul_smul₀ pos.ne'] using congrArg (fun w:ℂ=>a⁻¹ • w) e
  intro z hz
  obtain ⟨f,an,agree⟩:=each_linear_physical_height_has_a_real_analytic_germ_in_transverse_projection_coordinates s normal P iso h (φ z) (tr z hz)
  let V:ℂ→L[ℝ]ℂ:=a⁻¹ • ContinuousLinearMap.id ℝ ℂ
  have arg:P (X (φ z))=V z:=divide z hz
  have af:AnalyticAt ℝ (fun w=>a*f (V w)) z:=analyticAt_const.mul ((arg ▸ an).comp (V.analyticAt z))
  apply af.congr
  filter_upwards [(cf.continuousAt (op.mem_nhds hz)).tendsto.eventually agree,op.mem_nhds hz] with w hg hw
  change a*f (V w)=inner ℝ m (a • X (φ w))
  rw [real_inner_smul_right,←show P (X (φ w))=V w from divide w hw]
  exact congrArg (a*·) hg.symm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_true_continuous_transverse_projection_section_of_a_dilated_material_surface_has_analytic_height
