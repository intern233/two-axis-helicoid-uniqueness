import TwoAxisHelicoid.PaperFlatSeparatorCenterCM
import TwoAxisHelicoid.OneSidedDiskCurvatureUnconditional
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace Manifold ContDiff
/-- A single physical transverse disk, bounded strictly on one side of
the plane through its sphere center, satisfies the CM IV estimate. -/
theorem curvature_bound_of_single_transverse_disk_on_one_side (cm:OneSidedEmbeddedMinimalDiskEstimate)
    {M:Type}[TopologicalSpace M][T2Space M][ChartedSpace ℂ M][IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y:M→Fin 3→ℝ}(emb:IsClosedEmbedding Y)(reg:∀p,RegularImmersionChart Y (chartAt ℂ p))
    (minim:∀p,coordinateMeanCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)=0)
    (p:M)(c n:E3)(un:‖n‖=1){t:ℝ}(tp:0<t)(cut:regularDiskCutAt Y c t):
    let X:=coordinateToEuclidean ∘ Y
    let V:=connectedComponentIn (X ⁻¹' ball c t) p
    dist (X p) c<t/2→dist (X p) c<cm.choose*(t/2)→
    (∀q∈closure V,0 < inner ℝ (X q-c) n)→surfaceCurvatureScale Y p≤(t/2)⁻¹:=by
  intro X V near hit above
  let r:=t/2
  have rp:0<r:=half_pos tp
  have rr:2*r=t:=by dsimp [r];ring
  have inside:X p∈ball c t:=near.trans (half_lt_self tp)
  have center:p∈V:=mem_connectedComponentIn inside
  have cX:Continuous X:=coordinateToEuclidean.continuous.comp emb.continuous
  let _ : LocallyConnectedSpace M:=ChartedSpace.locallyConnectedSpace ℂ _
  have op:IsOpen V:=(isOpen_ball.preimage cX).connectedComponentIn
  obtain ⟨tr,disks⟩:=cut
  obtain ⟨edge,D,ident⟩:=disks p inside
  have pin:p∈V∩X ⁻¹' ball c r:=⟨center,near⟩
  have out:=cm.choose_spec.2 M Y emb reg minim V c n r rp un op
    (by rw [rr];exact connectedComponentIn_subset _ _) (by rw [rr];exact edge)
    (fun x hx=>tr x (mem_sphere.mp (edge x hx))) ⟨D,ident⟩ above p pin ⟨p,mem_connectedComponentIn pin,hit⟩
  obtain ⟨u,v,hu,hv,orth⟩ := immersed_chart_has_orthonormal_directions ((reg p) _ (mem_chart_target ℂ p)).2
  have bound := out u v hu hv orth
  have eq := minimal_chart_squared_shape_norm (reg p) (mem_chart_target ℂ p) (minim p) hu hv
  have k : 0≤-(chartGaussianCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)) := by
    have a₁ := sq_nonneg (‖fderiv ℝ (euclideanUnitChartNormal (Y ∘ (chartAt ℂ p).symm)) ((chartAt ℂ p) p) u‖)
    have a₂ := sq_nonneg (‖fderiv ℝ (euclideanUnitChartNormal (Y ∘ (chartAt ℂ p).symm)) ((chartAt ℂ p) p) v‖)
    dsimp only at eq; nlinarith
  have sq : (surfaceCurvatureScale Y p)^2= -(chartGaussianCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)) :=
    Real.sq_sqrt k
  dsimp only at eq bound
  nlinarith [surfaceCurvatureScale_nonnegative Y p,inv_pos.mpr rp]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.curvature_bound_of_single_transverse_disk_on_one_side
