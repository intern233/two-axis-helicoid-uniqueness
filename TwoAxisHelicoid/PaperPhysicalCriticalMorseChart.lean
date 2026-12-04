import TwoAxisHelicoid.PaperComplexPositiveMorseDisk
import TwoAxisHelicoid.PaperSmallCurvatureRadialCriticalHessian
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold Bundle
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- At an actual critical point of an immersed minimal surface with small
radius times curvature, a smooth physical surface coordinate makes the
squared distance exactly its critical value plus the squared disk radius. -/
theorem physical_squared_distance_has_smooth_minimum_chart
    {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (Y:M→Fin 3→ℝ) (p:M) (b:SurfaceEuclideanSpace)
    (reg:RegularImmersionChart Y (chartAt ℂ p))
    (mn:coordinateMeanCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)=0)
    (small:‖coordinateToEuclidean (Y p)-b‖*surfaceCurvatureScale Y p≤1/2)
    (critical:fderiv ℝ (fun z=>‖coordinateToEuclidean (Y ((chartAt ℂ p).symm z))-b‖^2) ((chartAt ℂ p) p)=0) :
    ∃ J:OpenPartialHomeomorph M ℂ,p∈J.source ∧ J p=0 ∧
      (∀ᶠ w in 𝓝 p,ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ J w) ∧
      (∀ᶠ z in 𝓝 (0:ℂ),ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ J.symm z) ∧
      ∀ᶠ w in 𝓝 p,‖coordinateToEuclidean (Y w)-b‖^2=‖coordinateToEuclidean (Y p)-b‖^2+‖J w‖^2 := by
  let c:=chartAt ℂ p
  let x:=c p
  let f:=fun w:ℂ=>‖coordinateToEuclidean (Y (c.symm w))-b‖^2
  have pin:p∈c.source:=mem_chart_source ℂ p
  have h0:c.symm x=p:=c.left_inv pin
  have hit:x∈c.target:=c.map_source pin
  have sm:∀ᶠ z in 𝓝 x,ContDiffAt ℝ ∞ f z:=by
    filter_upwards [c.open_target.mem_nhds hit] with z hz
    exact ((coordinateToEuclidean.contDiff.contDiffAt.comp z (reg z hz).1).sub contDiffAt_const).norm_sq (𝕜:=ℝ)
  have small':‖coordinateToEuclidean (Y (c.symm x))-b‖*chartCurvatureScale (Y ∘ c.symm) x≤1/2:=by
    rw [h0];exact small
  have pos(v:ℂ)(nv:v≠0):0<fderiv ℝ (fderiv ℝ f) x v v:=by
    have h:=critical_squared_radius_hessian_dominates_induced_metric Y c reg hit mn b small' critical v
    have non:coordinateToEuclidean (fderiv ℝ (Y ∘ c.symm) x v)≠0:=by
      intro hzero
      have h:=congrArg surfaceCartesianEquiv hzero
      rw [surfaceCartesian_toEuclidean,map_zero] at h
      apply nv
      apply (reg x hit).2
      rw [map_zero]
      exact h
    exact (sq_pos_of_pos (norm_pos_iff.mpr non)).trans_le h
  obtain ⟨d,src,cent,sd,bd,form⟩:=complex_positive_critical_point_has_smooth_disk sm critical pos
  let E:=Complex.equivRealProdCLM.symm
  let J:OpenPartialHomeomorph M ℂ:=(c.trans d).trans E.toHomeomorph.toOpenPartialHomeomorph
  have D0:(0:ℝ×ℝ)∈d.target:=cent ▸ d.map_source src
  have hx:d.symm 0=x:=cent ▸ d.left_inv src
  have co:c∈IsManifold.maximalAtlas 𝓘(ℝ,ℂ) ∞ M:=IsManifold.chart_mem_maximalAtlas _
  have toX:=c.continuousAt pin
  have e0:E.symm (0:ℂ)=0:=map_zero _
  have ed:Tendsto E.symm (𝓝 (0:ℂ)) (𝓝 (0:ℝ×ℝ)):=e0 ▸ (E.symm.continuous.continuousAt (x:=0)).tendsto
  have DC:Tendsto d.symm (𝓝 (0:ℝ×ℝ)) (𝓝 x):=hx ▸ (d.symm.continuousAt D0).tendsto
  refine ⟨J,⟨⟨pin,src⟩,mem_univ _⟩,by change E (d x)=0;rw [cent,map_zero],?_,?_,?_⟩
  · filter_upwards [c.open_source.mem_nhds pin,toX.tendsto.eventually sd] with w hw h
    exact E.contDiff.contMDiff.contMDiffAt.comp w (h.contMDiffAt.comp w (contMDiffAt_of_mem_maximalAtlas co hw))
  · filter_upwards [ed.eventually bd,(DC.comp ed).eventually (c.open_target.mem_nhds hit)] with z hz ht
    exact (contMDiffAt_symm_of_mem_maximalAtlas co ht).comp z (hz.contMDiffAt.comp z E.symm.contDiff.contMDiff.contMDiffAt)
  · filter_upwards [toX.tendsto.eventually form,c.open_source.mem_nhds pin] with w hw inside
    change f (c w)=f x+_+_ at hw
    dsimp only [f] at hw
    rw [c.left_inv inside,h0] at hw
    change _= _+‖E (d (c w))‖^2
    rw [←normSq_eq_norm_sq,normSq_apply]
    change _=‖coordinateToEuclidean (Y p)-b‖^2+((d (c w)).1*(d (c w)).1+(d (c w)).2*(d (c w)).2)
    nlinarith only [hw]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_squared_distance_has_smooth_minimum_chart
