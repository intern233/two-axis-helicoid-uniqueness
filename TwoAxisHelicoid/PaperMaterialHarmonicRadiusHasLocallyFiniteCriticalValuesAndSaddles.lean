import TwoAxisHelicoid.PaperCriticalPointsInRealAnalyticHarmonicRadiusCoordinates
import TwoAxisHelicoid.PaperEveryHarmonicImmersionHasPositiveTransverseRadiusHessian
import TwoAxisHelicoid.PaperSpinSurfaceRegularStability
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology ContDiff Manifold

/-- In the actual harmonic immersion atlas, every material point has a
neighborhood containing at most one critical value of its physical squared
radius and at most one critical point that is not a local minimum. -/
theorem material_harmonic_radius_has_locally_isolated_nonminimum_critical_points
    {S:Type}[TopologicalSpace S][ChartedSpace ℂ S](X:S→Fin 3→ℝ)
    (charts:∀e∈atlas ℂ S,HarmonicImmersionChart X e)(p:S):
    let ρ:=fun w=>‖coordinateToEuclidean (X w)‖^2
    ∀ᶠ z in 𝓝 p,¬spinSurfaceRegularAt ρ z→ρ z=ρ p ∧ (z=p ∨ IsLocalMin ρ z) ∧ (¬IsLocalMin ρ p→z=p):=by
  intro ρ
  let e:=chartAt ℂ p
  let f:=ρ ∘ e.symm
  have pe:p∈e.source:=mem_chart_source ℂ p
  have pt:e p∈e.target:=e.map_source pe
  obtain ⟨har,_,inj⟩:=charts e (chart_mem_atlas ℂ p) (e p) pt
  obtain ⟨an,pos⟩:=positive_transverse_squared_radius_in_genuine_harmonic_chart har inj
  have loc:=planar_transverse_analytic_critical_values_and_nonminimum_isolation (f:=f) an pos
  have pull(q:S)(qs:q∈e.source)(m:IsLocalMin f (e q)):IsLocalMin ρ q:=by
    filter_upwards [e.open_source.mem_nhds qs,(e.continuousAt qs).eventually m] with v vs mv
    simpa only [f,comp_apply,e.left_inv qs,e.left_inv vs] using mv
  filter_upwards [e.open_source.mem_nhds pe,(e.continuousAt pe).eventually loc] with z zs data no
  have dz:fderiv ℝ f (e z)=0:=by by_contra n;exact no ⟨p,zs,n⟩
  obtain ⟨eq,which,iso⟩:=data dz
  have val:ρ z=ρ p:=by simpa only [f,comp_apply,e.left_inv zs,e.left_inv pe] using eq
  refine ⟨val,which.imp (e.injOn zs pe) (pull z zs),?_⟩
  intro non
  exact e.injOn zs pe (iso (fun m=>non (pull p pe m)))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.material_harmonic_radius_has_locally_isolated_nonminimum_critical_points
