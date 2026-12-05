import TwoAxisHelicoid.PaperSameLevelLocalMinimaCannotAccumulateAtANonminimum
import TwoAxisHelicoid.PaperEveryHarmonicImmersionHasPositiveTransverseRadiusHessian
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Metric
open scoped Topology ContDiff Manifold

/-- The actual radius of the unmarked original minimal immersion cannot
have local minima of the same value accumulating at a nonminimum. -/
theorem PaperSurface.no_equal_radius_local_minima_near_nonminimal_contact (s:PaperSurface)(o:s.carrier):
    let ρ:=fun w=>‖coordinateToEuclidean (s.position w)‖
    ¬IsLocalMin ρ o→∀ᶠ w in 𝓝 o,ρ w=ρ o→¬IsLocalMin ρ w:=by
  intro ρ notmin
  obtain ⟨S,_,charts⟩:=punctured_torus_minimal_induced_harmonic_atlas s.topologicalType s.smooth s.immersion s.minimal
  let e:=S.chartAt o
  let z:=e o
  let f:=fun u:ℂ=>(ρ (e.symm u))^2
  have eo:o∈e.source:=S.mem_chart_source o
  have zp:z∈e.target:=e.map_source eo
  have back:e.symm z=o:=e.left_inv eo
  obtain ⟨har,_,inj⟩:=charts e (S.chart_mem_atlas o) z zp
  obtain ⟨an,pos⟩:=positive_transverse_squared_radius_in_genuine_harmonic_chart har inj
  have no:¬IsLocalMin f z:=by
    intro localMin
    apply notmin
    filter_upwards [e.open_source.mem_nhds eo,(e.continuousAt eo).eventually localMin] with q sq low
    change ρ (e.symm z)^2≤ρ (e.symm (e q))^2 at low
    rw [back,e.left_inv sq] at low
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp low
  have near:=analytic_planar_nonminimum_excludes_nearby_same_level_local_minima (f:=f) an no pos
  filter_upwards [e.open_source.mem_nhds eo,(e.continuousAt eo).eventually near] with w ws isolated
  intro equal minw
  have wback:e.symm (e w)=w:=e.left_inv ws
  have same:f (e w)=f z:=by change ρ (e.symm (e w))^2=ρ (e.symm z)^2;rw [wback,back,equal]
  have lim:Tendsto e.symm (𝓝 (e w)) (𝓝 w):=by simpa only [wback] using (e.continuousAt_symm (e.map_source ws)).tendsto
  have m:IsLocalMin f (e w):=by
    filter_upwards [lim.eventually minw] with u l
    change ρ (e.symm (e w))^2≤ρ (e.symm u)^2
    rw [wback]
    exact pow_le_pow_left₀ (norm_nonneg _) l 2
  have hit:w=o:=e.injOn ws eo (isolated same m)
  exact notmin (hit ▸ minw)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PaperSurface.no_equal_radius_local_minima_near_nonminimal_contact

