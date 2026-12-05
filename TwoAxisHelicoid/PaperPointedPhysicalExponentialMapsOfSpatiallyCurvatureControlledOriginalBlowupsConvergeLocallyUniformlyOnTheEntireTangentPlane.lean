import TwoAxisHelicoid.PaperThePhysicalExponentialParametrizationsOfCurvatureNormalizedOriginalSurfacesHaveUniformLipschitzBoundsOnEveryCurvatureControlledSpatialWindow
import TwoAxisHelicoid.PaperPointedJetCompactness
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold Bundle
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- On the entire tangent parameter plane the original rescaled exponential maps have a common
locally uniform limit, which retains explicit Lipschitz constants on every finite disk. -/
theorem locally_uniform_limits_on_the_entire_plane_of_the_true_physical_exponential_maps_of_locally_curvature_controlled_blowups
    {I:Type*}(s:PaperSurface)(l:Ultrafilter I)(b:I→ℝ)(bp:∀i,0<b i)(p:I→s.carrier)
    (curv:∀R>0,∀ᶠ i in (l:Filter I),∀w:s.carrier,‖b i • (coordinateToEuclidean (s.position w)-coordinateToEuclidean (s.position (p i)))‖<R →
      surfaceCurvatureScale (fun v=>b i • (s.position v-s.position (p i))) w≤2):
    ∃f:ℂ→E3,TendstoLocallyUniformly (fun i=>s.pointedPhysicalExponential (p i) (b i)) f (l:Filter I) ∧
      f 0=0 ∧ Continuous f ∧ ∀R>0,∀z∈ball (0:ℂ) R,∀w∈ball (0:ℂ) R,
        dist (f z) (f w)≤Real.exp (2*R)*dist z w:=by
  let F:=fun i=>s.pointedPhysicalExponential (p i) (b i)
  let g:=s.physicalInducedMetric
  let X:=coordinateToEuclidean ∘ s.position
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ :PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let _:=s.physical_sigmaCompactSpace
  have df(i:I)(z:ℂ):DifferentiableAt ℝ (F i) z:=by
    let u:=(b i)⁻¹ • z
    have h:u∈ball (0:ℂ) (‖u‖+1):=mem_ball_zero_iff.mpr (by linarith)
    have dom:=framed_exp_domain_of_compact_distance_ball g (p i) (all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s (p i) (by positivity:0≤‖u‖+1)) h
    have sm:=((coordinateToEuclidean.contMDiff.comp s.smooth).contMDiffAt.comp u (contMDiffAt_framedExpMap g (p i) dom)).contDiffAt
    have first:DifferentiableAt ℝ (X ∘ framedExpMap g (p i)) u:=sm.differentiableAt (by simp)
    have lin:DifferentiableAt ℝ (fun w:ℂ=>(b i)⁻¹ • w) z:=by fun_prop
    exact (((first.comp z lin).sub_const (X (p i))).const_smul (b i))
  have bounds(R:ℝ)(rp:0<R):∀ᶠ i in (l:Filter I),F i 0=0 ∧ ∀z∈ball (0:ℂ) R,∀w∈ball (0:ℂ) R,dist (F i z) (F i w)≤Real.exp (2*R)*dist z w:=
    (curv R rp).mono (fun i h=>the_physical_exponential_in_curvature_units_is_uniformly_lipschitz_on_every_fixed_disk_with_bounded_spatial_curvature s (p i) (bp i) rp h)
  obtain ⟨f,limit⟩:=locally_uniform_limit_of_eventual_C1_bounds l F (by
    intro R rp
    let k:=Real.exp (2*R)
    refine ⟨k*(R+1),by dsimp [k];positivity,?_⟩
    filter_upwards [bounds R rp] with i data
    intro z inz
    have u:dist (F i z) (F i 0)≤k*dist z 0:=data.2 z inz 0 (mem_ball_self rp)
    rw [data.1,dist_zero_right,dist_zero_right] at u
    have dh:‖fderiv ℝ (F i) z‖≤k:=norm_fderiv_le_of_lip' ℝ (Real.exp_pos _).le (by
      filter_upwards [isOpen_ball.mem_nhds inz] with w hw
      simpa only [dist_eq_norm] using data.2 w hw z inz)
    exact ⟨u.trans (mul_le_mul_of_nonneg_left (by linarith only [mem_ball_zero_iff.mp inz]) (Real.exp_pos _).le),df i z,dh.trans (le_mul_of_one_le_right (Real.exp_pos _).le (by linarith))⟩)
  have cv(z:ℂ):Tendsto (fun i=>F i z) (l:Filter I) (𝓝 (f z)):=(limit.tendstoLocallyUniformlyOn (s:=(univ:Set ℂ))).tendsto_at (mem_univ z)
  have origin:f 0=0:=tendsto_nhds_unique (cv 0) (tendsto_const_nhds.congr' ((bounds 1 zero_lt_one).mono (fun _ h=>h.1.symm)))
  have lips(R:ℝ)(rp:0<R)(z:ℂ)(iz:z∈ball (0:ℂ) R)(w:ℂ)(iw:w∈ball (0:ℂ) R):dist (f z) (f w)≤Real.exp (2*R)*dist z w:=
    le_of_tendsto ((cv z).dist (cv w)) ((bounds R rp).mono fun _ h=>h.2 z iz w iw)
  refine ⟨f,limit,origin,?_,lips⟩
  apply continuous_iff_continuousAt.mpr
  intro z
  let R:=‖z‖+1
  have rp:0<R:=by dsimp [R];positivity
  have h:LipschitzOnWith ⟨Real.exp (2*R),(Real.exp_pos _).le⟩ f (ball 0 R):=LipschitzOnWith.of_dist_le_mul (lips R rp)
  exact h.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by dsimp [R];linarith):z∈ball (0:ℂ) R))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.locally_uniform_limits_on_the_entire_plane_of_the_true_physical_exponential_maps_of_locally_curvature_controlled_blowups
