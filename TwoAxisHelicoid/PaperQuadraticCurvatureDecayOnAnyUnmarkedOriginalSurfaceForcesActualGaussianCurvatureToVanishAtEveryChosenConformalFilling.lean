import TwoAxisHelicoid.PaperEveryStrictNormalLatitudeIsRealizedExactlyAndFailureOfTheLogarithmicDoublePoleForcesCurvatureBlowupOnEach
import TwoAxisHelicoid.ImmersedParameterCurvatureScale
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology
open scoped Topology Manifold ContDiff RealInnerProductSpace

theorem quadratic_curvature_decay_on_an_unmarked_original_surface_makes_the_physical_gaussian_curvature_tend_to_zero_in_every_genuine_puncture_coordinate
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S){C:ℝ}
    (quad:∀p:s.carrier,‖coordinateToEuclidean (s.position p)‖*surfaceCurvatureScale s.position p≤C):
    letI:=S
    ∀E:PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    let Y:=(fun q:M=>WithLp.ofLp (q:E3)) ∘ E.coord.symm
    Tendsto (fun z=>|chartGaussianCurvature Y z|) (𝓝[≠](0:ℂ)) (𝓝 0):=by
  let _:=S
  let _:=hS.1
  intro E hE Y
  have raw:IsEmbeddedMinimalPuncturedTorus M:=⟨s,hs⟩
  let X:=coordinateToEuclidean ∘ s.position
  let emb:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j:s.carrier≃ₜM:=emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  have fj(x:M):s.position (j.symm x)=WithLp.ofLp (x:E3):=congrArg WithLp.ofLp (congrArg Subtype.val (j.apply_symm_apply x))
  let m:=j.symm ∘ E.coord.symm
  have eq:s.position ∘ m=Y:=funext (fun z=>fj (E.coord.symm z))
  have proper:IsProperMap (X ∘ j.symm):=emb.isProperMap.comp j.symm.isProperMap
  have far:Tendsto (fun z=>‖X (m z)‖) (𝓝[≠] (0:ℂ)) atTop:=
    tendsto_norm_cocompact_atTop.comp (((isProperMap_iff_tendsto_cocompact.mp proper).2).comp E.from_zero)
  have target:E.coord.target∈𝓝[≠](0:ℂ):=by
    rw [E.target_eq]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ E.radius_pos)) self_mem_nhdsWithin
  let F:=fun q:M=>WithLp.ofLp (q:E3)
  have charts : ∀ d∈atlas ℂ M,HarmonicImmersionChart F d := by
    intro d hd w hw
    obtain ⟨reg,harm⟩ := paper_induced_atlas_harmonic raw hS normal.continuous normal.unit d hd
    exact ⟨fun i => (harm w hw).1.comp_CLM (ContinuousLinearMap.proj i),(harm w hw).2,(reg w hw).2⟩
  have he:=harmonic_immersion_chart_maximal charts hE
  have rs:RegularImmersionChart F E.coord:=by
    intro z hz
    have q:=he z hz
    exact ⟨(analyticAt_pi_iff.mpr (fun i=>_root_.HarmonicAt.analyticAt (q.1 i))).contDiffAt,q.2.2⟩
  have vanish:Tendsto (fun z=>surfaceCurvatureScale s.position (m z)) (𝓝[≠](0:ℂ)) (𝓝 0):=by
    apply squeeze_zero' (.of_forall (fun z=> surfaceCurvatureScale_nonnegative _ _)) _ (show Tendsto (fun z=>C/‖X (m z)‖) _ (𝓝 0) from tendsto_const_nhds.div_atTop far)
    filter_upwards [far.eventually_gt_atTop 0] with z pos
    apply (le_div_iff₀ pos).mpr
    rw [mul_comm]
    exact quad (m z)
  apply (show Tendsto (fun z=>(surfaceCurvatureScale s.position (m z))^2) _ (𝓝 0) by simpa only [zero_pow (by decide : (2:ℕ)≠0)] using vanish.pow 2).congr'
  filter_upwards [target] with z hz
  have cm:ContinuousOn m E.coord.target:=j.symm.continuous.comp_continuousOn E.coord.symm.continuousOn
  have same:=continuous_minimal_parameter_curvature_scale s.regular_charts s.minimal E.coord.open_target hz
    (cm.continuousAt (E.coord.open_target.mem_nhds hz)) (fun w hw=>eq ▸ rs w hw)
  rw [eq] at same
  have q:=he z hz
  have ⟨a,d⟩ := (conformalCoordinateDerivatives_iff_dot ((rs z hz).1.differentiableAt (by norm_num))).mp q.2.1
  have mean:coordinateMeanCurvature Y z=0:=conformal_harmonic_coordinate_mean_curvature_zero (spatial_harmonic_of_coordinates q.1) rfl a.symm d
  have neg:=regular_minimal_chart_gaussian_nonpositive rs hz mean
  rw [←same,abs_of_nonpos neg]
  exact Real.sq_sqrt (neg_nonneg.mpr neg)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.quadratic_curvature_decay_on_an_unmarked_original_surface_makes_the_physical_gaussian_curvature_tend_to_zero_in_every_genuine_puncture_coordinate
