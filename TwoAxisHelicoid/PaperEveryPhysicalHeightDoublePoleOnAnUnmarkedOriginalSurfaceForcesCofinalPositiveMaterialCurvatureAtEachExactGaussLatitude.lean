import TwoAxisHelicoid.PaperAHeightDoublePoleOnAnyFilledUnmarkedOriginalSurfaceForcesPersistentlyPositiveCurvatureOnEveryExactStrictGaussLatitude
import TwoAxisHelicoid.ImmersedParameterCurvatureScale
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology
open scoped Topology Manifold ContDiff RealInnerProductSpace

theorem each_exact_strict_gauss_latitude_of_an_original_surface_with_a_filled_height_double_pole_has_distant_material_points_of_persistently_positive_physical_curvature
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S):
    letI:=S
    ∀E:PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    let Y:=(fun q:M=>WithLp.ofLp (q:E3)) ∘ E.coord.symm
    MeromorphicAt (fun z=>immersionComplexCoefficient Y z 2) 0 →
    meromorphicOrderAt (fun z=>immersionComplexCoefficient Y z 2) 0=((-2:ℤ):WithTop ℤ) →
    ∀ν∈Ioo (-1:ℝ) 1,∃c>0,∀R:ℝ,∃p:s.carrier,
      R≤‖coordinateToEuclidean (s.position p)‖ ∧ (N (coordinateToEuclidean (s.position p))) 2=ν ∧
      c<surfaceCurvatureScale s.position p:=by
  let _:=S
  let _:=hS.1
  intro E hE Y hm ho ν hv
  have raw:IsEmbeddedMinimalPuncturedTorus M:=⟨s,hs⟩
  let X:=coordinateToEuclidean ∘ s.position
  let emb:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j:s.carrier≃ₜM:=emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  have fj(x:M):s.position (j.symm x)=WithLp.ofLp (x:E3):=congrArg WithLp.ofLp (congrArg Subtype.val (j.apply_symm_apply x))
  let m:=j.symm ∘ E.coord.symm
  have eq:s.position ∘ m=Y:=funext (fun z=>fj (E.coord.symm z))
  have px(z:ℂ):X (m z)=(E.coord.symm z:E3):=congrArg coordinateToEuclidean (fj (E.coord.symm z))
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
  obtain ⟨b,bp,frequent⟩:=a_true_height_double_pole_on_any_unmarked_original_filled_end_forces_a_positive_curvature_lower_bound_at_cofinal_points_of_each_prescribed_gauss_latitude raw normal hS E hE hm ho ν hv
  refine ⟨Real.sqrt b,Real.sqrt_pos.mpr bp,?_⟩
  intro R
  obtain ⟨z,⟨lat,big⟩,hz,rad⟩:=(frequent.and_eventually ((show ∀ᶠ z in 𝓝[≠](0:ℂ),z∈E.coord.target from target).and (far.eventually_ge_atTop R))).exists
  refine ⟨m z,rad,by change (N (X (m z))) 2=ν; rwa [px],?_⟩
  have cm:ContinuousOn m E.coord.target:=j.symm.continuous.comp_continuousOn E.coord.symm.continuousOn
  have same:=continuous_minimal_parameter_curvature_scale s.regular_charts s.minimal E.coord.open_target hz
    (cm.continuousAt (E.coord.open_target.mem_nhds hz)) (fun w hw=>eq ▸ rs w hw)
  rw [eq] at same
  have q:=he z hz
  have ⟨a,d⟩ := (conformalCoordinateDerivatives_iff_dot ((rs z hz).1.differentiableAt (by norm_num))).mp q.2.1
  have mean:coordinateMeanCurvature Y z=0:=conformal_harmonic_coordinate_mean_curvature_zero (spatial_harmonic_of_coordinates q.1) rfl a.symm d
  have neg:=regular_minimal_chart_gaussian_nonpositive rs hz mean
  rw [abs_of_nonpos neg] at big
  rw [←same]
  exact Real.sqrt_lt_sqrt bp.le big

theorem a_global_quadratic_curvature_bound_on_an_unmarked_original_surface_excludes_any_physical_height_double_pole_in_its_filled_end
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S){C:ℝ}
    (quad:∀p:s.carrier,‖coordinateToEuclidean (s.position p)‖*surfaceCurvatureScale s.position p≤C):
    letI:=S
    ∀E:PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    let Y:=(fun q:M=>WithLp.ofLp (q:E3)) ∘ E.coord.symm
    ¬(MeromorphicAt (fun z=>immersionComplexCoefficient Y z 2) 0 ∧
    meromorphicOrderAt (fun z=>immersionComplexCoefficient Y z 2) 0=((-2:ℤ):WithTop ℤ)):=by
  let _:=S
  intro E hE Y ⟨hm,ho⟩
  obtain ⟨c,cp,large⟩:=each_exact_strict_gauss_latitude_of_an_original_surface_with_a_filled_height_double_pole_has_distant_material_points_of_persistently_positive_physical_curvature s hs normal hS E hE hm ho 0 (by constructor <;> norm_num)
  let R:=(|C|+1)/c
  have rp:0<R:=div_pos (by positivity) cp
  obtain ⟨p,far,_,high⟩:=large R
  have big:|C|+1<‖coordinateToEuclidean (s.position p)‖*surfaceCurvatureScale s.position p:=calc
    _=R*c:=(div_mul_cancel₀ _ cp.ne').symm
    _<R*surfaceCurvatureScale s.position p:=mul_lt_mul_of_pos_left high rp
    _≤_:=mul_le_mul_of_nonneg_right far (surfaceCurvatureScale_nonnegative _ _)
  linarith only [big,quad p,le_abs_self C]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_exact_strict_gauss_latitude_of_an_original_surface_with_a_filled_height_double_pole_has_distant_material_points_of_persistently_positive_physical_curvature
#print axioms TwoAxisHelicoid.Paper.a_global_quadratic_curvature_bound_on_an_unmarked_original_surface_excludes_any_physical_height_double_pole_in_its_filled_end
