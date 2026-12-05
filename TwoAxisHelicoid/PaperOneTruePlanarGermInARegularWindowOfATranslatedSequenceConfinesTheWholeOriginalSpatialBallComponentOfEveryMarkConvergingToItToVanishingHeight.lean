import TwoAxisHelicoid.PaperInOneTrueRegularWindowOfATranslatedPlaneOfFlatLimitGermsEveryOriginalMarkCloseEnoughToTheLevelSupportsAnExactUniformRadiusGraphWithArbitrarilySmallHeight
import TwoAxisHelicoid.PaperEveryContinuousMaterialSectionOfAPlanarProjectionOnAnOpenDomainIsAnOpenEmbeddingAndItsEntireImageIsATrueLocalHomeomorphismRegionForTheProjection
import TwoAxisHelicoid.PaperFlatGraphSealsMaterialComponent
import TwoAxisHelicoid.PaperEveryMaterialSequenceWhoseTranslatedSecondaryPositionsConvergeToARegularPointHasATrueCenteredLimitDiskThroughTheSameMarkedSequence

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

theorem a_true_flat_germ_at_a_regular_translated_mark_traps_its_entire_original_ball_component_at_vanishing_height_on_one_fixed_radius
    (s:PaperSurface)(q p:ℕ→s.carrier)(b:ℕ→ℝ)(l:Ultrafilter ℕ)(bp:∀i,0<b i)
    {n x:E3}{h R B:ℝ}(rp:0<R)(seed:HasCenteredOriginalFlatGerm s q b l n h x):
    let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
    let Z:=fun i=>coordinateToEuclidean ∘ Y i
    Tendsto (fun i=>Z i (p i)) (l:Filter ℕ) (𝓝 x) →
    (∀ᶠ i in (l:Filter ℕ),∀z:s.carrier,dist (Z i z) (Z i (p i))<R→surfaceCurvatureScale (Y i) z≤B) →
    ∃ρ>0,∀ε>0,∀ᶠ i in (l:Filter ℕ),∀z∈connectedComponentIn ((Z i) ⁻¹' ball (Z i (p i)) ρ) (p i),
      |inner ℝ n (Z i z)-h|<ε := by
  intro Y Z hit bound
  let _ :T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  have cv:Tendsto (fun i=>Y i (p i)) (l:Filter ℕ) (𝓝 (surfaceCartesianEquiv x)):=by
    simpa only [Z,Function.comp_def,surfaceCartesian_toEuclidean] using (surfaceCartesianEquiv.continuous.tendsto x).comp hit
  obtain ⟨δ,dp,dr,all⟩:=one_true_spatial_window_curvature_bound_on_every_original_material_sheet_yields_one_uniform_limit_patch_radius_and_bilipschitz_chord_constants_for_all_translated_marks
  obtain ⟨μ,mp,make⟩:=all R rp B
  obtain ⟨Q,rad,atX,_,data⟩:=make s l q p b cv (bound.mono fun i bd=>⟨bp i,bd⟩)
  have atx:coordinateToEuclidean (Q.position 0)=x:=atX ▸ surfaceEuclidean_toCartesian x
  have dQ:δ<Q.radius:=rad ▸ dr
  have planar:=Q.a_genuine_planar_germ_at_one_of_its_values_fills_the_whole_disk bp n h (mem_ball_self Q.positive) (atx ▸ seed)
  let T:=(innerSL ℝ n).comp coordinateToEuclidean
  have uniform:=(tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall (0:ℂ) δ)).mp
    ((T.uniformContinuous.comp_tendstoLocallyUniformlyOn Q.values).mono (closedBall_subset_ball dQ))
  let ρ:=μ⁻¹*(δ/8)
  have rho:0<ρ:=mul_pos (inv_pos.mpr mp) (by positivity)
  refine ⟨ρ,rho,?_⟩
  intro ε ep
  filter_upwards [data,Metric.tendstoUniformlyOn_iff.mp uniform ε ep] with i raw near
  have cont:ContinuousOn (Q.parameter i) (ball 0 δ):=by
    apply (centeredCurvatureDilation_closedEmbedding s.closedEmbedding (q i) (bp i)).isEmbedding.continuousOn_iff.mpr
    exact fun u hu=>(Q.differentiable i u (ball_subset_ball dQ.le hu)).continuousAt.continuousWithinAt
  let f:ball (0:ℂ) δ→s.carrier:=fun u=>Q.parameter i u
  have op:IsOpen (Q.parameter i '' ball (0:ℂ) δ):=by
    have inj:Injective f:=fun u v eq=>Subtype.ext (raw.2.1 (ball_subset_ball dQ.le u.property) (ball_subset_ball dQ.le v.property) eq)
    have oe:=a_continuous_injective_map_from_any_open_plane_domain_into_any_complex_charted_surface_is_an_open_embedding isOpen_ball f (continuousOn_iff_continuous_domRestrict.mp cont) inj
    have eq:range f=Q.parameter i '' ball (0:ℂ) δ:=by
      ext y
      constructor
      · rintro ⟨u,rfl⟩;exact ⟨u,u.property,rfl⟩
      · rintro ⟨u,hu,rfl⟩;exact ⟨⟨u,hu⟩,rfl⟩
    exact eq ▸ oe.isOpen_range
  let W: Set s.carrier:=(Z i) ⁻¹' ball (Z i (p i)) ρ
  have trap:connectedComponentIn W (p i)⊆Q.parameter i '' ball (0:ℂ) δ:=by
    apply material_parameter_disk_traps_component (Q.parameter i) (half_lt_self dp) cont op (W:=W) _ (show p i∈W from mem_ball_self rho) ⟨0,mem_ball_self dp,raw.1⟩
    intro u hu small
    have lower:=(raw.2.2 u (ball_subset_closedBall hu) 0 (mem_closedBall_self dp.le)).1
    rw [raw.1,dist_zero_right] at lower
    have close:dist (Z i (Q.parameter i u)) (Z i (p i))<ρ:=small
    have sub:μ⁻¹*(‖u‖/4)<μ⁻¹*(δ/8):=lower.trans_lt close
    linarith only [(mul_lt_mul_iff_right₀ (inv_pos.mpr mp)).mp sub]
  intro z hz
  obtain ⟨u,hu,rfl⟩:=trap hz
  have close:=near u (ball_subset_closedBall hu)
  change dist (inner ℝ n (coordinateToEuclidean (Q.position u))) (inner ℝ n (Z i (Q.parameter i u)))<ε at close
  rw [planar u (ball_subset_ball dQ.le hu),dist_comm,Real.dist_eq] at close
  exact close

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_true_flat_germ_at_a_regular_translated_mark_traps_its_entire_original_ball_component_at_vanishing_height_on_one_fixed_radius
