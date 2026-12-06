import TwoAxisHelicoid.PaperWheneverTheTrueVerticalHeightOnAConformallyFilledUnmarkedOriginalSurfaceHasAPoleItsAbsoluteHeightGrowsAtLeastLinearlyAtEveryMaterialPointInEachClosedStrictGaussNormBand
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology
open scoped Topology RealInnerProductSpace Manifold ContDiff

theorem on_a_true_conformally_filled_end_with_a_physical_height_pole_the_absolute_vertical_height_escapes_each_compact_interval_on_every_strict_positive_gauss_logarithm_level
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S):
    letI:=S
    ∀E:PuncturedComplexEnd M,E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    let Y:=(fun x:M=>WithLp.ofLp (x:E3)) ∘ E.coord.symm
    ∀H J:ℂ→ℂ,MeromorphicAt H 0 → meromorphicOrderAt H 0<0 →
    (∀ᶠ z in 𝓝[≠](0:ℂ),(H z).re=Y z 2) →
    (∀ᶠ z in 𝓝[≠](0:ℂ),immersionGaussMap Y z=exp (J z)) →
    ∀c>0,∀A:ℝ,∀ᶠ z in 𝓝[≠](0:ℂ),(J z).re=c → A < |(H z).re|:=by
  let _:=S
  let _:=hS.1
  intro E he Y H J mer neg measure eqg c cp A
  obtain ⟨ν,strict,lat⟩:=a_fixed_strictly_positive_logarithmic_gauss_modulus_selects_one_signed_physical_normal_latitude_strictly_between_the_true_poles c cp
  obtain ⟨δ,dp,R,_,bound⟩:=on_every_actual_end_where_a_complex_vertical_height_has_a_pole_its_absolute_real_height_grows_linearly_on_each_prescribed_strict_gauss_latitude raw normal E H mer neg measure ν strict
  obtain ⟨target,_,_,_,_⟩:=raw_annular_horizontal_chart_data raw normal hS E he
  obtain ⟨s,hs⟩:=raw
  have cm:IsClosed M:=hs ▸ (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isClosed_range
  have far:Tendsto (fun z=>‖(E.coord.symm z:E3)‖) (𝓝[≠](0:ℂ)) atTop:=
    tendsto_norm_cocompact_atTop.comp ((isProperMap_iff_tendsto_cocompact.mp cm.isClosedEmbedding_subtypeVal.isProperMap).2.comp E.from_zero)
  filter_upwards [measure,eqg,target,far.eventually_gt_atTop (max R (A/δ))] with z hz gz t zfar same
  have actual:stereoGauss (N (E.coord.symm z:E3))=immersionGaussMap Y z:=(paper_maximal_chart_weierstrass ⟨s,hs⟩ hS normal.continuous normal.unit E.coord he z t).2
  have selected:=lat (N (E.coord.symm z:E3)) (normal.unit _ (E.coord.symm z).property) (by rw [actual,gz,norm_exp,Real.log_exp,same])
  have v:=bound (E.coord.symm z) ((le_max_left ..).trans zfar.le) selected
  rw [hz]
  exact ((div_lt_iff₀ dp).mp ((le_max_right ..).trans_lt zfar)).trans_le (by rwa [mul_comm] at v)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_a_true_conformally_filled_end_with_a_physical_height_pole_the_absolute_vertical_height_escapes_each_compact_interval_on_every_strict_positive_gauss_logarithm_level
