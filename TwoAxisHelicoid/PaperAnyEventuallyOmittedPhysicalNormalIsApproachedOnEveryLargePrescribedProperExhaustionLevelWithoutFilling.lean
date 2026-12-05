import TwoAxisHelicoid.PaperAnUnattainedUpperBoundWithTheLocalMaximumPrincipleMustBeApproachedOnEveryHighLevelOfAProperExhaustion
import TwoAxisHelicoid.PaperThePhysicalNormalHeightHasTheTrueLocalMaximumPrincipleBelowItsNorthPoleOnEveryUnmarkedOriginalSurface
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Function Filter Metric Topology
open scoped Topology Manifold ContDiff RealInnerProductSpace

private theorem an_omitted_north_normal_is_approached_on_all_large_proper_levels
    {M:Set E3} (raw:IsEmbeddedMinimalPuncturedTorus M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S) (r:M→ℝ) (pr:IsProperMap r) (esc:Tendsto r (cocompact M) atTop)
    (missing:∀ᶠ p:M in cocompact M,N (p:E3)≠e3):
    ∀ c<1,∀ᶠ R:ℝ in atTop,∃p:M,r p=R ∧ c<(N (p:E3)) 2 := by
  obtain ⟨s,hs⟩:=raw
  let emb:=surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j:s.carrier≃ₜM:=emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  let top:=j.symm.trans s.topologicalType
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace M:=top.symm.pathConnectedSpace
  let _ := punctured_complex_curve_noncompact (0:PeriodTorus s.modelTorus)
  let _ : NoncompactSpace M := ⟨fun h => noncompact_univ (PuncturedPeriodTorus s.modelTorus) (by
    simpa only [image_univ,top.surjective.range_eq] using h.image top.continuous)⟩
  have nc:Continuous (fun q:M=>N (q:E3)):=continuousOn_iff_continuous_domRestrict.mp normal.continuous
  apply a_cofinal_unattained_supremum_with_the_maximum_principle_is_approached_on_every_large_exhaustion_level r pr esc
    (fun q:M=>(N (q:E3)) 2) ((_root_.PiLp.continuous_apply 2 _ 2).comp nc)
  · intro p
    have bound:=PiLp.norm_apply_le (N (p:E3)) 2
    rw [normal.unit _ p.property,Real.norm_eq_abs] at bound
    exact (le_abs_self _).trans bound
  · exact every_unmarked_original_punctured_torus_approaches_the_positive_vertical_normal_at_infinity ⟨s,hs⟩ normal hS
  · exact the_vertical_component_of_the_true_original_normal_has_the_local_maximum_plateau_property_below_one ⟨s,hs⟩ normal hS
  · exact missing.mono fun p h e=>h ((unit_normal_north_iff (normal.unit _ p.property)).mp e)

/-- If just the point n of the normal sphere is omitted outside a compact
set, every sufficiently high level of any fixed proper exhaustion contains
a material point whose actual oriented normal belongs to the prescribed
cap about n. Arbitrarily sparse sequences of levels are thereby permitted. -/
theorem any_eventually_omitted_true_normal_is_approached_on_every_sufficiently_high_prescribed_proper_exhaustion_level
    {M:Set E3} (raw:IsEmbeddedMinimalPuncturedTorus M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S) (r:M→ℝ) (pr:IsProperMap r) (esc:Tendsto r (cocompact M) atTop)
    (n:E3) (unit:‖n‖=1) (omission:∀ᶠ p:M in cocompact M,N (p:E3)≠n):
    ∀ ε>0, ∀ᶠ R:ℝ in atTop,∃p:M,r p=R ∧ dist (N (p:E3)) n<ε := by
  let _:=S
  let _:=hS.1
  intro ε ep
  obtain ⟨Q,proper,align⟩:=paper_proper_rotation_with_prescribed_physical_height_axis n unit
  obtain ⟨rawP,normalP,T,hT,_⟩:=a_proper_rotation_transports_an_unmarked_original_induced_atlas_and_normal_without_any_end_hypothesis raw normal hS Q proper
  let _:=T
  let _:=hT.1
  let j:M≃ₜ(Q '' M):=Q.toHomeomorph.image M
  let N':=fun y:E3=>Q (N (Q.symm y))
  let r':=r ∘ j.symm
  have mp:=j.symm.isClosedEmbedding.tendsto_cocompact
  have miss:∀ᶠ q:Q '' M in cocompact _,N' q≠e3 := by
    filter_upwards [mp.eventually omission] with q h
    intro eq
    apply h
    change Q (N (j.symm q:E3))=e3 at eq
    rw [←align,←eq,Q.symm_apply_apply]
  have levels:=an_omitted_north_normal_is_approached_on_all_large_proper_levels rawP normalP hT r' (pr.comp j.symm.isProperMap) (esc.comp mp)
    miss (1-ε^2/2) (by nlinarith [sq_pos_of_pos ep])
  filter_upwards [levels] with R data
  obtain ⟨p,level,high⟩:=data
  refine ⟨j.symm p,level,?_⟩
  let F:=N (j.symm p:E3)
  change 1-ε^2/2<(Q F) 2 at high
  have ip:(Q F) 2=inner ℝ F n:=by rw [←align,←Q.inner_map_map,Q.apply_symm_apply,inner_e3]
  rw [ip] at high
  change dist F n<ε
  rw [dist_eq_norm]
  have eq:=norm_sub_sq_real F n
  rw [show ‖F‖=1 from normal.unit _ (j.symm p).property,unit] at eq
  nlinarith [norm_nonneg (F-n)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_eventually_omitted_true_normal_is_approached_on_every_sufficiently_high_prescribed_proper_exhaustion_level
