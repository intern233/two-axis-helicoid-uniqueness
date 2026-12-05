import TwoAxisHelicoid.PaperUnboundedPhysicalLevelComponentConcentrationExcludesAUniformlyBoundedOuterShell
import TwoAxisHelicoid.PaperIntrinsicLeafHeightOscillation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- A regular one-sheeted concentration of many distinct *whole*
proper, noncompact physical components forces the entire actual
connected limit leaf into one affine height plane. -/
theorem BlowdownRegularAtlas.a_regular_single_sheet_with_diverging_whole_level_multiplicity_has_an_entire_constant_height_leaf
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{L S:Set E3}{x:E3}
    (A:BlowdownRegularAtlas s a l S L)(finer:(l:Filter ℕ)≤atTop)(hx:x∈L\S)
    (N:s.carrier→E3)(nc:Continuous N)(unit:∀p,‖N p‖=1)
    (orth:∀q v,⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v),N q⟫_ℝ=0)
    (single:¬HasDoubleNormalSheets s N a l S L x)
    (regular:∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀y∈L,∀V∈𝓝 y,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀y∉L,∃V∈𝓝 y,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    (H:E3→L[ℝ]ℝ){Z:Type*}[TopologicalSpace Z](e:s.carrier≃ₜZ)(X:Z→E3)(c:ℝ)
    (posn:∀p,X (e p)=coordinateToEuclidean (s.position p)):
    let T:={p:Z|H (X p)=c}
    IsProperMap (fun p:T=>X p.val)→(∀p:T,¬IsCompact (connectedComponent p))→
    (∀U∈𝓝 x,Tendsto (fun i=>(connectedComponent '' {p:T|‖X p.val‖=(a i)⁻¹ ∧ a i • X p.val∈U}).ncard)
      (l:Filter ℕ) atTop)→∀y∈A.leaf x,H y=H x:=by
  intro T proper free many
  obtain ⟨Q,d,ρ,dp,dom,rp,inc,_,_,b,bp,chord⟩:=raw_no_double_sheets_isolates_one_compact_regular_plaque_with_chord_bound finer A hx regular hits outside N nc unit orth single
  let P:=H.comp coordinateToEuclidean
  have same:∀ᶠ w in 𝓝 (0:ℂ),P (Q.position w)=P (Q.position 0):=by
    by_contra non
    have low(w:ℂ)(hw:w∈closedBall 0 d):b*‖w‖≤dist (coordinateToEuclidean (Q.position w)) x:=by
      simpa only [Q.center,dist_zero_right] using chord w hw 0 (mem_closedBall_self dp.le)
    have shell:=Q.nonconstant_single_material_sheet_has_a_shell_with_uniformly_few_whole_level_components A.positive finer hx N nc unit orth single bp dp low P non e X (H ∘ X) c posn (fun p=>congrArg H (posn p))
    exact all_neighborhood_component_count_divergence_excludes_any_uniform_finite_shell (fun p:T=>X p.val) proper free (l:Filter ℕ) a A.positive x many shell
  have h0:(0:ℂ)∈ball 0 (1/4096:ℝ):=mem_ball_self (by norm_num)
  have an:AnalyticOnNhd ℝ (P ∘ Q.position) (ball 0 (1/4096:ℝ)):=fun z hz=>_root_.HarmonicAt.analyticAt ((Q.harmonic z hz).comp_CLM P)
  have all:=an.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v:=P (Q.position 0))) (convex_ball _ _).isPreconnected h0 same
  have plane(y:E3)(yl:y∈L)(near:y∈ball x ρ):H y=H x:=by
    obtain ⟨w,hw,eq⟩:=inc ⟨yl,near⟩
    exact (congrArg H eq.symm).trans ((all (closedBall_subset_ball dom hw)).trans (congrArg H Q.center))
  intro y yl
  by_contra diff
  let _:=A.intrinsicLeafTopology hx
  let p:IntrinsicBlowdownLeaf A x:=⟨x,A.mem_leaf_self x⟩
  have varies:∃u v:IntrinsicBlowdownLeaf A x,H u.position≠H v.position:=⟨⟨y,yl⟩,p,diff⟩
  apply A.intrinsic_leaf_height_no_local_max hx H varies p
  have near:∀ᶠ u:IntrinsicBlowdownLeaf A x in 𝓝 p,u.position∈ball x ρ:= (A.intrinsicLeaf_position_continuous hx).continuousAt (ball_mem_nhds x rp)
  filter_upwards [near] with u hu
  exact (plane _ (A.leaf_subset_regular hx u.mem_leaf).1 hu).le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.a_regular_single_sheet_with_diverging_whole_level_multiplicity_has_an_entire_constant_height_leaf
