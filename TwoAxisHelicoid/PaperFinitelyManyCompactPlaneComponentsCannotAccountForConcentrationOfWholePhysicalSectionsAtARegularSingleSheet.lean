import TwoAxisHelicoid.PaperEveryRegularSingleSheetOfWholePhysicalComponentConcentrationHasAnEntireAffineHeightLeaf
import TwoAxisHelicoid.PaperEveryNonfillableEndConcentratesWholePhysicalPlaneComponentsOnEveryPrescribedSpatialEquatorAtEveryScale
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- Compact whole components may fail to reach the outer shell. A finite
collection of them cannot absorb divergent incoming component counts. -/
theorem diverging_whole_plane_component_counts_with_finitely_many_compact_components_exclude_a_uniform_outer_shell
    {T:Type*}[TopologicalSpace T](X:T→E3)(pr:IsProperMap X)
    (finite:{C:Set T|C∈range connectedComponent ∧ IsCompact C}.Finite)
    {ι:Type*}(l:Filter ι)[l.NeBot](a:ι→ℝ)(ap:∀i,0<a i)(x:E3)
    (many:∀U∈𝓝 x,Tendsto (fun i=>(connectedComponent '' {p:T|‖X p‖=(a i)⁻¹ ∧ a i • X p∈U}).ncard) l atTop):
    ¬∃r:ℝ,0<r ∧ ∃n:ℕ,∀ᶠ i in l,
      let seen:=connectedComponent '' {p:T|dist (a i • X p) x=r};seen.Finite ∧ seen.ncard≤n:=by
  classical
  rintro ⟨r,rp,n,bound⟩
  let K:={C:Set T|C∈range connectedComponent ∧ IsCompact C}
  obtain ⟨i,small,large⟩:=(bound.and ((many _ (ball_mem_nhds x rp)).eventually_gt_atTop (n+K.ncard))).exists
  let Y(p:T):=a i • X p
  let seen:=connectedComponent '' {p:T|dist (Y p) x=r}
  have py:IsProperMap Y:=(Homeomorph.smulOfNeZero (a i) (ap i).ne').isProperMap.comp pr
  let f(p:T):=dist (Y p) x
  have cf:Continuous f:=py.continuous.dist continuous_const
  have sub:(connectedComponent '' {p:T|‖X p‖=(a i)⁻¹ ∧ a i • X p∈ball x r})⊆seen∪K:=by
    rintro _ ⟨p,⟨_,near⟩,rfl⟩
    by_cases cp:IsCompact (connectedComponent p)
    · exact Or.inr ⟨mem_range_self _,cp⟩
    left
    obtain ⟨q,qc,far⟩:∃q∈connectedComponent p,r<f q:=by
      by_contra! bounded
      exact cp ((py.isCompact_preimage (isCompact_closedBall x r)).of_isClosed_subset isClosed_connectedComponent
        (fun z hz=>mem_closedBall.mpr (bounded z hz)))
    obtain ⟨v,vc,hit⟩:=isPreconnected_connectedComponent.intermediate_value (mem_connectedComponent (x:=p)) qc cf.continuousOn
      (show r∈Icc (f p) (f q) from ⟨(mem_ball.mp near).le,far.le⟩)
    exact ⟨v,hit,(connectedComponent_eq vc).symm⟩
  exact large.not_ge ((ncard_le_ncard sub (small.1.union finite)).trans
    (ncard_union_le _ _ |>.trans (Nat.add_le_add_right small.2 _)))

/-- Finitely many compact components in the original affine plane are allowed. At a regular single sheet, unbounded whole-component counts still force the entire leaf into the contact plane. -/
theorem BlowdownRegularAtlas.a_regular_single_sheet_with_diverging_whole_level_multiplicity_and_finitely_many_compact_components_has_an_entire_constant_height_leaf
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
    IsProperMap (fun p:T=>X p.val)→({C:Set T|C∈range connectedComponent ∧ IsCompact C}.Finite)→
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
    exact diverging_whole_plane_component_counts_with_finitely_many_compact_components_exclude_a_uniform_outer_shell (fun p:T=>X p.val) proper free (l:Filter ℕ) a A.positive x many shell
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
#print axioms TwoAxisHelicoid.Paper.diverging_whole_plane_component_counts_with_finitely_many_compact_components_exclude_a_uniform_outer_shell
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.a_regular_single_sheet_with_diverging_whole_level_multiplicity_and_finitely_many_compact_components_has_an_entire_constant_height_leaf

