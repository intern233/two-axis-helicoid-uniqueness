import TwoAxisHelicoid.PaperPhysicalAxialTurnPreservesConnectedSections
import TwoAxisHelicoid.PaperAxisGapLeafSamplesHaveFixedSignedEndpoint
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Topology Manifold ContDiff RealInnerProductSpace
/-- Every regular point of the true axis has an actual invariant leaf,
a full open interval of the material axis on it, and one sheet at
every point of the leaf. It also has an invariant physical level
component through the axial point. -/
theorem raw_axial_gap_point_has_invariant_single_leaf_and_axis_interval
    (s:PaperSurface) (horizontal:∀ t:ℝ, (![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀ t:ℝ, (![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
    {N:s.carrier→E3}(nc:Continuous N)(un:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(axis:m=e1 ∨ m=e3)(fp:IsFlatBlowdownPlane A m 0)
    (conf:∀z∈S,z=inner ℝ z m • m ∧ IsFlatBlowdownPlane A m (inner ℝ z m))
    {t:ℝ}(gap:t • m∉S):
    let x:=t • m
    let D:=A.leaf x
    let H:=trueMaterialAxisHalfTurn m
    x∈L\S ∧ H '' D=D ∧ (∀y∈D,¬HasDoubleNormalSheets s N a l S L y) ∧
    (∀ᶠ u in 𝓝 t,u • m∈D) ∧
    H '' connectedComponentIn {y:E3|y∈D ∧ inner ℝ y m=inner ℝ x m} x=
      connectedComponentIn {y:E3|y∈D ∧ inner ℝ y m=inner ℝ x m} x:=by
  intro x D H
  obtain ⟨l1,l3,lX,lZ,_,sX,sZ,_⟩:=paper_two_axis_blowdown_symmetry s horizontal vertical a A.positive blowup regular hits outside
  have ray(q:ℝ):q • m∈L:=by
    rcases axis with rfl|rfl
    · apply l1
      refine ⟨q,?_⟩
      apply PiLp.ext;intro k;fin_cases k <;> simp [e1,coordinateToEuclidean]
    · apply l3
      refine ⟨q,?_⟩
      apply PiLp.ext;intro k;fin_cases k <;> simp [e3,coordinateToEuclidean]
  have hx:x∈L\S:=⟨ray t,gap⟩
  obtain ⟨_,_,leafX,leafZ⟩:=two_axis_blowdown_halfTurn_equivariance s horizontal vertical A lX lZ sX sZ
  have fixed:H x=x:=by
    change H (t • m)=_
    rw [map_smul,(true_axis_half_turn_acts_on_positions_and_conormal_cross_products axis).1]
  have moves:H '' D=A.leaf (H x):=by
    classical
    rcases axis with rfl|rfl
    · simpa [H,D,trueMaterialAxisHalfTurn] using leafX x
    · have separate:e3≠e1:=by intro eq;have bad:=congrArg (fun z:E3=>z 0) eq;norm_num [e1,e3] at bad
      simpa [H,D,trueMaterialAxisHalfTurn,separate] using leafZ x
  have invariant:H '' D=D:=moves.trans (congrArg A.leaf fixed)
  have hh(q:ℝ):inner ℝ (q • m) m=q:=by rw [real_inner_smul_left,real_inner_self_eq_norm_sq,fp.1];ring
  have singles:=raw_leaf_at_a_gap_height_cannot_reach_any_singular_height s horizontal vertical finer shrinks A blowup regular hits outside
    nc un orth axis fp conf hx.1 (by simpa only [x,hh] using gap)
  have ct:Continuous (fun q:ℝ=>q • m):=continuous_id.smul continuous_const
  have near:∀ᶠ q in 𝓝 t,q • m∉S:=ct.continuousAt (A.closedS.isOpen_compl.mem_nhds gap)
  obtain ⟨δ,dp,small⟩:=Metric.mem_nhds_iff.mp near
  let K:=(fun q:ℝ=>q • m) '' ball t δ
  have ck:IsPreconnected K:=(isConnected_ball (x:=t) dp).isPreconnected.image _ ct.continuousOn
  have sub:K⊆{y:E3|y∈L ∧ inner ℝ y m • m∉S}:=by
    rintro _ ⟨q,hq,rfl⟩
    exact ⟨ray _,(hh q).symm ▸ small hq⟩
  have together:=(raw_entire_gap_single_sheet_with_one_leaf_on_each_connected_subset s horizontal vertical finer shrinks A
    blowup regular hits outside nc un orth axis fp conf).2 K ck sub x (mem_image_of_mem _ (mem_ball_self dp))
  exact ⟨hx,invariant,fun y hy=>(singles y hy).2,Filter.eventually_of_mem (ball_mem_nhds t dp)
    (fun q hq=>together _ (mem_image_of_mem _ hq)),true_axial_half_turn_preserves_connected_height_section axis invariant (A.mem_leaf_self x)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_axial_gap_point_has_invariant_single_leaf_and_axis_interval
