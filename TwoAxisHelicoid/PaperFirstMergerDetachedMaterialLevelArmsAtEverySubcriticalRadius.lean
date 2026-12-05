import TwoAxisHelicoid.PaperEveryDetachedCompactRegionHasConnectedLevelExits
import TwoAxisHelicoid.PaperFirstMergerBlowdownCarriesTrueNormalizedMarks
import TwoAxisHelicoid.PaperRawEveryBlowdownHeightComponent
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace

/-- At every radius up to first reconnection, the detached seed has a
connected material level set reaching that sphere in each prescribed
direction. The complete set stays outside the open genus component. -/
theorem PhysicalFirstMergerSequence.exact_seed_component_level_arms
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:PhysicalFirstMergerSequence s core a){b:ℝ}(bp:0<b)(b1:b≤1):
    let Y:=fun (i:ℕ)(q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∀ᶠ i in atTop,∀F:HelicoidSpatialFrame,∃Q:Set s.carrier,IsPreconnected Q ∧ D.point i∈Q ∧
      (∀q∈Q,‖Y i q‖≤b ∧ q∉connectedComponentIn ((Y i) ⁻¹' ball 0 b) core ∧ q∈closure (connectedComponentIn ((Y i) ⁻¹' ball 0 b) (D.point i)) ∧
        blowdownFrameLinearHeight F (Y i q)=blowdownFrameLinearHeight F (Y i (D.point i))) ∧ ∃q∈Q,‖Y i q‖=b:=by
  intro Y
  let X:=coordinateToEuclidean ∘ s.position
  have pr:IsProperMap X:=(surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isProperMap
  let _ : LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  obtain ⟨C,cc,exit⟩:=every_original_compact_region_off_one_fixed_core_has_connected_level_exits s
  obtain ⟨B,_,absorb⟩:=compact_set_eventually_in_distinguished_ball_component X pr.continuous core cc
  have shrink:Tendsto (fun i=>a i*B) atTop (𝓝 0):=by simpa only [zero_mul] using D.shrinks.mul_const B
  filter_upwards [shrink.eventually_lt_const bp,D.collapsed.eventually (ball_mem_nhds 0 bp)] with i small root F
  let W:=(Y i) ⁻¹' ball 0 b
  let H:=connectedComponentIn W core
  let V:=connectedComponentIn W (D.point i)
  have proj:IsProperMap (Y i):=(Homeomorph.smulOfNeZero (a i) (D.positive i).ne').isProperMap.comp pr
  have inner:X ⁻¹' ball 0 B⊆W:=by
    intro q hq
    apply mem_ball_zero_iff.mpr
    change ‖a i • X q‖<b
    rw [norm_smul,Real.norm_of_nonneg (D.positive i).le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hq) (D.positive i)).trans small
  have allC:C⊆H:=(absorb B le_rfl).trans (connectedComponentIn_mono core inner)
  have detached:D.point i∉H:=fun h=>b1.not_gt ((D.exactOpen i b).mp h)
  have pin:D.point i∈V:=mem_connectedComponentIn root
  have vs:V⊆Hᶜ:=by
    intro w h h'
    have eq:V=H:=(connectedComponentIn_eq h).trans (connectedComponentIn_eq h').symm
    exact detached (eq ▸ pin)
  have kept:closure V⊆Hᶜ:=closure_minimal vs (isOpen_ball.preimage proj.continuous).connectedComponentIn.isClosed_compl
  have spatial:closure V ⊆ (Y i) ⁻¹' closedBall 0 b:=closure_minimal
    ((connectedComponentIn_subset W _).trans (preimage_mono ball_subset_closedBall)) (isClosed_closedBall.preimage proj.continuous)
  have ck:IsCompact (closure V):=(proj.isCompact_preimage (isCompact_closedBall _ _)).of_isClosed_subset isClosed_closure spatial
  let G:HelicoidSpatialFrame:=⟨F.linear,F.orthogonal,0⟩
  let h:=fun w:s.carrier=>G.homeo (s.position w) 2
  have iden(w:s.carrier):blowdownFrameLinearHeight F (Y i w)=a i*h w:=by
    change (F.linear (surfaceCartesianEquiv (a i • coordinateToEuclidean (s.position w)))) 2=a i*((0+F.linear (s.position w)) 2)
    simp only [map_smul,surfaceCartesian_toEuclidean,zero_add,Pi.smul_apply,smul_eq_mul]
  obtain ⟨v,fv,vk⟩:=exit G (closure V) ck (Set.disjoint_left.mpr (fun w hw cw=>kept hw (allC cw))) _ (subset_closure pin)
  let K:=(h ⁻¹' {h (D.point i)}) ∩ closure V
  let Q:=connectedComponentIn K (D.point i)
  have last:‖Y i v‖=b:=by
    have front:v∈frontier V:=frontier_closure_subset fv
    simpa only [dist_zero_right] using component_frontier_lies_on_level (proj.continuous.dist (continuous_const (y:=(0:E3)))) front
  refine ⟨Q,isPreconnected_connectedComponentIn,mem_connectedComponentIn ⟨rfl,subset_closure pin⟩,?_,⟨v,vk,last⟩⟩
  intro w hw
  obtain ⟨lev,cv⟩:=connectedComponentIn_subset K _ hw
  exact ⟨mem_closedBall_zero_iff.mp (spatial cv),kept cv,cv,by rw [iden,iden,show h w=h (D.point i) from lev]⟩
theorem PhysicalFirstMergerSequence.exact_detached_level_arms
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:PhysicalFirstMergerSequence s core a){b:ℝ}(bp:0<b)(b1:b≤1):
    let Y:=fun (i:ℕ)(q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∀ᶠ i in atTop,∀F:HelicoidSpatialFrame,∃Q:Set s.carrier,IsPreconnected Q ∧ D.point i∈Q ∧
      (∀q∈Q,‖Y i q‖≤b ∧ q∉connectedComponentIn ((Y i) ⁻¹' ball 0 b) core ∧
        blowdownFrameLinearHeight F (Y i q)=blowdownFrameLinearHeight F (Y i (D.point i))) ∧ ∃q∈Q,‖Y i q‖=b:=by
  intro Y
  filter_upwards [D.exact_seed_component_level_arms bp b1] with i row F
  obtain ⟨Q,con,root,near,last⟩:=row F
  exact ⟨Q,con,root,fun q h=>⟨(near q h).1,(near q h).2.1,(near q h).2.2.2⟩,last⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PhysicalFirstMergerSequence.exact_seed_component_level_arms
#print axioms TwoAxisHelicoid.Paper.PhysicalFirstMergerSequence.exact_detached_level_arms

