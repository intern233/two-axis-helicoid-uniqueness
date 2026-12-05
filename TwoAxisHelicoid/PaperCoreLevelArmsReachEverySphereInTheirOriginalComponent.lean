import TwoAxisHelicoid.PaperEveryDetachedCompactRegionHasConnectedLevelExits
import TwoAxisHelicoid.PaperFirstMergerDetachedMaterialLevelArmsAtEverySubcriticalRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology RealInnerProductSpace

/-- In every chosen direction, a fixed unscaled point on a noncompact
level belongs eventually to the genus component. Its connected portion
in the closure of that same component reaches the prescribed sphere. -/
theorem actual_core_level_arms_at_every_radius (s:PaperSurface)(core:s.carrier)
    {a:ℕ→ℝ}(ap:∀i,0<a i)(shr:Tendsto a atTop (𝓝 0))(F:HelicoidSpatialFrame){b:ℝ}(bp:0<b):
    let Y:=fun (i:ℕ)(q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∃p:s.carrier,∀ᶠ i in atTop,∃Q:Set s.carrier,IsPreconnected Q ∧ p∈Q ∧
      (∀v∈Q,‖Y i v‖≤b ∧ v∈closure (connectedComponentIn ((Y i) ⁻¹' ball 0 b) core) ∧
         blowdownFrameLinearHeight F (Y i v)=blowdownFrameLinearHeight F (Y i p)) ∧ ∃v∈Q,‖Y i v‖=b:=by
  intro Y
  let X:=coordinateToEuclidean ∘ s.position
  have pr:IsProperMap X:=(surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isProperMap
  let _ : LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let _ : TopologicalSpace.MetrizableSpace s.carrier:=s.closedEmbedding.isEmbedding.metrizableSpace
  let _ : MetricSpace s.carrier:=TopologicalSpace.metrizableSpaceMetric s.carrier
  let G:HelicoidSpatialFrame:=⟨F.linear,F.orthogonal,0⟩
  let h:=fun q:s.carrier=>G.homeo (s.position q) 2
  have hc:Continuous h:=(continuous_apply 2).comp (G.homeo.continuous.comp s.closedEmbedding.continuous)
  let S:=h ⁻¹' {0}
  obtain ⟨p,noncompact⟩:=s.every_plane_has_noncompact_height_component G 0
  change ¬ IsCompact (connectedComponent (p:S)) at noncompact
  refine ⟨p,?_⟩
  obtain ⟨B,_,absorb⟩:=compact_set_eventually_in_distinguished_ball_component X pr.continuous core (isCompact_singleton (x:=(p:s.carrier)))
  have shrink:Tendsto (fun i=>a i*B) atTop (𝓝 0):=by simpa only [zero_mul] using shr.mul_const B
  filter_upwards [shrink.eventually_lt_const bp] with i small
  let W:=(Y i) ⁻¹' ball 0 b
  let V:=connectedComponentIn W core
  have proj:IsProperMap (Y i):=(Homeomorph.smulOfNeZero (a i) (ap i).ne').isProperMap.comp pr
  have subset:X ⁻¹' ball 0 B⊆W:=by
    intro w hw
    apply mem_ball_zero_iff.mpr
    change ‖a i • X w‖<b
    rw [norm_smul,Real.norm_of_nonneg (ap i).le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hw) (ap i)).trans small
  have pin:(p:s.carrier)∈V:=connectedComponentIn_mono core subset (absorb B le_rfl (mem_singleton _))
  have spatial:closure V⊆(Y i) ⁻¹' closedBall 0 b:=closure_minimal
    ((connectedComponentIn_subset W _).trans (preimage_mono ball_subset_closedBall)) (isClosed_closedBall.preimage proj.continuous)
  have ck:IsCompact (closure V):=(proj.isCompact_preimage (isCompact_closedBall _ _)).of_isClosed_subset isClosed_closure spatial
  obtain ⟨v,uv,front⟩:=compact_slice_component_reaches_frontier (isClosed_singleton.preimage hc) ck p.property
    (subset_closure pin) (by
      intro K kc _ near
      by_contra! no
      have skip:∀q:S,(q:s.carrier)∉frontier K:=fun q hit=>no _ hit q.property
      exact noncompact (compact_level_component_trapped_by_frontier id isProperMap_id h hc kc p (mem_of_mem_nhds near) skip).1)
  let Q:=connectedComponentIn (S∩closure V) (p:s.carrier)
  have vq:(v:s.carrier)∈Q:=by
    change _∈connectedComponentIn _ _
    rw [connectedComponentIn_eq_image (show (p:s.carrier)∈S∩closure V from ⟨p.property,subset_closure pin⟩)]
    exact ⟨v,uv,rfl⟩
  have last:‖Y i v‖=b:=by
    have fr:(v:s.carrier)∈frontier V:=frontier_closure_subset front
    simpa only [dist_zero_right] using component_frontier_lies_on_level (proj.continuous.dist (continuous_const (y:=(0:E3)))) fr
  have iden(w:s.carrier):blowdownFrameLinearHeight F (Y i w)=a i*h w:=by
    change (F.linear (surfaceCartesianEquiv (a i • coordinateToEuclidean (s.position w)))) 2=a i*((0+F.linear (s.position w)) 2)
    simp only [map_smul,surfaceCartesian_toEuclidean,zero_add,Pi.smul_apply,smul_eq_mul]
  refine ⟨Q,isPreconnected_connectedComponentIn,mem_connectedComponentIn ⟨p.property,subset_closure pin⟩,?_,v,vq,last⟩
  intro w hw
  obtain ⟨lev,cl⟩:=connectedComponentIn_subset (S∩closure V) _ hw
  exact ⟨mem_closedBall_zero_iff.mp (spatial cl),cl,by rw [iden,iden,show h w=0 from lev,show h p=0 from p.property]⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_core_level_arms_at_every_radius

