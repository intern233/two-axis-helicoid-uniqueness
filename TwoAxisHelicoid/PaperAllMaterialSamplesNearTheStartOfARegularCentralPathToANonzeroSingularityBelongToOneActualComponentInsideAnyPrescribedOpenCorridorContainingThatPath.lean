import TwoAxisHelicoid.PaperTheSpatialTraceOfAnySaturatedMaterialClassInAnArbitraryOpenObservationRegionPropagatesAcrossEveryRegularPieceOfItsCentralPlane
import TwoAxisHelicoid.PaperAllOriginalMaterialPointsSufficientlyNearEveryNonzeroBlowdownSingularityAreJoinedInsideAnyPrescribedSpatialBall
import TwoAxisHelicoid.PaperSameDetachedFirstMergerComponentInAllCentralSlices
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Along a planar regular path all component labels propagate to a nonzero
singular endpoint, where an actual enclosing ball has just one local material
component. Thus every pair of samples near the initial point is joined inside
the chosen open region containing the path. -/
theorem every_regular_central_path_ending_at_a_nonzero_genuine_singularity_joins_all_material_samples_near_its_initial_point_within_the_same_prescribed_open_observation_region
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){m:E3}
    (flat:IsFlatBlowdownPlane D.atlas m 0){O:Set E3}(op:IsOpen O)
    (β:C(unitInterval,E3))(inside:∀t,β t∈O)(plane:∀t,inner ℝ (β t) m=0)
    (regular:∀t:unitInterval,t≠1→β t∉D.P)(one:β 1∈D.P)(nz:β 1≠0):
    let Y:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    ∃h>0,∀ᶠ i in (D.l:Filter ℕ),∀p q:s.carrier,Y i p∈ball (β 0) h→Y i q∈ball (β 0) h→
      JoinedIn ((Y i) ⁻¹' O) p q := by
  classical
  intro Y
  let _ :LocallyPathConnectedSpace s.carrier:=ChartedSpace.locallyPathConnectedSpace ℂ _
  have ct(i):Continuous (Y i):=(continuous_const (y:=a i)).smul (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)
  have emb(i):Topology.IsEmbedding (Y i):=(Homeomorph.smul (Units.mk0 (a i) (D.marks.positive i).ne')).isEmbedding.comp (surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp s.closedEmbedding.isEmbedding)
  obtain ⟨r,rp,rO⟩:=Metric.mem_nhds_iff.mp (op.mem_nhds (inside 1))
  obtain ⟨h,hp,joined⟩:=every_pair_of_original_material_samples_sufficiently_near_a_nonzero_true_singularity_is_joined_in_any_prescribed_spatial_ball s D.marks.positive D.marks.shrinks nz (D.singular _ one) r rp
  have existsMark:=D.singular _ one (ball (β 1) h) (ball_mem_nhds _ hp) 0
  let mark:=fun i=>if h':∃q:s.carrier,Y i q∈ball (β 1) h then h'.choose else core
  have good:∀ᶠ i in atTop,Y i (mark i)∈ball (β 1) h:=by
    filter_upwards [existsMark] with i ⟨q,pq,_⟩
    have present:∃q:s.carrier,Y i q∈ball (β 1) h:=⟨q,pq⟩
    simpa only [mark,dite_eq_left present] using present.choose_spec
  let W:=fun i=>(Y i) ⁻¹' O
  let C:=fun i=>connectedComponentIn (W i) (mark i)
  let T:=fun i=>Y i '' (C i)ᶜ
  let A:=materialSetTrace D.l T
  have endOff:β 1∉A:=by
    intro problem
    obtain ⟨i,sample,links,_,⟨q,out,rfl⟩,hit⟩:=((good.filter_mono D.finer).and ((joined.filter_mono D.finer).and (problem _ (ball_mem_nhds (β 1) hp)))).exists
    obtain ⟨γ,stays⟩:=links _ _ sample hit
    exact out ((isPreconnected_range γ.continuous).subset_connectedComponentIn γ.source_mem_range (by rintro _ ⟨t,rfl⟩;exact rO (stays t)) γ.target_mem_range)
  have saturated(i)(U:Set E3)(pre:IsPreconnected U)(inO:U⊆O)(image:U⊆range (Y i))(hit:(U∩T i).Nonempty):U⊆T i:=by
    obtain ⟨_,sub,⟨p,out,rfl⟩⟩:=hit
    have pr:IsPreconnected ((Y i) ⁻¹' U):=(emb i).isInducing.isPreconnected_image.mp (by rwa [image_preimage_eq_of_subset image])
    intro z zz
    obtain ⟨q,eq⟩:=image zz
    have qU:q∈(Y i) ⁻¹' U:=by change Y i q∈U;rw [eq];exact zz
    refine ⟨q,?_,eq⟩
    intro qC
    have same:p∈connectedComponentIn (W i) q:=pr.subset_connectedComponentIn qU (preimage_mono inO) sub
    apply out
    change p∈connectedComponentIn (W i) (mark i)
    rw [connectedComponentIn_eq qC]
    exact same
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  have closed:IsClosed A:=materialSetTrace_closed _ _
  have opened:IsOpen (β ⁻¹' A):=by
    apply isOpen_iff_mem_nhds.mpr
    intro t here
    have t1:t≠1:=fun eq=>endOff (eq ▸ here)
    obtain ⟨r',pos,localTrace⟩:=a_material_class_saturated_in_any_prescribed_open_observation_region_has_relatively_open_trace_at_each_regular_central_flat_point_in_that_region s normal D.finer D.atlas D.regular D.hits D.outside flat T op (fun _=>image_subset_range _ _) saturated here (inside t) (plane t) (regular t t1)
    filter_upwards [β.continuous.continuousAt (ball_mem_nhds (β t) pos)] with u un
    exact localTrace _ un (plane u)
  have start:β 0∉A:=by
    intro hp'
    have all:β ⁻¹' A=univ:=(show IsClopen (β ⁻¹' A) from ⟨closed.preimage β.continuous,opened⟩).eq_univ ⟨0,hp'⟩
    exact endOff (show (1:unitInterval)∈β ⁻¹' A from all.symm ▸ mem_univ _)
  change ¬∀U∈𝓝 (β 0),∀ᶠ i in (D.l:Filter ℕ),(T i∩U).Nonempty at start
  simp only [not_forall] at start
  obtain ⟨U,nb,miss⟩:=start
  obtain ⟨h',pos,room⟩:=Metric.mem_nhds_iff.mp nb
  refine ⟨h',pos,?_⟩
  filter_upwards [Ultrafilter.eventually_not.mpr miss] with i no
  intro p q pn qn
  have capture(v:s.carrier)(close:Y i v∈ball (β 0) h'):v∈C i:=by
    by_contra none
    exact no ⟨Y i v,⟨v,none,rfl⟩,room close⟩
  have pp:=capture p pn
  have qq:=capture q qn
  have wm:mark i∈W i:=connectedComponentIn_nonempty_iff.mp ⟨p,pp⟩
  have pc:IsPathConnected (C i):=((op.preimage (ct i)).connectedComponentIn.isConnected_iff_isPathConnected).mp (isConnected_connectedComponentIn_iff.mpr wm)
  exact (pc.joinedIn p pp q qq).mono (connectedComponentIn_subset _ _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_regular_central_path_ending_at_a_nonzero_genuine_singularity_joins_all_material_samples_near_its_initial_point_within_the_same_prescribed_open_observation_region
