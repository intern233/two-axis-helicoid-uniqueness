import TwoAxisHelicoid.PaperEveryFirstMergerHasAGenuineUnitSingularityOnEveryCentralPlaneWithBothDesignatedMaterialTracesAndTheEntireOpenPerpendicularStripRegularAwayFromTheOrigin
import TwoAxisHelicoid.PaperAllOriginalMaterialPointsSufficientlyNearEveryNonzeroBlowdownSingularityAreJoinedInsideAnyPrescribedSpatialBall
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

private theorem a_trace_of_material_closures_is_approximated_inside_the_original_sets
    {M:Type*}[TopologicalSpace M]{Y:ℕ→M→E3}(ct:∀i,Continuous (Y i))
    {l:Ultrafilter ℕ}{C:ℕ→Set M}{x:E3}(trace:x∈materialSetTrace l (fun i=>Y i '' closure (C i)))
    {r:ℝ}(rp:0<r):∀ᶠ i in (l:Filter ℕ),∃p∈C i,Y i p∈ball x r:=by
  filter_upwards [trace (ball x r) (ball_mem_nhds x rp)] with i ⟨_,⟨q,hq,rfl⟩,near⟩
  obtain ⟨p,meet,inside⟩:=mem_closure_iff.mp hq _ (isOpen_ball.preimage (ct i)) near
  exact ⟨p,inside,meet⟩

/-- At every actual central unit singularity, not only is the limiting attachment
shared: the two specified open components have genuine nearby paths between
them, which necessarily cross the exact material unit sphere. Above that threshold
the core component contains every sufficiently nearby original sample. -/
theorem each_true_central_unit_singularity_of_a_first_merger_forces_actual_unit_sphere_crossings_between_the_two_designated_components_in_arbitrarily_small_balls_and_captures_all_nearby_samples_immediately_above_threshold
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){m:E3}
    (flat:IsFlatBlowdownPlane D.atlas m 0){x:E3}(xs:x∈D.P)(xp:inner ℝ x m=0)(xu:‖x‖=1):
    let Y:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let C:=fun i b p=>connectedComponentIn ((Y i) ⁻¹' ball (0:E3) b) p
    (∀ε>0,∀ᶠ i in (D.l:Filter ℕ),∃p∈C i 1 core,∃q∈C i 1 (D.marks.point i),
      ∃γ:Path p q,(∀t:unitInterval,Y i (γ t)∈ball x ε) ∧ ∃t:unitInterval,‖Y i (γ t)‖=1) ∧
    (∀b>1,∃r>0,∀ᶠ i in (D.l:Filter ℕ),∀p:s.carrier,Y i p∈ball x r→p∈C i b core ∧ p∈C i b (D.marks.point i)) := by
  intro Y C
  have nz:x≠0:=norm_ne_zero_iff.mp (by rw [xu];norm_num)
  obtain ⟨tr,_⟩:=each_central_plane_of_a_genuine_first_merger_has_a_singular_unit_contact_of_both_designated_material_traces_and_an_entire_perpendicular_open_strip_free_of_other_singularities D flat
  obtain ⟨A,B⟩:=tr x nz xp xu.le
  have ct(i):Continuous (Y i):=(continuous_const (y:=a i)).smul (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous)
  have ac{r:ℝ}(rp:0<r):∀ᶠ i in (D.l:Filter ℕ),∃p∈C i 1 core,Y i p∈ball x r:=a_trace_of_material_closures_is_approximated_inside_the_original_sets ct A rp
  have bc{r:ℝ}(rp:0<r):∀ᶠ i in (D.l:Filter ℕ),∃q∈C i 1 (D.marks.point i),Y i q∈ball x r:=a_trace_of_material_closures_is_approximated_inside_the_original_sets ct B rp
  have near:=every_pair_of_original_material_samples_sufficiently_near_a_nonzero_true_singularity_is_joined_in_any_prescribed_spatial_ball s D.marks.positive D.marks.shrinks nz (D.singular x xs)
  constructor
  · intro ε ep
    obtain ⟨r,rp,join⟩:=near ε ep
    filter_upwards [ac rp,bc rp,join.filter_mono D.finer] with i ⟨p,hp,pn⟩ ⟨q,hq,qn⟩ links
    obtain ⟨γ,stay⟩:=links p q pn qn
    refine ⟨p,hp,q,hq,γ,stay,?_⟩
    have crosses:∃t:unitInterval,1≤‖Y i (γ t)‖:=by
      by_contra! low
      have within:range γ⊆(Y i) ⁻¹' ball (0:E3) 1:=by rintro _ ⟨t,rfl⟩;exact mem_ball_zero_iff.mpr (low t)
      have conn:=(isPreconnected_range γ.continuous).subset_connectedComponentIn γ.source_mem_range within γ.target_mem_range
      have qcore:q∈C i 1 core:=by rw [show C i 1 core=C i 1 p from connectedComponentIn_eq hp];exact conn
      have eq:C i 1 (D.marks.point i)=C i 1 core:=(connectedComponentIn_eq hq).trans (connectedComponentIn_eq qcore).symm
      have inSeed:D.marks.point i∈C i 1 (D.marks.point i):=mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨q,hq⟩)
      have sc:D.marks.point i∈C i 1 core:=by rw [←eq];exact inSeed
      exact (lt_irrefl (1:ℝ)) ((D.marks.exactOpen i 1).mp sc)
    obtain ⟨v,high⟩:=crosses
    have start:‖Y i (γ 0)‖<1:=by rw [γ.source];exact mem_ball_zero_iff.mp (connectedComponentIn_subset _ core hp)
    obtain ⟨t,_,eq⟩:=isPreconnected_univ.intermediate_value (mem_univ (0:unitInterval)) (mem_univ v) ((ct i).comp γ.continuous).norm.continuousOn
      (show 1∈Icc (‖Y i (γ 0)‖) (‖Y i (γ v)‖) from ⟨start.le,high⟩)
    exact ⟨t,eq⟩
  · intro b big
    obtain ⟨r,rp,join⟩:=near (b-1) (sub_pos.mpr big)
    refine ⟨r,rp,?_⟩
    filter_upwards [ac rp,join.filter_mono D.finer] with i ⟨p,pc,pn⟩ links
    intro q qn
    obtain ⟨γ,stay⟩:=links p q pn qn
    have within:range γ⊆(Y i) ⁻¹' ball 0 b:=by
      rintro _ ⟨t,rfl⟩
      have h:dist (Y i (γ t)) x<b-1:=stay t
      have bd:=dist_triangle (Y i (γ t)) x 0
      rw [dist_zero_right,dist_zero_right,xu] at bd
      exact mem_ball_zero_iff.mpr (by linarith)
    have conn:=(isPreconnected_range γ.continuous).subset_connectedComponentIn γ.source_mem_range within γ.target_mem_range
    have pp:p∈C i b core:=connectedComponentIn_mono core (preimage_mono (ball_subset_ball big.le)) pc
    have qc:q∈C i b core:=by rw [show C i b core=C i b p from connectedComponentIn_eq pp];exact conn
    have eq:C i b core=C i b (D.marks.point i):=connectedComponentIn_eq ((D.marks.exactOpen i b).mpr big)
    exact ⟨qc,by rw [←eq];exact qc⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_true_central_unit_singularity_of_a_first_merger_forces_actual_unit_sphere_crossings_between_the_two_designated_components_in_arbitrarily_small_balls_and_captures_all_nearby_samples_immediately_above_threshold
