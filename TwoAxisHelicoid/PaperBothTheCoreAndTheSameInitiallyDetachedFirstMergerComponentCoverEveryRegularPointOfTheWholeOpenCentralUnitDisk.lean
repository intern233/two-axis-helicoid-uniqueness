import TwoAxisHelicoid.PaperTheTraceOfTheClosureOfAnyTrueMaterialBallComponentIsRelativelyOpenOnEachRegularPartOfACentralFlatPlane
import TwoAxisHelicoid.PaperTheRegularPartOfTheOpenUnitDiskInAnyGenuineCentralPlaneOfAnUnmarkedBlowdownIsPathConnected
import TwoAxisHelicoid.PaperPhysicalSpatialLimit
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

private theorem a_connected_central_arm_from_zero_to_the_unit_sphere_meets_the_regular_open_disk
    {m:E3}{S K T:Set E3}{u v:E3}
    (finite:∀x∈S,inner ℝ x m=0→x=0 ∨ x=u ∨ x=v)
    (con:IsConnected K)(start:(0:E3)∈K)(onPlane:∀x∈K,inner ℝ x m=0)
    (inside:K⊆T)(reach:∃x∈K,‖x‖=1):
    ∃x:E3,‖x‖<1 ∧ inner ℝ x m=0 ∧ x∉S ∧ x∈T:=by
  let B:={x:E3|x∈S ∧ inner ℝ x m=0 ∧ x≠0}
  have fin:B.Finite:=((finite_singleton v).insert u).subset (by
    intro x h
    rcases finite x h.1 h.2.1 with z|a|a
    · exact (h.2.2 z).elim
    · exact Or.inl a
    · exact Or.inr a)
  have near:Bᶜ∈𝓝 (0:E3):=fin.isClosed.isOpen_compl.mem_nhds (fun bad=>bad.2.2 rfl)
  obtain ⟨r,rp,clear⟩:=Metric.mem_nhds_iff.mp near
  let t:=min r 1/2
  have tp:0<t:=half_pos (lt_min rp zero_lt_one)
  have tr:t<r:=(half_lt_self (lt_min rp zero_lt_one)).trans_le (min_le_left _ _)
  have t1:t<1:=(half_lt_self (lt_min rp zero_lt_one)).trans_le (min_le_right _ _)
  obtain ⟨w,hw,eqw⟩:=reach
  obtain ⟨x,hx,eq⟩:=con.isPreconnected.intermediate_value start hw continuous_norm.continuousOn
    (show t∈Icc ‖(0:E3)‖ ‖w‖ by rw [norm_zero,eqw];exact ⟨tp.le,t1.le⟩)
  have xp:=onPlane x hx
  refine ⟨x,eq.trans_lt t1,xp,fun xs=>?_,inside hx⟩
  exact (clear (mem_ball_zero_iff.mpr (eq.trans_lt tr))) ⟨xs,xp,norm_ne_zero_iff.mp (eq.trans_ne tp.ne')⟩

/-- At unit threshold, the two original material components have all regular points
of the central open disk in their respective traces, simultaneously for the same scale
sequence and ultrafilter. -/
theorem the_core_and_the_designated_seed_component_both_accumulate_on_every_regular_point_of_the_entire_open_central_unit_disk_of_a_first_merger
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {m:E3}(flat:IsFlatBlowdownPlane D.atlas m 0):
    ∀x:E3,inner ℝ x m=0→‖x‖<1→x∉D.P→x∈D.coreTrace 1 ∧ x∈D.seedTrace 1:=by
  let U:={x:E3|‖x‖<1 ∧ inner ℝ x m=0 ∧ x∉D.P}
  let Y:=fun (i:ℕ)(q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
  let Tr:=fun p:ℕ→s.carrier=>materialSetTrace D.l (fun i=>Y i '' closure (connectedComponentIn ((Y i) ⁻¹' ball 0 1) (p i)))
  let F:HelicoidSpatialFrame:=⟨referencePlaneFrameMap flat.1,referencePlaneFrameMap_orthogonal flat.1,0⟩
  have level(x:E3):blowdownFrameLinearHeight F x=inner ℝ x m:=by
    change referencePlaneFrameMap flat.1 (surfaceCartesianEquiv x) 2=_
    rw [referencePlaneFrameMap_apply,surfaceEuclidean_toCartesian]
    exact real_inner_comm _ _
  obtain ⟨u,v,finite⟩:=every_flat_central_plane_in_an_arbitrary_original_blowdown_has_at_most_two_nonzero_genuine_singularities s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat
  let _:PreconnectedSpace U:=isPreconnected_iff_preconnectedSpace.mp (the_regular_part_of_the_open_unit_disk_in_any_genuine_first_merger_central_plane_is_path_connected D flat).isConnected.isPreconnected
  have sweep(p:ℕ→s.carrier)(arm:∃K:Set E3,IsCompact K ∧ IsConnected K ∧ 0∈K ∧
      K⊆closedBall 0 1 ∩ (blowdownFrameLinearHeight F) ⁻¹' {0} ∩ Tr p ∧ ∃w∈K,‖w‖=1):U⊆Tr p:=by
    obtain ⟨K,_,con,zero,sub,reach⟩:=arm
    have kp(x)(hx:x∈K):inner ℝ x m=0:=(level x).symm.trans (show blowdownFrameLinearHeight F x=0 from (sub hx).1.2)
    obtain ⟨x,xr,xp,xs,hit⟩:=a_connected_central_arm_from_zero_to_the_unit_sphere_meets_the_regular_open_disk finite con zero kp (fun _ hx=>(sub hx).2) reach
    let W:Set U:=Subtype.val ⁻¹' Tr p
    have closed:IsClosed W:=(materialSetTrace_closed D.l _).preimage continuous_subtype_val
    have opened:IsOpen W:=Metric.isOpen_iff.mpr (by
      intro z hz
      obtain ⟨r,rp,ok⟩:=every_true_ball_component_trace_in_a_first_merger_is_relatively_open_on_the_regular_central_disk D flat p 1 z hz z.property.1 z.property.2.1 z.property.2.2
      exact ⟨r,rp,fun y hy=>ok y hy y.property.2.1⟩)
    have univ:W=Set.univ:=(show IsClopen W from ⟨closed,opened⟩).eq_univ ⟨⟨x,xr,xp,xs⟩,hit⟩
    intro z hz
    exact show (⟨z,hz⟩:U)∈W from univ.symm ▸ mem_univ _
  have coreArm:=D.both_traces_have_connected_slices_from_origin_to_every_circle F (b:=1) zero_lt_one le_rfl (D.coreTrace 1) (mem_insert _ _)
  have seedArm:=D.the_same_seed_trace_has_arms_in_every_central_plane F (b:=1) zero_lt_one le_rfl
  intro x xp xr xs
  exact ⟨sweep (fun _=>core) coreArm ⟨xr,xp,xs⟩,sweep D.marks.point seedArm ⟨xr,xp,xs⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_core_and_the_designated_seed_component_both_accumulate_on_every_regular_point_of_the_entire_open_central_unit_disk_of_a_first_merger
