import TwoAxisHelicoid.PaperTheRegularPartOfTheOpenUnitDiskInAnyGenuineCentralPlaneOfAnUnmarkedBlowdownIsPathConnected
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

private theorem the_regular_part_of_a_physical_disk_of_any_positive_radius_is_path_connected
    {m:E3}(unit:‖m‖=1){b:ℝ}(bp:0<b){S:Set E3}(count:(S∩(normalReferencePlane m:Set E3)).Countable):
    IsPathConnected {x:E3|‖x‖<b ∧ inner ℝ x m=0 ∧ x∉S}:=by
  let e:E3≃ₜE3:=Homeomorph.smul (Units.mk0 b bp.ne')
  have norm(z:E3):‖e z‖=b*‖z‖:=by change ‖b • z‖=_;rw [norm_smul,Real.norm_of_nonneg bp.le]
  have dot(z:E3):inner ℝ (e z) m=b*inner ℝ z m:=by change inner ℝ (b • z) m=_;rw [real_inner_smul_left]
  have small(z:E3):‖e z‖<b ↔ ‖z‖<1:=by
    rw [norm];simpa only [mul_one] using (mul_lt_mul_iff_of_pos_left bp : b*‖z‖<b*1 ↔ ‖z‖<1)
  have eqzero(z:E3):inner ℝ (e z) m=0 ↔ inner ℝ z m=0:=by simp [dot,bp.ne']
  have cnt:((e ⁻¹' S)∩(normalReferencePlane m:Set E3)).Countable:=(count.preimage e.injective).mono (by
    intro z hz;exact ⟨hz.1,(normalReferencePlane_mem _ _).mpr ((eqzero z).mpr ((normalReferencePlane_mem _ _).mp hz.2))⟩)
  have c:=a_physical_open_unit_disk_stays_path_connected_after_removing_any_countable_planar_subset unit cnt
  have eq:e '' {x:E3|‖x‖<1 ∧ inner ℝ x m=0 ∧ x∉e ⁻¹' S}={x:E3|‖x‖<b ∧ inner ℝ x m=0 ∧ x∉S}:=by
    ext x;constructor
    · rintro ⟨z,h,rfl⟩;exact ⟨(small z).mpr h.1,(eqzero z).mpr h.2.1,h.2.2⟩
    · intro h
      obtain ⟨z,rfl⟩:=e.surjective x
      exact ⟨z,⟨(small z).mp h.1,(eqzero z).mp h.2.1,h.2.2⟩,rfl⟩
  rw [←eq];exact c.image' e.continuous.continuousOn

private theorem a_connected_central_arm_from_zero_to_a_positive_radius_meets_the_regular_part_of_the_open_disk
    {m:E3}{S K T:Set E3}{u v:E3}{b:ℝ}(bp:0<b)
    (finite:∀x∈S,inner ℝ x m=0→x=0 ∨ x=u ∨ x=v)
    (con:IsConnected K)(start:(0:E3)∈K)(onPlane:∀x∈K,inner ℝ x m=0)
    (inside:K⊆T)(reach:∃x∈K,‖x‖=b):
    ∃x:E3,‖x‖<b ∧ inner ℝ x m=0 ∧ x∉S ∧ x∈T:=by
  let B:={x:E3|x∈S ∧ inner ℝ x m=0 ∧ x≠0}
  have fin:B.Finite:=((finite_singleton v).insert u).subset (by
    intro x h
    rcases finite x h.1 h.2.1 with z|a|a
    · exact (h.2.2 z).elim
    · exact Or.inl a
    · exact Or.inr a)
  have near:Bᶜ∈𝓝 (0:E3):=fin.isClosed.isOpen_compl.mem_nhds (fun bad=>bad.2.2 rfl)
  obtain ⟨r,rp,clear⟩:=Metric.mem_nhds_iff.mp near
  let t:=min r b/2
  have tp:0<t:=half_pos (lt_min rp bp)
  have tr:t<r:=(half_lt_self (lt_min rp bp)).trans_le (min_le_left _ _)
  have t1:t<b:=(half_lt_self (lt_min rp bp)).trans_le (min_le_right _ _)
  obtain ⟨w,hw,eqw⟩:=reach
  obtain ⟨x,hx,eq⟩:=con.isPreconnected.intermediate_value start hw continuous_norm.continuousOn
    (show t∈Icc ‖(0:E3)‖ ‖w‖ by rw [norm_zero,eqw];exact ⟨tp.le,t1.le⟩)
  have xp:=onPlane x hx
  refine ⟨x,eq.trans_lt t1,xp,fun xs=>?_,inside hx⟩
  exact (clear (mem_ball_zero_iff.mpr (eq.trans_lt tr))) ⟨xs,xp,norm_ne_zero_iff.mp (eq.trans_ne tp.ne')⟩


/-- A relatively open trace on the regular central disk propagates to every nonzero point once it meets the regular disk. -/
theorem a_closed_trace_with_one_regular_hit_and_local_continuation_contains_every_nonzero_point_of_the_closed_central_disk
    {m:E3}(mu:‖m‖=1){b:ℝ}(bp:0<b){T S:Set E3}{u v:E3}
    (closed:IsClosed T)(finite:∀x∈S,inner ℝ x m=0→x=0 ∨ x=u ∨ x=v)
    {y:E3}(yr:‖y‖<b)(yp:inner ℝ y m=0)(ys:y∉S)(hit:y∈T)
    (locality:∀x∈T,‖x‖<b→inner ℝ x m=0→x∉S→∃r>0,∀y∈ball x r,inner ℝ y m=0→y∈T):
    ∀x:E3,x≠0→‖x‖≤b→inner ℝ x m=0→x∈T:=by
  let U:={x:E3|‖x‖<b ∧ inner ℝ x m=0 ∧ x∉S}
  have cnt:(S∩(normalReferencePlane m:Set E3)).Countable:=(((finite_singleton v).insert u).insert (0:E3)).countable.mono (by
    intro y h;exact finite y h.1 ((normalReferencePlane_mem _ _).mp h.2))
  let _:PreconnectedSpace U:=isPreconnected_iff_preconnectedSpace.mp (the_regular_part_of_a_physical_disk_of_any_positive_radius_is_path_connected mu bp cnt).isConnected.isPreconnected
  let W:Set U:=Subtype.val ⁻¹' T
  have opened:IsOpen W:=Metric.isOpen_iff.mpr (by
    intro z hz
    obtain ⟨r,rp,ok⟩:=locality z hz z.property.1 z.property.2.1 z.property.2.2
    exact ⟨r,rp,fun w hw=>ok w hw w.property.2.1⟩)
  have all:W=Set.univ:=(show IsClopen W from ⟨closed.preimage continuous_subtype_val,opened⟩).eq_univ ⟨⟨y,yr,yp,ys⟩,hit⟩
  have swept:U⊆T:=fun z hz=>(show (⟨z,hz⟩:U)∈W from all.symm ▸ mem_univ _)
  intro x zero edge plane
  let f:ℝ→E3:=fun t=>t • x
  have f1:f 1=x:=one_smul _ _
  have lim:Tendsto f (𝓝[<] (1:ℝ)) (𝓝 x):=by
    rw [←f1];exact ((continuous_id.smul continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have pos:∀ᶠ t:ℝ in 𝓝[<] 1,0<t:=mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
  have lt:∀ᶠ t:ℝ in 𝓝[<] 1,t<1:=self_mem_nhdsWithin
  have smaller:∀ᶠ t:ℝ in 𝓝[<] 1,‖f t‖<‖x‖:=by
    filter_upwards [pos,lt] with t tp tl
    change ‖t • x‖<‖x‖
    rw [norm_smul,Real.norm_of_nonneg tp.le]
    exact (mul_lt_mul_of_pos_right tl (norm_pos_iff.mpr zero)).trans_eq (one_mul _)
  have avoid(y:E3):∀ᶠ t:ℝ in 𝓝[<] 1,f t≠y:=by
    by_cases eq:x=y
    · subst y;exact smaller.mono fun _ h e=>h.ne (congrArg norm e)
    · exact lim (isOpen_compl_singleton.mem_nhds eq)
  apply closed.mem_of_tendsto lim
  filter_upwards [smaller,avoid 0,avoid u,avoid v] with t sm no₀ no₁ no₂
  have h:inner ℝ (f t) m=0:=by simp only [f,real_inner_smul_left,plane,mul_zero]
  exact swept ⟨sm.trans_le edge,h,fun xs=>(finite _ xs h).elim no₀ (fun q=>q.elim no₁ no₂)⟩
/-- Propagate a closed trace from one connected planar arm to the entire physical disk,
including the singular points and the boundary circle. -/
theorem one_connected_arm_in_a_closed_trace_and_pointwise_regular_plane_continuation_force_the_entire_closed_central_disk_into_the_trace
    {m:E3}(mu:‖m‖=1){b:ℝ}(bp:0<b){T S K:Set E3}{u v:E3}
    (closed:IsClosed T)(finite:∀x∈S,inner ℝ x m=0→x=0 ∨ x=u ∨ x=v)
    (con:IsConnected K)(start:(0:E3)∈K)(kp:∀x∈K,inner ℝ x m=0)(kt:K⊆T)(reach:∃x∈K,‖x‖=b)
    (locality:∀x∈T,‖x‖<b→inner ℝ x m=0→x∉S→∃r>0,∀y∈ball x r,inner ℝ y m=0→y∈T):
    ∀x:E3,‖x‖≤b→inner ℝ x m=0→x∈T:=by
  obtain ⟨y,yr,yp,ys,hit⟩:=a_connected_central_arm_from_zero_to_a_positive_radius_meets_the_regular_part_of_the_open_disk bp finite con start kp kt reach
  intro x edge plane
  by_cases zero:x=0
  · exact zero ▸ kt start
  exact a_closed_trace_with_one_regular_hit_and_local_continuation_contains_every_nonzero_point_of_the_closed_central_disk mu bp closed finite yr yp ys hit locality x zero edge plane
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_connected_arm_in_a_closed_trace_and_pointwise_regular_plane_continuation_force_the_entire_closed_central_disk_into_the_trace

#print axioms TwoAxisHelicoid.Paper.a_closed_trace_with_one_regular_hit_and_local_continuation_contains_every_nonzero_point_of_the_closed_central_disk
