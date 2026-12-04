import TwoAxisHelicoid.PaperDoublePlaneFromAllRadii
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped RealInnerProductSpace

/-- If a closed concentration set meets every small sphere and is saturated along each
of its nonzero parallel plane slices away from the origin, it is exactly the union of
a closed family of complete parallel planes, including the complete central plane. -/
theorem closed_set_of_parallel_punctured_planes (C:Set E3) (cl:IsClosed C) (n:E3) (un:‖n‖=1)
    (sphere:∀r:ℝ,0<r→∃z∈C,‖z‖=r)
    (sat:∀z∈C,z≠0→∀y:E3,inner ℝ y n=inner ℝ z n→y≠0→y∈C):
    ∃T:Set ℝ,IsClosed T ∧ 0∈T ∧ C={y:E3|inner ℝ y n∈T} ∧ ∀y:E3,inner ℝ y n=0→y∈C:=by
  have zero:(0:E3)∈C:=by
    rw [←cl.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε ep
    obtain ⟨z,zc,zn⟩:=sphere (ε/2) (half_pos ep)
    exact ⟨z,zc,by simpa only [dist_zero_left,zn] using half_lt_self ep⟩
  have scalar:inner ℝ n n=1:=by rw [real_inner_self_eq_norm_sq,un,one_pow]
  have through(y:E3)(orth:inner ℝ y n=0):y∈C:=by
    rw [←cl.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε ep
    obtain ⟨w,wc,wn⟩:=sphere (ε/2) (half_pos ep)
    let h:=inner ℝ w n
    let z:=y+h • n
    have plane:inner ℝ z n=h:=by simp only [z,inner_add_left,real_inner_smul_left,orth,scalar,zero_add,mul_one]
    have inC:z∈C:=by
      by_cases zz:z=0
      · exact zz ▸ zero
      · exact sat w wc (norm_pos_iff.mp (wn.symm ▸ half_pos ep)) z plane zz
    have bh:|h|≤‖w‖:=by simpa only [h,un,mul_one] using abs_real_inner_le_norm w n
    refine ⟨z,inC,?_⟩
    rw [dist_comm,dist_eq_norm]
    simp only [z,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,un,mul_one]
    exact bh.trans_lt (wn ▸ half_lt_self ep)
  have all(z:E3)(zc:z∈C)(y:E3)(same:inner ℝ y n=inner ℝ z n):y∈C:=by
    by_cases zz:z=0
    · exact through y (by simpa only [zz,inner_zero_left] using same)
    by_cases yz:y=0
    · exact yz ▸ zero
    exact sat z zc zz y same yz
  let T:Set ℝ:={t|t • n∈C}
  have tc:IsClosed T:=cl.preimage (continuous_id.smul continuous_const)
  have ht(t:ℝ):inner ℝ (t • n) n=t:=by rw [real_inner_smul_left,scalar,mul_one]
  refine ⟨T,tc,by change (0:ℝ) • n∈C;simpa using zero,?_,through⟩
  ext y
  exact ⟨fun yc=>all y yc _ (ht _),fun hh=>all _ hh y (ht _).symm⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.closed_set_of_parallel_punctured_planes
