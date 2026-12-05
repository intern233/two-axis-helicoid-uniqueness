import TwoAxisHelicoid.PaperPlaneHasPointAwayFromRawSingularities
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology
open scoped ENNReal RealInnerProductSpace
/-- A closed set of dimension at most one leaves a dense subset in
each affine two-plane, also at every prescribed singular point. -/
theorem physical_affine_plane_is_in_closure_of_plane_off_one_dimensional_set
    {S:Set E3}(dim:dimH S≤1){n:E3}(un:‖n‖=1)(h:ℝ):
    {z:E3|inner ℝ n z=h}⊆closure ({z:E3|inner ℝ n z=h}\S):=by
  intro x hx
  apply Metric.mem_closure_iff.mpr
  intro ε ep
  by_contra miss
  let e:=normalReferencePlaneCoordinates un
  let f:=fun z:ℂ=>(e z:E3)+x
  have iso:Isometry f:=((isometry_add_right x).comp isometry_subtype_coe).comp e.isometry
  have fz:f 0=x:=by simp [f]
  have inS:f '' ball (0:ℂ) ε⊆S:=by
    rintro _ ⟨z,hz,rfl⟩
    by_contra ns
    apply miss ⟨f z,⟨?_,ns⟩,?_⟩
    · have tan:inner ℝ (e z:E3) n=0:=(normalReferencePlane_mem _ _).mp (e z).property
      change inner ℝ n ((e z:E3)+x)=h
      have orth:inner ℝ n (e z:E3)=0:=(real_inner_comm _ _).trans tan
      rw [inner_add_right,orth,zero_add];exact hx
    · rw [←fz,iso.dist_eq,dist_comm];exact hz
  have le:dimH (f '' ball (0:ℂ) ε)≤1:=(dimH_mono inS).trans dim
  have op:(interior (ball (0:ℂ) ε)).Nonempty:=by rw [isOpen_ball.interior_eq];exact ⟨0,mem_ball_self ep⟩
  rw [iso.dimH_image,Real.dimH_of_nonempty_interior op,Complex.finrank_real_complex] at le
  norm_num at le

/-- A full affine plane contained above a horizontal barrier meets
the normal axis at a height at least as large as that barrier. -/
theorem full_affine_plane_above_barrier_meets_normal_axis
    {n m:E3}(un:‖n‖=1)(um:‖m‖=1){c b:ℝ}
    (above:∀w:E3,inner ℝ n w=c→b≤ inner ℝ w m):
    ∃t:ℝ,b≤t ∧ inner ℝ n (t • m)=c:=by
  have nn:inner ℝ n n=1:=by rw [real_inner_self_eq_norm_sq,un,one_pow]
  have mm:inner ℝ m m=1:=by rw [real_inner_self_eq_norm_sq,um,one_pow]
  have nz:inner ℝ n m≠0:=by
    intro vanish
    have w:=above (c • n+(b-1) • m) (by rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,nn,vanish];ring)
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,vanish,mm] at w
    linarith
  let t:=c/(inner ℝ n m)
  have eq:inner ℝ n (t • m)=c:=by rw [real_inner_smul_right];exact div_mul_cancel₀ c nz
  refine ⟨t,?_,eq⟩
  simpa only [real_inner_smul_left,mm,mul_one] using above (t • m) eq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_affine_plane_is_in_closure_of_plane_off_one_dimensional_set
#print axioms TwoAxisHelicoid.Paper.full_affine_plane_above_barrier_meets_normal_axis
