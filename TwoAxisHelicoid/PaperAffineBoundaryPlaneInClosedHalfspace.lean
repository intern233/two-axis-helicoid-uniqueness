import TwoAxisHelicoid.PaperClosedAffinePlaneMeetsTrueAxisAboveBarrier
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set
open scoped RealInnerProductSpace
/-- A linear two-plane contained in a closed halfspace through zero
coincides with its boundary plane. -/
theorem plane_through_zero_in_closed_halfspace_contains_equator
    {n m:E3}(un:‖n‖=1)(um:‖m‖=1)
    (above:∀w:E3,inner ℝ n w=0→0≤ inner ℝ w m):
    {w:E3|inner ℝ w m=0}⊆{w:E3|inner ℝ n w=0}:=by
  have nn:inner ℝ n n=1:=by rw [real_inner_self_eq_norm_sq,un,one_pow]
  have mm:inner ℝ m m=1:=by rw [real_inner_self_eq_norm_sq,um,one_pow]
  have nz:inner ℝ n m≠0:=by
    intro h
    have bad:=above (-m) (by rw [inner_neg_right,h,neg_zero])
    rw [inner_neg_left,mm] at bad
    linarith
  have eq(w:E3)(hw:inner ℝ n w=0):inner ℝ w m=0:=by
    have rev:=above (-w) (by rw [inner_neg_right,hw,neg_zero])
    rw [inner_neg_left] at rev
    exact le_antisymm (by linarith) (above w hw)
  intro w hw
  change inner ℝ w m=0 at hw
  change inner ℝ n w=0
  have e:=eq (w-(inner ℝ n w) • n) (by rw [inner_sub_right,real_inner_smul_right,nn];ring)
  rw [inner_sub_left,real_inner_smul_left,hw,zero_sub,neg_eq_zero] at e
  exact (mul_eq_zero.mp e).resolve_right nz
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.plane_through_zero_in_closed_halfspace_contains_equator
