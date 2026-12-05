import TwoAxisHelicoid.PaperRoundBoundaryTwoPointCoordinate
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Topology Metric
theorem round_boundary_two_point_injective {p q:ℂ} (qn:q≠0) (pq:p≠q) (norm:‖p‖=‖q‖):
    InjOn (roundBoundaryTwoPointCoordinate p q) {z:ℂ|‖q‖≤‖z‖}:=by
  intro w hw z hz equal
  have e:=(div_eq_div_iff (round_boundary_two_point_denominator qn pq norm hw)
    (round_boundary_two_point_denominator qn pq norm hz)).mp equal
  have eq:(2*q*(q-p)*(p-q))*(w-z)=0:=by
    dsimp only [roundBoundaryLeft,roundBoundaryRight] at e
    linear_combination e
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (by exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) qn) (sub_ne_zero.mpr pq.symm)) (sub_ne_zero.mpr pq)))

theorem round_boundary_two_point_endpoints {p q:ℂ} (qn:q≠0) (pq:p≠q):
    roundBoundaryTwoPointCoordinate p q p= -1 ∧ roundBoundaryTwoPointCoordinate p q q=1:=by
  constructor
  · simp [roundBoundaryTwoPointCoordinate,roundBoundaryLeft,roundBoundaryRight,sub_ne_zero.mpr pq,sub_ne_zero.mpr pq.symm]
  · simp [roundBoundaryTwoPointCoordinate,roundBoundaryLeft,roundBoundaryRight,qn,sub_ne_zero.mpr pq.symm]

private theorem round_boundary_inverse_imaginary {p q w:ℂ} (qn:q≠0) (pq:p≠q) (norm:‖p‖=‖q‖)
    (sq:w^2= -1) (unit:‖w‖=1) (big:1<‖1+w‖):
    ∃z:ℂ,‖z‖=‖q‖ ∧ roundBoundaryTwoPointCoordinate p q z=w:=by
  have nz:q-w*(q-p)≠0:=by
    intro zz
    have pe:p=(1+w)*q:=calc
      p=(1+w)*q-w*(q-w*(q-p)):=by linear_combination (p-q)*sq
      _=_:=by rw [zz];ring
    have bigger:‖q‖<‖p‖:=by
      rw [pe,norm_mul]
      simpa only [one_mul] using mul_lt_mul_of_pos_right big (norm_pos_iff.mpr qn)
    exact bigger.ne norm.symm
  let z:ℂ:=(q*p-w*(q-p)*q)/(q-w*(q-p))
  let f:=roundBoundaryLeft p q z
  let g:=roundBoundaryRight p q z
  have fg:f=w*g:=by
    dsimp [f,g,roundBoundaryLeft,roundBoundaryRight,z]
    field_simp [nz]
    ring
  have id:f-g=w*(f+g):=by rw [fg];linear_combination -g*sq
  have norms:‖f-g‖=‖f+g‖:=by rw [id,norm_mul,unit,one_mul]
  have gap:=round_boundary_two_point_norm_difference p q z
  change ‖f+g‖^2-‖f-g‖^2=_ at gap
  rw [norms,sub_self,norm,sub_self,mul_zero,zero_mul,add_zero] at gap
  have same:‖z‖^2=‖q‖^2:=sub_eq_zero.mp ((mul_eq_zero.mp gap.symm).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr pq)))))
  have equal:‖z‖=‖q‖:=by nlinarith [norm_nonneg z,norm_nonneg q]
  exact ⟨z,equal,(div_eq_iff (round_boundary_two_point_denominator qn pq norm equal.ge)).mpr id⟩

/-- Two marked boundary points are sent to the opposite horizontal endpoints
of the disk, and two further boundary points to the opposite vertical endpoints. -/
theorem round_boundary_two_imaginary_windows {p q:ℂ} (qn:q≠0) (pq:p≠q) (norm:‖p‖=‖q‖):
    (∃u:ℂ,‖u‖=‖q‖ ∧ roundBoundaryTwoPointCoordinate p q u=I) ∧
      ∃v:ℂ,‖v‖=‖q‖ ∧ roundBoundaryTwoPointCoordinate p q v= -I:=by
  have a:1<‖1+I‖:=by
    have eq:‖(1:ℂ)+I‖^2=2:=by norm_num [Complex.sq_norm,Complex.normSq_apply]
    nlinarith [norm_nonneg ((1:ℂ)+I)]
  have b:1<‖1+ -I‖:=by
    have eq:‖(1:ℂ)+ -I‖^2=2:=by norm_num [Complex.sq_norm,Complex.normSq_apply]
    nlinarith [norm_nonneg ((1:ℂ)+ -I)]
  exact ⟨round_boundary_inverse_imaginary qn pq norm I_sq norm_I a,
    round_boundary_inverse_imaginary qn pq norm (by simp) (by simp) b⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.round_boundary_two_point_injective
#print axioms TwoAxisHelicoid.Paper.round_boundary_two_point_endpoints
#print axioms TwoAxisHelicoid.Paper.round_boundary_two_imaginary_windows
