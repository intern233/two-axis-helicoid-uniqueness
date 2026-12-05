import TwoAxisHelicoid.RectangleIntermediateValue
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
open scoped Topology
def roundBoundaryLeft (p q z:ℂ):ℂ:=q*(z-p)
def roundBoundaryRight (p q z:ℂ):ℂ:=(q-p)*(z-q)
def roundBoundaryTwoPointCoordinate (p q z:ℂ):ℂ:=
  (roundBoundaryLeft p q z-roundBoundaryRight p q z)/(roundBoundaryLeft p q z+roundBoundaryRight p q z)
theorem round_boundary_two_point_norm_difference (p q z:ℂ):
    let f:=roundBoundaryLeft p q z
    let g:=roundBoundaryRight p q z
    ‖f+g‖^2-‖f-g‖^2=2*‖p-q‖^2*(‖z‖^2-‖q‖^2)+2*(‖q‖^2-‖p‖^2)*‖z-q‖^2:=by
  simp only [roundBoundaryLeft,roundBoundaryRight,Complex.sq_norm,Complex.normSq_apply,add_re,sub_re,mul_re,add_im,sub_im,mul_im]
  ring

theorem round_boundary_two_point_denominator {p q z:ℂ} (qn:q≠0) (pq:p≠q) (norm:‖p‖=‖q‖) (ext:‖q‖≤‖z‖):
    roundBoundaryLeft p q z+roundBoundaryRight p q z≠0:=by
  intro zero
  have eq:=round_boundary_two_point_norm_difference p q z
  dsimp only at eq
  rw [zero,norm_zero,zero_pow (by decide : 2≠0),norm,sub_self,mul_zero,zero_mul,add_zero] at eq
  have low:0≤2*‖p-q‖^2*(‖z‖^2-‖q‖^2):=mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) ext 2))
  have diff:roundBoundaryLeft p q z-roundBoundaryRight p q z=0:=norm_eq_zero.mp (by nlinarith [norm_nonneg (roundBoundaryLeft p q z-roundBoundaryRight p q z)])
  have left:roundBoundaryLeft p q z=0:=by linear_combination (zero+diff)/2
  have right:roundBoundaryRight p q z=0:=by linear_combination (zero-diff)/2
  have ep:z=p:=sub_eq_zero.mp ((mul_eq_zero.mp left).resolve_left qn)
  have eq':z=q:=sub_eq_zero.mp ((mul_eq_zero.mp right).resolve_left (sub_ne_zero.mpr pq.symm))
  exact pq (ep.symm.trans eq')

theorem round_boundary_two_point_continuousAt {p q z:ℂ} (qn:q≠0) (pq:p≠q) (norm:‖p‖=‖q‖) (ext:‖q‖≤‖z‖):
    ContinuousAt (roundBoundaryTwoPointCoordinate p q) z:=by
  have cf:Continuous (roundBoundaryLeft p q):=continuous_const.mul (continuous_id.sub continuous_const)
  have cg:Continuous (roundBoundaryRight p q):=continuous_const.mul (continuous_id.sub continuous_const)
  exact (cf.sub cg).continuousAt.div (cf.add cg).continuousAt (round_boundary_two_point_denominator qn pq norm ext)

theorem round_boundary_two_point_inside_disk {p q z:ℂ} (pq:p≠q) (norm:‖p‖=‖q‖) (ext:‖q‖<‖z‖):
    ‖roundBoundaryTwoPointCoordinate p q z‖<1:=by
  have eq:=round_boundary_two_point_norm_difference p q z
  dsimp only at eq
  rw [norm,sub_self,mul_zero,zero_mul,add_zero] at eq
  have lt:0<2*‖p-q‖^2*(‖z‖^2-‖q‖^2):=mul_pos (by positivity [norm_pos_iff.mpr (sub_ne_zero.mpr pq)]) (sub_pos.mpr (pow_lt_pow_left₀ ext (norm_nonneg _) (by decide)))
  have gap:‖roundBoundaryLeft p q z-roundBoundaryRight p q z‖<‖roundBoundaryLeft p q z+roundBoundaryRight p q z‖:=by
    nlinarith [norm_nonneg (roundBoundaryLeft p q z+roundBoundaryRight p q z),norm_nonneg (roundBoundaryLeft p q z-roundBoundaryRight p q z)]
  rw [roundBoundaryTwoPointCoordinate,norm_div]
  exact (div_lt_one (lt_of_le_of_lt (norm_nonneg _) gap)).mpr gap

theorem round_boundary_two_point_on_circle {p q z:ℂ} (qn:q≠0) (pq:p≠q) (norm:‖p‖=‖q‖) (loc:‖q‖=‖z‖):
    ‖roundBoundaryTwoPointCoordinate p q z‖=1:=by
  have eq:=round_boundary_two_point_norm_difference p q z
  dsimp only at eq
  rw [norm,loc,sub_self,mul_zero,mul_zero,zero_mul,add_zero] at eq
  have equal:‖roundBoundaryLeft p q z-roundBoundaryRight p q z‖=‖roundBoundaryLeft p q z+roundBoundaryRight p q z‖:=by
    nlinarith [norm_nonneg (roundBoundaryLeft p q z+roundBoundaryRight p q z),norm_nonneg (roundBoundaryLeft p q z-roundBoundaryRight p q z)]
  rw [roundBoundaryTwoPointCoordinate,norm_div,equal,div_self (norm_ne_zero_iff.mpr (round_boundary_two_point_denominator qn pq norm loc.le))]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.round_boundary_two_point_inside_disk
#print axioms TwoAxisHelicoid.Paper.round_boundary_two_point_continuousAt
#print axioms TwoAxisHelicoid.Paper.round_boundary_two_point_on_circle
