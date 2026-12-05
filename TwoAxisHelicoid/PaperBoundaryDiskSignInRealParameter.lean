import TwoAxisHelicoid.PaperInterchangedIdealEndsStraddleFixedIdealEnds
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Topology
theorem round_boundary_real_gives_disk_imaginary_sign {p q z:ℂ}(qn:q≠0)(diff:p≠q)(norm:‖p‖=‖q‖)
    (circle:‖z‖=‖q‖)(nq:z≠q):let y:=roundBoundaryTwoPointCoordinate p q z
    (0<y.im ↔ 0<roundBoundaryReal p q z) ∧ (y.im<0 ↔ roundBoundaryReal p q z<0):=by
  intro y
  let A:=roundBoundaryLeft p q z
  let B:=roundBoundaryRight p q z
  let c:=A/B
  have bn:B≠0:=mul_ne_zero (sub_ne_zero.mpr diff.symm) (sub_ne_zero.mpr nq)
  have dn:A+B≠0:=round_boundary_two_point_denominator qn diff norm circle.ge
  have plus:c+1=(A+B)/B:=by dsimp [c];rw [add_div,div_self bn]
  have minus:c-1=(A-B)/B:=by dsimp [c];rw [sub_div,div_self bn]
  have cn:c+1≠0:=plus ▸ div_ne_zero dn bn
  have expr:y=(c-1)/(c+1):=by
    change (A-B)/(A+B)=_
    rw [minus,plus,div_div_div_cancel_right₀ bn]
  have im:y.im=2*c.im/(c+1).normSq:=by
    rw [expr,Complex.div_im];simp [div_eq_mul_inv];ring
  change (0<y.im ↔ 0<c.im) ∧ (y.im<0 ↔ c.im<0)
  have pos:0<(c+1).normSq:=Complex.normSq_pos.mpr cn
  rw [im];constructor <;> constructor <;> intro h
  · exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right pos).mp h) (by norm_num)
  · exact div_pos (mul_pos (by norm_num) h) pos
  · have hh:2*c.im<0:=by simpa only [zero_mul] using (div_lt_iff₀ pos).mp h
    linarith
  · exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) h) pos
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.round_boundary_real_gives_disk_imaginary_sign
