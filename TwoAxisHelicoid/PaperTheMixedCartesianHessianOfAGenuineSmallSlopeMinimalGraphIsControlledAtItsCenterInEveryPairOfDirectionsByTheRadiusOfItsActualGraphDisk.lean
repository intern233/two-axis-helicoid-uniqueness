import TwoAxisHelicoid.MinimalGraphHessianCurvature
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Complex
open scoped Topology ContDiff

theorem a_minimal_graph_over_a_true_cartesian_disk_has_every_mixed_second_directional_derivative_bounded_in_terms_of_the_disk_radius_even_for_different_directions
    {v:ℂ→ℝ}{a:ℂ}{r:ℝ}(rp:0<r)
    (sv:∀z∈ball a r,ContDiffAt ℝ ∞ v z)(mv:∀z∈ball a r,MinimalGraphEquation v z)
    (small:(fderiv ℝ v a 1)^2+(fderiv ℝ v a I)^2≤1/4)
    {s:ℝ}(sp:0<s)(b c:ℂ)(bb:‖b‖≤ s)(bc:‖c‖≤ s):
    |fderiv ℝ (fderiv ℝ v) a b c|≤2*(7*(3072/r))*s^2:=by
  let J:=fderiv ℝ (fderiv ℝ v) a
  have atA:ContDiffAt ℝ 2 v a:=(sv a (mem_ball_self rp)).of_le (by simp)
  have sym(i j:ℂ):J i j=J j i:=(atA.isSymmSndFDerivAt (by simp)).eq i j
  have diag(t:ℂ)(sz:‖t‖≤1):|J t t|≤7*(3072/r):=by
    have v:=minimal_graph_second_derivative_heinz rp sv mv small sz
    change |fderiv ℝ (graphSlope _ t) a t|≤_ at v
    rwa [graphSlope_fderiv atA] at v
  let u:=s⁻¹ • b
  let w:=s⁻¹ • c
  have unit(t:ℂ)(ht:‖t‖≤ s):‖s⁻¹ • t‖≤1:=by rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr sp.le),inv_mul_eq_div,div_le_one sp];exact ht
  have half(t:ℂ)(ht:‖t‖≤2):‖(1/2:ℝ) • t‖≤1:=by rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)];linarith
  have adds:=diag ((1/2:ℝ) • (u+w)) (half _ ((norm_add_le _ _).trans (by linarith only [unit b bb,unit c bc] : ‖u‖+‖w‖≤2)))
  have subs:=diag ((1/2:ℝ) • (u-w)) (half _ ((norm_sub_le _ _).trans (by linarith only [unit b bb,unit c bc] : ‖u‖+‖w‖≤2)))
  have eq:J u w=J ((1/2:ℝ) • (u+w)) ((1/2:ℝ) • (u+w))-J ((1/2:ℝ) • (u-w)) ((1/2:ℝ) • (u-w)):=by
    simp only [map_smul,map_add,map_sub,add_apply,sub_apply,smul_apply,smul_eq_mul,sym w u]
    ring
  have mixed:|J u w|≤2*(7*(3072/r)):=by
    rw [eq]
    exact (abs_sub _ _).trans (by linarith)
  have eb:s • u=b:=by dsimp only [u];rw [smul_smul,mul_inv_cancel₀ sp.ne',one_smul]
  have ec:s • w=c:=by dsimp only [w];rw [smul_smul,mul_inv_cancel₀ sp.ne',one_smul]
  change |J b c|≤_
  rw [←eb,←ec]
  simp only [map_smul,smul_apply,smul_eq_mul,abs_mul,abs_of_pos sp]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left mixed sp.le) sp.le).trans_eq (by ring)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_minimal_graph_over_a_true_cartesian_disk_has_every_mixed_second_directional_derivative_bounded_in_terms_of_the_disk_radius_even_for_different_directions
