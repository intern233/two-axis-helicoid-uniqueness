import TwoAxisHelicoid.PaperForAnActualDominantHorizontalMinimalGraphPrimitiveTheGaussDriftAcrossAnyFiniteOrderedSpiralIsAtMostItsEndpointSlopeOscillationsItsInitialSeparationAndACubicSlopeError
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex
open scoped ComplexConjugate
theorem on_the_half_unit_graph_slope_disk_the_true_cartesian_slopes_differ_by_at_most_six_times_their_stereographic_normal_difference
    (p q:ℂ)(hp:‖p‖≤1/2)(hq:‖q‖≤1/2):‖p-q‖≤6*‖conj (utsMgGauss p)-conj (utsMgGauss q)‖:=by
  let d(v:ℂ):ℝ:=1+Real.sqrt (1+Complex.normSq v)
  have pd(v:ℂ):0<d v:=uts_mg_gauss_denom_pos v
  have cut(v:ℂ):(d v:ℂ)*utsMgGauss v=v:=by
    unfold utsMgGauss
    change (d v:ℂ)*(v/(d v:ℂ))=v
    field_simp [Complex.ofReal_ne_zero.mpr (pd v).ne']
  have v:Real.sqrt (1+Complex.normSq p)≤2:=by
    apply (Real.sqrt_le_iff).mpr
    rw [Complex.normSq_eq_norm_sq]; exact ⟨by norm_num,by nlinarith [norm_nonneg p]⟩
  have bound:d p≤3:=by dsimp [d];linarith
  have q0:‖utsMgGauss q‖≤1/2:=by
    simpa only [show utsMgGauss 0=0 by simp [utsMgGauss],sub_zero] using (uts_mg_gauss_lipschitz q 0).trans (by simpa using hq)
  have err:|d p-d q|≤‖p-q‖:=by simpa only [d,add_sub_add_left_eq_sub] using uts_mg_weight_lipschitz p q
  have split:p-q=(d p:ℂ)*(utsMgGauss p-utsMgGauss q)+((d p-d q:ℝ):ℂ)*utsMgGauss q:=by
    push_cast;rw [mul_sub,sub_mul,cut,cut];ring
  have upper:=norm_add_le ((d p:ℂ)*(utsMgGauss p-utsMgGauss q)) (((d p-d q:ℝ):ℂ)*utsMgGauss q)
  rw [←split,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (pd p).le,Real.norm_eq_abs] at upper
  have d1:=mul_le_mul_of_nonneg_right bound (norm_nonneg (utsMgGauss p-utsMgGauss q))
  have d2:=mul_le_mul err q0 (norm_nonneg _) (norm_nonneg _)
  rw [←map_sub,Complex.norm_conj]
  linarith only [upper,d1,d2]

/-- A fixed absolute constant after one circumference. Its value plays no
role in the strict cone improvement, which only uses the cubic power. -/
theorem the_proven_one_turn_moment_drift_implies_an_absolute_cartesian_slope_bound_by_the_two_circle_errors_and_the_cube_of_the_uniform_slope
    {e δ S k:ℝ}(ep:0≤e)(small:e≤1/2)(dp:0≤δ)(sp:0≤S)(kl:1≤k)(kh:k≤8)
    {p q:ℂ}(ps:‖p‖≤e)(qs:‖q‖≤e)
    (law:let η:=(1+k)*(2*e^2)
      ‖conj (utsMgGauss p)-conj (utsMgGauss q)‖≤2*(4*δ+10*e*η)+(4*S+e*(2*(4*e*S)+8*(2*η+4*(4*e*S))))/(3/4)/k):
    ‖p-q‖≤6000*(S+δ+e^3):=by
  let η:=(1+k)*(2*e^2)
  have ηpos:0≤η:=by dsimp [η];positivity
  have ηcut:η≤18*e^2:=by dsimp [η];nlinarith only [mul_le_mul_of_nonneg_right kh (sq_nonneg e)]
  let cost:=4*S+e*(2*(4*e*S)+8*(2*η+4*(4*e*S)))
  have cp:0≤cost:=by dsimp [cost];positivity
  have kc:cost/(3/4)/k≤cost/(3/4):=div_le_self (by positivity) kl
  have law':‖conj (utsMgGauss p)-conj (utsMgGauss q)‖≤2*(4*δ+10*e*η)+cost/(3/4):=law.trans (add_le_add le_rfl kc)
  have ee:e^2≤1:=by nlinarith only [sq_nonneg (1/2-e),mul_nonneg (sub_nonneg.mpr small) (show 0≤1/2+e by linarith only [ep])]
  have d1:=mul_le_mul_of_nonneg_left ηcut ep
  have d2:=mul_le_mul_of_nonneg_right ee sp
  have g:=on_the_half_unit_graph_slope_disk_the_true_cartesian_slopes_differ_by_at_most_six_times_their_stereographic_normal_difference p q (ps.trans small) (qs.trans small)
  dsimp only [cost] at law'
  nlinarith only [g,law',d1,d2,sp,dp,pow_nonneg ep 3]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_proven_one_turn_moment_drift_implies_an_absolute_cartesian_slope_bound_by_the_two_circle_errors_and_the_cube_of_the_uniform_slope
