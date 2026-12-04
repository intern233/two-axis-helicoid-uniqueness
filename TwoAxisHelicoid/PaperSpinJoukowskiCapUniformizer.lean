import TwoAxisHelicoid.PaperSpinPairedJoukowski
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Complex Metric
open scoped Topology ContDiff Manifold

def spinJoukowskiCapRead (v:ℂ):ℂ:=4*v/(1+v^2)
def spinJoukowskiCapInverse (t:ℂ):ℂ:=(t/2)/(1+Complex.sqrt (1-(t/2)^2))

theorem spinJoukowskiCapRead_denom {v:ℂ} (hv:‖v‖<1):1+v^2≠0:=by
  have small:‖v^2‖<1:=by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) hv (by decide)
  intro h
  have eq:v^2= -1:=by linear_combination h
  simp [eq] at small

theorem spinJoukowskiCapRead_injective {v w:ℂ} (hv:‖v‖<1) (hw:‖w‖<1) (eq:spinJoukowskiCapRead v=spinJoukowskiCapRead w):v=w:=by
  have alg:4*v*(1+w^2)=4*w*(1+v^2):=(div_eq_div_iff (spinJoukowskiCapRead_denom hv) (spinJoukowskiCapRead_denom hw)).mp eq
  have factor:(v-w)*(1-v*w)=0:=by linear_combination alg/4
  rcases mul_eq_zero.mp factor with a|b
  · exact sub_eq_zero.mp a
  · have e:v*w=1:=(sub_eq_zero.mp b).symm
    have lim:‖v*w‖<1:=by rw [norm_mul];exact (mul_le_mul_of_nonneg_left hw.le (norm_nonneg v)).trans_lt (by simpa using hv)
    simp [e] at lim

theorem spinJoukowskiCapInverse_good {t:ℂ} (ht:‖t‖<2):
    AnalyticAt ℂ spinJoukowskiCapInverse t ∧ ‖spinJoukowskiCapInverse t‖<1 ∧
      spinJoukowskiCapRead (spinJoukowskiCapInverse t)=t:=by
  let b:=t/2
  let u:=Complex.sqrt (1-b^2)
  let v:=b/(1+u)
  have sb:‖b‖<1:=by dsimp [b];rw [norm_div];norm_num;linarith
  have small:‖b^2‖<1:=by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) sb (by decide)
  have pos:0<(1-b^2).re:=by rw [Complex.sub_re,Complex.one_re];linarith [(abs_le.mp (Complex.abs_re_le_norm (b^2))).2]
  have slit:1-b^2∈Complex.slitPlane:=Or.inl pos
  have half:AnalyticAt ℂ (fun z:ℂ=>z/2) t:=analyticAt_id.div_const
  have root:AnalyticAt ℂ (fun z:ℂ=>Complex.sqrt (1-(z/2)^2)) t:=
    (Complex.differentiableOn_sqrt.analyticAt (Complex.isOpen_slitPlane.mem_nhds slit)).comp (f:=fun z:ℂ=>1-(z/2)^2)
      (analyticAt_const.sub (half.pow 2))
  have re:0≤u.re:=by change 0≤((1-b^2)^(2⁻¹:ℂ)).re;rw [Complex.cpow_inv_two_re];exact Real.sqrt_nonneg _
  have lower:1≤‖1+u‖:=by
    have val:1≤(1+u).re:=by simp only [Complex.add_re,Complex.one_re];linarith
    exact val.trans ((abs_le.mp (Complex.abs_re_le_norm _)).2)
  have nonzero:1+u≠0:=norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one lower)
  have vs:‖v‖<1:=by
    dsimp [v];rw [norm_div]
    exact (div_lt_one (lt_of_lt_of_le zero_lt_one lower)).mpr (sb.trans_le lower)
  refine ⟨half.div (analyticAt_const.add root) nonzero,vs,?_⟩
  change 4*v/(1+v^2)=t
  apply (div_eq_iff (spinJoukowskiCapRead_denom vs)).mpr
  have sq:u^2=1-b^2:=complex_sqrt_square _
  have rel:t=2*b:=by dsimp [b];ring
  rw [rel]
  dsimp [v]
  field_simp
  linear_combination -2 * b * sq

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinJoukowskiCapRead_injective
#print axioms TwoAxisHelicoid.Paper.spinJoukowskiCapInverse_good
