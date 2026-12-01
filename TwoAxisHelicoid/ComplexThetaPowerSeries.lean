import TwoAxisHelicoid.NormallySummableExponential
import TwoAxisHelicoid.ComplexThetaSeries

/-!
# Actual multi-variable power series for the theta jets

The proof splits each sine jet into two exponential families. A positive common
radius uses half of the real time coordinate; the remaining Gaussian decay
majorizes the weighted coefficient norms. No joint analyticity is assumed.
-/

noncomputable section
namespace TwoAxisHelicoid
open Complex Set
open scoped NNReal Topology
set_option maxHeartbeats 1800000

private def thetaQuad (n : ℕ) : ℝ := Real.pi*(n : ℝ)*(n+1)/2
private def thetaFreq (n : ℕ) : ℝ := 2*n+1

private theorem thetaQuad_nonneg (n : ℕ) : 0 ≤ thetaQuad n := by unfold thetaQuad; positivity
private theorem thetaFreq_pos (n : ℕ) : 0 < thetaFreq n := by unfold thetaFreq; positivity

private def thetaExpLinear (ε : ℝ) (n : ℕ) : (ℂ × ℂ) →L[ℂ] ℂ :=
  (-(thetaQuad n : ℂ)) • ContinuousLinearMap.fst ℂ ℂ ℂ +
    ((ε : ℂ)*(thetaFreq n : ℂ)*I) • ContinuousLinearMap.snd ℂ ℂ ℂ

private theorem thetaExpLinear_apply (ε : ℝ) (n : ℕ) (p : ℂ × ℂ) :
    thetaExpLinear ε n p = -(thetaQuad n : ℂ)*p.1+
      (ε : ℂ)*(thetaFreq n : ℂ)*I*p.2 := rfl

private theorem thetaExpLinear_norm {ε : ℝ} (hε : |ε| = 1) (n : ℕ) :
    ‖thetaExpLinear ε n‖ ≤ thetaQuad n+thetaFreq n := by
  apply ContinuousLinearMap.opNorm_le_bound (thetaExpLinear ε n)
    (add_nonneg (thetaQuad_nonneg n) (thetaFreq_pos n).le)
  intro p
  rw [thetaExpLinear_apply]
  calc
    ‖-(thetaQuad n : ℂ)*p.1+(ε : ℂ)*(thetaFreq n : ℂ)*I*p.2‖ ≤
        ‖-(thetaQuad n : ℂ)*p.1‖+‖(ε : ℂ)*(thetaFreq n : ℂ)*I*p.2‖ := norm_add_le _ _
    _ = thetaQuad n*‖p.1‖+thetaFreq n*‖p.2‖ := by
      simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (thetaQuad_nonneg n), abs_of_pos (thetaFreq_pos n), hε,
        norm_I, mul_one, one_mul]
    _ ≤ thetaQuad n*‖p‖+thetaFreq n*‖p‖ := add_le_add
      (mul_le_mul_of_nonneg_left (norm_fst_le p) (thetaQuad_nonneg n))
      (mul_le_mul_of_nonneg_left (norm_snd_le p) (thetaFreq_pos n).le)
    _ = _ := by ring

private theorem thetaExpLinear_re {ε : ℝ} (hε : |ε| = 1) (n : ℕ) (p : ℂ × ℂ) :
    (thetaExpLinear ε n p).re ≤ -thetaQuad n*p.1.re+thetaFreq n*|p.2.im| := by
  rw [thetaExpLinear_apply]
  have h : -(ε*p.2.im) ≤ |p.2.im| := by
    calc
      -(ε*p.2.im) ≤ |ε*p.2.im| := neg_le_abs _
      _ = |p.2.im| := by rw [abs_mul,hε,one_mul]
  simp only [add_re, mul_re, mul_im, ofReal_re, ofReal_im, neg_re, neg_im,
    I_re, I_im, mul_zero, zero_mul, mul_one, add_zero, sub_zero, zero_sub]
  nlinarith [mul_le_mul_of_nonneg_left h (thetaFreq_pos n).le]

private def thetaExpCoefficient (j n : ℕ) : ℂ :=
  thetaSign n*(thetaFreq n : ℂ)^j*I^j/(2*I)

private theorem thetaExpCoefficient_norm (j n : ℕ) :
    ‖thetaExpCoefficient j n‖ = (thetaFreq n)^j/2 := by
  simp only [thetaExpCoefficient, norm_div, norm_mul, norm_pow, thetaSign_norm,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (thetaFreq_pos n), norm_I,
    one_pow, one_mul, mul_one, norm_ofNat]

private theorem thetaExp_normal {ε : ℝ} (hε : |ε| = 1) {p : ℂ × ℂ}
    (ht : 0 < p.1.re) (j : ℕ) :
    Summable (fun n => ‖thetaExpCoefficient j n*Complex.exp (thetaExpLinear ε n p)‖*
      Real.exp (‖thetaExpLinear ε n‖*(p.1.re/2))) := by
  apply (thetaMajorant_summable (half_pos ht) (|p.2.im|+p.1.re/2) j).of_nonneg_of_le
    (fun _ => by positivity)
  intro n
  rw [norm_mul, thetaExpCoefficient_norm, Complex.norm_exp, mul_assoc, ← Real.exp_add]
  have hb : (thetaExpLinear ε n p).re+‖thetaExpLinear ε n‖*(p.1.re/2) ≤
      -thetaQuad n*(p.1.re/2)+thetaFreq n*(|p.2.im|+p.1.re/2) := by
    have hn := mul_le_mul_of_nonneg_right (thetaExpLinear_norm hε n) (half_pos ht).le
    have he := thetaExpLinear_re hε n p
    nlinarith
  have hc : (thetaFreq n)^j/2 ≤ (thetaFreq n)^j := by
    linarith [pow_nonneg (thetaFreq_pos n).le j]
  unfold thetaMajorant
  change (thetaFreq n)^j/2*Real.exp _ ≤ (thetaFreq n)^j*Real.exp _
  apply mul_le_mul hc _ (Real.exp_pos _).le (pow_nonneg (thetaFreq_pos n).le j)
  apply Real.exp_le_exp.mpr
  convert hb using 1
  dsimp [thetaQuad,thetaFreq]
  ring

private theorem thetaExp_summable {ε : ℝ} (hε : |ε| = 1) {p : ℂ × ℂ}
    (ht : 0 < p.1.re) (j : ℕ) :
    Summable (fun n => thetaExpCoefficient j n*Complex.exp (thetaExpLinear ε n p)) := by
  apply (thetaExp_normal hε ht j).of_norm_bounded
  intro n
  exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))

private theorem thetaExp_decomposition (j n : ℕ) (p : ℂ × ℂ) :
    complexThetaTerm p.1 j n p.2 =
      thetaExpCoefficient j n*Complex.exp (thetaExpLinear 1 n p)-
        (-1 : ℂ)^j*(thetaExpCoefficient j n*Complex.exp (thetaExpLinear (-1) n p)) := by
  have hp : thetaExpLinear 1 n p =
      -Real.pi*p.1*n*(n+1)/2+(2*n+1 : ℂ)*p.2*I := by
    simp only [thetaExpLinear_apply, ofReal_one, thetaQuad, thetaFreq]
    push_cast
    ring
  have hn : thetaExpLinear (-1) n p =
      -Real.pi*p.1*n*(n+1)/2-((2*n+1 : ℂ)*p.2)*I := by
    simp only [thetaExpLinear_apply, thetaQuad, thetaFreq]
    push_cast
    ring
  rw [hp, hn, Complex.exp_add, Complex.exp_sub]
  unfold complexThetaTerm sineJet thetaExpCoefficient thetaFreq
  push_cast
  rw [show (-((2*n+1 : ℂ)*p.2)*I) = -((2*n+1 : ℂ)*p.2*I) by ring, Complex.exp_neg]
  ring

/-- The actual theta jets admit a convergent multilinear power series in the
complex time and complex argument jointly. -/
theorem complexThetaJet_joint_analyticAt {t : ℂ} (ht : 0 < t.re) (j : ℕ) (v : ℂ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => complexThetaJet p.1 j p.2) (t,v) := by
  let r : ℝ≥0 := ⟨t.re/2,(half_pos ht).le⟩
  have rp : 0 < r := half_pos ht
  have plus := analyticAt_tsum_exponential (thetaExpCoefficient j) (thetaExpLinear 1) (t,v) r rp
    (thetaExp_normal (by norm_num : |(1 : ℝ)| = 1) ht j)
  have minus := analyticAt_tsum_exponential (thetaExpCoefficient j) (thetaExpLinear (-1)) (t,v) r rp
    (thetaExp_normal (by norm_num : |(-1 : ℝ)| = 1) ht j)
  have same : (fun p : ℂ × ℂ => complexThetaJet p.1 j p.2) =ᶠ[𝓝 (t,v)]
      (fun p => (∑' n, thetaExpCoefficient j n*Complex.exp (thetaExpLinear 1 n p))-
        (-1 : ℂ)^j*(∑' n, thetaExpCoefficient j n*Complex.exp (thetaExpLinear (-1) n p))) := by
    filter_upwards [(isOpen_lt continuous_const
      (Complex.continuous_re.comp continuous_fst)).mem_nhds ht] with p hp
    unfold complexThetaJet
    rw [← tsum_mul_left, ← Summable.tsum_sub
      (thetaExp_summable (by norm_num : |(1 : ℝ)| = 1) hp j)
      ((thetaExp_summable (by norm_num : |(-1 : ℝ)| = 1) hp j).mul_left ((-1 : ℂ)^j))]
    exact tsum_congr fun n => thetaExp_decomposition j n p
  exact (plus.sub (analyticAt_const.mul minus)).congr same.symm

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.complexThetaJet_joint_analyticAt
