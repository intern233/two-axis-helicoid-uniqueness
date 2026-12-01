import TwoAxisHelicoid.NormallySummableBanachExponential
import TwoAxisHelicoid.ComplexThetaSeries
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Algebra

/-! # Joint theta analyticity in the Banach space of continuous compact families -/
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter
open scoped NNReal Topology
set_option maxHeartbeats 1800000

private def shiftThetaQuad (n : ℕ) : ℝ := Real.pi*(n : ℝ)*(n+1)/2
private def shiftThetaFreq (n : ℕ) : ℝ := 2*n+1

private theorem shiftThetaQuad_nonneg (n : ℕ) : 0 ≤ shiftThetaQuad n := by unfold shiftThetaQuad; positivity
private theorem shiftThetaFreq_pos (n : ℕ) : 0 < shiftThetaFreq n := by unfold shiftThetaFreq; positivity

private def shiftThetaExpLinear (ε : ℝ) (n : ℕ) : (ℂ × ℂ) →L[ℂ] ℂ :=
  (-(shiftThetaQuad n : ℂ)) • ContinuousLinearMap.fst ℂ ℂ ℂ +
    ((ε : ℂ)*(shiftThetaFreq n : ℂ)*I) • ContinuousLinearMap.snd ℂ ℂ ℂ

private theorem shiftThetaExpLinear_apply (ε : ℝ) (n : ℕ) (p : ℂ × ℂ) :
    shiftThetaExpLinear ε n p = -(shiftThetaQuad n : ℂ)*p.1+
      (ε : ℂ)*(shiftThetaFreq n : ℂ)*I*p.2 := rfl

private theorem shiftThetaExpLinear_norm {ε : ℝ} (hε : |ε| = 1) (n : ℕ) :
    ‖shiftThetaExpLinear ε n‖ ≤ shiftThetaQuad n+shiftThetaFreq n := by
  apply ContinuousLinearMap.opNorm_le_bound (shiftThetaExpLinear ε n)
    (add_nonneg (shiftThetaQuad_nonneg n) (shiftThetaFreq_pos n).le)
  intro p
  rw [shiftThetaExpLinear_apply]
  calc
    ‖-(shiftThetaQuad n : ℂ)*p.1+(ε : ℂ)*(shiftThetaFreq n : ℂ)*I*p.2‖ ≤
        ‖-(shiftThetaQuad n : ℂ)*p.1‖+‖(ε : ℂ)*(shiftThetaFreq n : ℂ)*I*p.2‖ := norm_add_le _ _
    _ = shiftThetaQuad n*‖p.1‖+shiftThetaFreq n*‖p.2‖ := by
      simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (shiftThetaQuad_nonneg n), abs_of_pos (shiftThetaFreq_pos n), hε,
        norm_I, mul_one, one_mul]
    _ ≤ shiftThetaQuad n*‖p‖+shiftThetaFreq n*‖p‖ := add_le_add
      (mul_le_mul_of_nonneg_left (norm_fst_le p) (shiftThetaQuad_nonneg n))
      (mul_le_mul_of_nonneg_left (norm_snd_le p) (shiftThetaFreq_pos n).le)
    _ = _ := by ring

private theorem shiftThetaExpLinear_re {ε : ℝ} (hε : |ε| = 1) (n : ℕ) (p : ℂ × ℂ) :
    (shiftThetaExpLinear ε n p).re ≤ -shiftThetaQuad n*p.1.re+shiftThetaFreq n*|p.2.im| := by
  rw [shiftThetaExpLinear_apply]
  have h : -(ε*p.2.im) ≤ |p.2.im| := by
    calc
      -(ε*p.2.im) ≤ |ε*p.2.im| := neg_le_abs _
      _ = |p.2.im| := by rw [abs_mul,hε,one_mul]
  simp only [add_re, mul_re, mul_im, ofReal_re, ofReal_im, neg_re, neg_im,
    I_re, I_im, mul_zero, zero_mul, mul_one, add_zero, sub_zero, zero_sub]
  nlinarith [mul_le_mul_of_nonneg_left h (shiftThetaFreq_pos n).le]

private def shiftThetaScalarCoefficient (j n : ℕ) : ℂ :=
  thetaSign n*(shiftThetaFreq n : ℂ)^j*I^j/(2*I)

private theorem shiftThetaScalarCoefficient_norm (j n : ℕ) :
    ‖shiftThetaScalarCoefficient j n‖ = (shiftThetaFreq n)^j/2 := by
  simp only [shiftThetaScalarCoefficient, norm_div, norm_mul, norm_pow, thetaSign_norm,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (shiftThetaFreq_pos n), norm_I,
    one_pow, one_mul, mul_one, norm_ofNat]


variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

private def shiftThetaCoefficient (v : C(K,ℂ)) (ε : ℝ) (j n : ℕ) : C(K,ℂ) :=
  ⟨fun x => shiftThetaScalarCoefficient j n *
    Complex.exp ((ε:ℂ)*(shiftThetaFreq n:ℂ)*I*v x), by fun_prop⟩

private theorem shiftThetaCoefficient_norm (v : C(K,ℂ)) {ε : ℝ} (hε : |ε|=1) (j n : ℕ) :
    ‖shiftThetaCoefficient v ε j n‖ ≤ (shiftThetaFreq n)^j/2 * Real.exp (shiftThetaFreq n*‖v‖) := by
  have hfreq := shiftThetaFreq_pos n
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  change ‖shiftThetaScalarCoefficient j n * Complex.exp ((ε:ℂ)*(shiftThetaFreq n:ℂ)*I*v x)‖ ≤ _
  rw [norm_mul,shiftThetaScalarCoefficient_norm,Complex.norm_exp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  calc
    (((ε:ℂ)*(shiftThetaFreq n:ℂ)*I*v x)).re ≤ ‖(ε:ℂ)*(shiftThetaFreq n:ℂ)*I*v x‖ := re_le_norm _
    _ = shiftThetaFreq n*‖v x‖ := by
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,hε,
        abs_of_pos (shiftThetaFreq_pos n),one_mul,norm_I,mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (v.norm_coe_le_norm x) (shiftThetaFreq_pos n).le

private theorem shiftTheta_normal (v : C(K,ℂ)) {ε : ℝ} (hε : |ε|=1)
    {p : ℂ × ℂ} (ht : 0<p.1.re) (j : ℕ) :
    Summable (fun n => ‖Complex.exp (shiftThetaExpLinear ε n p) • shiftThetaCoefficient v ε j n‖ *
      Real.exp (‖shiftThetaExpLinear ε n‖*(p.1.re/2))) := by
  apply (thetaMajorant_summable (half_pos ht) (‖v‖+|p.2.im|+p.1.re/2) j).of_nonneg_of_le
    (fun _ => by positivity)
  intro n
  have hfreq := shiftThetaFreq_pos n
  rw [norm_smul,Complex.norm_exp]
  have hb : (shiftThetaExpLinear ε n p).re+shiftThetaFreq n*‖v‖+
      ‖shiftThetaExpLinear ε n‖*(p.1.re/2) ≤
      -shiftThetaQuad n*(p.1.re/2)+shiftThetaFreq n*(‖v‖+|p.2.im|+p.1.re/2) := by
    have hn := mul_le_mul_of_nonneg_right (shiftThetaExpLinear_norm hε n) (half_pos ht).le
    have he := shiftThetaExpLinear_re hε n p
    nlinarith
  calc
    _ ≤ Real.exp (shiftThetaExpLinear ε n p).re *
        ((shiftThetaFreq n)^j/2 * Real.exp (shiftThetaFreq n*‖v‖)) *
        Real.exp (‖shiftThetaExpLinear ε n‖*(p.1.re/2)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (shiftThetaCoefficient_norm v hε j n) (Real.exp_pos _).le)
        (Real.exp_pos _).le
    _ = (shiftThetaFreq n)^j/2 * Real.exp ((shiftThetaExpLinear ε n p).re+
        shiftThetaFreq n*‖v‖+‖shiftThetaExpLinear ε n‖*(p.1.re/2)) := by rw [Real.exp_add,Real.exp_add]; ring
    _ ≤ (shiftThetaFreq n)^j * Real.exp
        (-shiftThetaQuad n*(p.1.re/2)+shiftThetaFreq n*(‖v‖+|p.2.im|+p.1.re/2)) :=
      mul_le_mul (by linarith [pow_nonneg (shiftThetaFreq_pos n).le j])
        (Real.exp_le_exp.mpr hb) (Real.exp_pos _).le (by positivity)
    _ = _ := by unfold thetaMajorant shiftThetaQuad shiftThetaFreq; congr 2; ring

private theorem shiftTheta_summable (v : C(K,ℂ)) {ε : ℝ} (hε : |ε|=1)
    {p : ℂ × ℂ} (ht : 0<p.1.re) (j : ℕ) :
    Summable (fun n => Complex.exp (shiftThetaExpLinear ε n p) • shiftThetaCoefficient v ε j n) := by
  apply (shiftTheta_normal v hε ht j).of_norm_bounded
  intro n
  exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))

/-- The actual normal theta sum, valued in the supremum-norm Banach space. -/
def complexThetaShiftMap (v : C(K,ℂ)) (j : ℕ) (p : ℂ × ℂ) : C(K,ℂ) :=
  (∑' n, Complex.exp (shiftThetaExpLinear 1 n p) • shiftThetaCoefficient v 1 j n) -
    (-1:ℂ)^j • (∑' n, Complex.exp (shiftThetaExpLinear (-1) n p) • shiftThetaCoefficient v (-1) j n)

theorem complexThetaShiftMap_analyticAt (v : C(K,ℂ)) {p : ℂ × ℂ} (ht : 0<p.1.re) (j : ℕ) :
    AnalyticAt ℂ (complexThetaShiftMap v j) p := by
  let r : ℝ≥0 := ⟨p.1.re/2,(half_pos ht).le⟩
  have plus := analyticAt_tsum_banach_exponential (shiftThetaCoefficient v 1 j) (shiftThetaExpLinear 1)
    p r (half_pos ht) (shiftTheta_normal v (by norm_num : |(1:ℝ)|=1) ht j)
  have minus := analyticAt_tsum_banach_exponential (shiftThetaCoefficient v (-1) j) (shiftThetaExpLinear (-1))
    p r (half_pos ht) (shiftTheta_normal v (by norm_num : |(-1:ℝ)|=1) ht j)
  simpa only [complexThetaShiftMap,Pi.smul_apply] using!
    plus.sub ((analyticAt_const (v:=(-1:ℂ)^j)).smul minus)

omit [CompactSpace K] in
private theorem shiftTheta_term_eq (v : C(K,ℂ)) (j n : ℕ) (p : ℂ × ℂ) (x : K) :
    complexThetaTerm p.1 j n (p.2+v x) =
      Complex.exp (shiftThetaExpLinear 1 n p) * shiftThetaCoefficient v 1 j n x -
        (-1:ℂ)^j*(Complex.exp (shiftThetaExpLinear (-1) n p)*shiftThetaCoefficient v (-1) j n x) := by
  have factor (ε : ℝ) : Complex.exp (shiftThetaExpLinear ε n p) *
      shiftThetaCoefficient v ε j n x = shiftThetaScalarCoefficient j n *
      Complex.exp (shiftThetaExpLinear ε n (p.1,p.2+v x)) := by
    change Complex.exp (shiftThetaExpLinear ε n p)*
      (shiftThetaScalarCoefficient j n*Complex.exp ((ε:ℂ)*(shiftThetaFreq n:ℂ)*I*v x)) = _
    rw [mul_left_comm,← Complex.exp_add]
    congr 2
    simp only [shiftThetaExpLinear_apply]
    ring
  rw [factor,factor]
  have hp : shiftThetaExpLinear 1 n (p.1,p.2+v x) =
      -Real.pi*p.1*n*(n+1)/2+(2*n+1:ℂ)*(p.2+v x)*I := by
    simp only [shiftThetaExpLinear_apply,ofReal_one,shiftThetaQuad,shiftThetaFreq]
    push_cast
    ring
  have hn : shiftThetaExpLinear (-1) n (p.1,p.2+v x) =
      -Real.pi*p.1*n*(n+1)/2-((2*n+1:ℂ)*(p.2+v x))*I := by
    simp only [shiftThetaExpLinear_apply,shiftThetaQuad,shiftThetaFreq]
    push_cast
    ring
  rw [hp,hn,Complex.exp_add,Complex.exp_sub]
  unfold complexThetaTerm sineJet shiftThetaScalarCoefficient shiftThetaFreq
  push_cast
  rw [show (-((2*n+1:ℂ)*(p.2+v x))*I) = -((2*n+1:ℂ)*(p.2+v x)*I) by ring,Complex.exp_neg]
  ring

/-- Evaluation identifies the Banach-valued analytic function with the original theta sum. -/
theorem complexThetaShiftMap_apply (v : C(K,ℂ)) {p : ℂ × ℂ} (ht : 0<p.1.re) (j : ℕ) (x : K) :
    complexThetaShiftMap v j p x=complexThetaJet p.1 j (p.2+v x) := by
  have hp := shiftTheta_summable v (by norm_num : |(1:ℝ)|=1) ht j
  have hn := shiftTheta_summable v (by norm_num : |(-1:ℝ)|=1) ht j
  have hpe := hp.map (ContinuousMap.evalCLM ℂ x) (ContinuousMap.evalCLM ℂ x).continuous
  have hne := hn.map (ContinuousMap.evalCLM ℂ x) (ContinuousMap.evalCLM ℂ x).continuous
  change Summable (fun n => Complex.exp (shiftThetaExpLinear 1 n p)*shiftThetaCoefficient v 1 j n x) at hpe
  change Summable (fun n => Complex.exp (shiftThetaExpLinear (-1) n p)*shiftThetaCoefficient v (-1) j n x) at hne
  unfold complexThetaShiftMap
  simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul]
  change (ContinuousMap.evalCLM ℂ x) (∑' n,Complex.exp (shiftThetaExpLinear 1 n p) • shiftThetaCoefficient v 1 j n) -
    (-1:ℂ)^j * (ContinuousMap.evalCLM ℂ x) (∑' n,Complex.exp (shiftThetaExpLinear (-1) n p) • shiftThetaCoefficient v (-1) j n)=_
  rw [(ContinuousMap.evalCLM ℂ x).map_tsum hp,(ContinuousMap.evalCLM ℂ x).map_tsum hn]
  change (∑' n,Complex.exp (shiftThetaExpLinear 1 n p)*shiftThetaCoefficient v 1 j n x)-
    (-1:ℂ)^j*(∑' n,Complex.exp (shiftThetaExpLinear (-1) n p)*shiftThetaCoefficient v (-1) j n x)=_
  rw [← tsum_mul_left,← Summable.tsum_sub hpe (hne.mul_left _)]
  unfold complexThetaJet
  exact tsum_congr fun n => (shiftTheta_term_eq v j n p x).symm

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.complexThetaShiftMap_analyticAt
#print axioms TwoAxisHelicoid.complexThetaShiftMap_apply
