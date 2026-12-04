import TwoAxisHelicoid.PaperSpinBeltramiSpatialRescaling
import TwoAxisHelicoid.PaperSpinBeltramiUnitDiskGerm

noncomputable section
namespace TwoAxisHelicoid.Paper
open scoped ComplexConjugate

def spinBeltramiGauge (c m : ℂ) : ℂ := (m-c)/(1-conj c*m)

theorem spinGauge_denominator_ne {c m : ℂ} (hc : ‖c‖<1) (hm : ‖m‖<1) : 1-conj c*m ≠ 0 := by
  have h : ‖conj c*m‖<1 := by
    rw [norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc.le).trans_lt hm
  intro he
  have he' := congrArg norm (sub_eq_zero.mp he)
  rw [norm_one] at he'
  linarith

theorem spinGauge_normSq (c m : ℂ) :
    Complex.normSq (1-conj c*m) - Complex.normSq (m-c) =
      (1-Complex.normSq c)*(1-Complex.normSq m) := by
  simp [Complex.normSq_apply, Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
  ring

theorem spinGauge_disk {c m : ℂ} (hc : ‖c‖<1) (hm : ‖m‖<1) : ‖spinBeltramiGauge c m‖<1 := by
  have hc' : 0<1-Complex.normSq c := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg c]
  have hm' : 0<1-Complex.normSq m := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg m]
  have h := spinGauge_normSq c m
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at h
  rw [spinBeltramiGauge,norm_div,div_lt_one (norm_pos_iff.mpr (spinGauge_denominator_ne hc hm))]
  nlinarith [mul_pos hc' hm',norm_nonneg (m-c),norm_nonneg (1-conj c*m)]

theorem spinGauge_recompose {c m : ℂ} (hc : ‖c‖<1) (hm : ‖m‖<1) :
    c+spinBeltramiGauge c m = m*(1+spinBeltramiGauge c m*conj c) := by
  have h : spinBeltramiGauge c m * (1-conj c*m) = m-c := div_mul_cancel₀ _ (spinGauge_denominator_ne hc hm)
  linear_combination h

theorem spinGauge_dz_factor_ne {c m : ℂ} (hc : ‖c‖<1) (hm : ‖m‖<1) :
    1+spinBeltramiGauge c m*conj c ≠ 0 := by
  have h : ‖spinBeltramiGauge c m*conj c‖<1 := by
    rw [norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (spinGauge_disk hc hm).le).trans_lt hc
  intro he
  have he' : spinBeltramiGauge c m*conj c = -1 := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact he)
  rw [he',norm_neg,norm_one] at h
  exact (lt_irrefl _ h)

def spinGaugePlane (c : ℂ) (hc : ‖c‖<1) : ℂ ≃L[ℝ] ℂ := by
  let S := spinWirtingerLinear 0 c
  have hS : ‖-S‖<1 := by
    rw [norm_neg]
    exact (spinWirtingerLinear_norm 0 c).trans_lt (by simpa using hc)
  exact ContinuousLinearEquiv.ofUnit (Units.oneSub (-S) hS)

theorem spinGaugePlane_apply {c : ℂ} (hc : ‖c‖<1) (z : ℂ) :
    spinGaugePlane c hc z = z + c*conj z := by
  change ((1-(-spinWirtingerLinear 0 c) : SpinPlaneEnd) z) = _
  simp [spinWirtingerLinear_apply]

theorem spinGaugePlane_deriv {c : ℂ} (hc : ‖c‖<1) (z : ℂ) :
    HasFDerivAt (spinGaugePlane c hc) (spinWirtingerLinear 1 c) z := by
  have eq : (spinGaugePlane c hc).toContinuousLinearMap = spinWirtingerLinear 1 c := by
    ext v
    change spinGaugePlane c hc v = _
    simp [spinGaugePlane_apply,spinWirtingerLinear_apply]
  rw [←eq]
  exact (spinGaugePlane c hc).toContinuousLinearMap.hasFDerivAt

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinGauge_recompose
#print axioms TwoAxisHelicoid.Paper.spinGaugePlane_deriv
