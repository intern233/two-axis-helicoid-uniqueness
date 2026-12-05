import TwoAxisHelicoid.PaperAngularTestUniformGreenBound
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex MeasureTheory
open scoped ENNReal
/-- A bounded signed test action controls the positive region if its
negative contribution is supported on a separate set of bounded energy. -/
theorem angular_trace_controls_localized_energy {μ:Measure ℂ} (D H:ℂ→ℝ)
    (dm:Measurable D) (nn:∀z,0≤D z) (hi:Integrable H μ) {E K:Set ℂ}
    (me:MeasurableSet E) (mk:MeasurableSet K) {c C b k:ℝ}
    (cp:0<c) (cn:0≤C) (kn:0≤k) (ht:(∫z,H z ∂μ)≤b)
    (small:(∫⁻z in K,ENNReal.ofReal (D z) ∂μ)≤ENNReal.ofReal k)
    (low:∀ᵐ z ∂μ,c*E.indicator D z≤H z+C*K.indicator D z):
    (∫⁻z in E,ENNReal.ofReal (D z) ∂μ)≤ENNReal.ofReal ((b+C*k)/c):=by
  let G:=K.indicator D
  have pos(t:Set ℂ)(z:ℂ):0≤t.indicator D z:=indicator_nonneg (fun z _=>nn z) z
  have id(t:Set ℂ)(mt:MeasurableSet t):
      (∫⁻z,ENNReal.ofReal (t.indicator D z) ∂μ)=∫⁻z in t,ENNReal.ofReal (D z) ∂μ:=by
    rw [←lintegral_indicator mt]
    apply lintegral_congr
    intro z
    by_cases mem:z∈t <;> simp [mem]
  have gm:Integrable G μ:=⟨(dm.indicator mk).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall (pos K))).mpr (by
      rw [id K mk];exact small.trans_lt ENNReal.ofReal_lt_top)⟩
  have gk:(∫z,G z ∂μ)≤k:=by
    have val:=ofReal_integral_eq_lintegral_ofReal gm (.of_forall (pos K))
    have le:ENNReal.ofReal (∫z,G z ∂μ)≤ENNReal.ofReal k:=val ▸ ((id K mk).symm ▸ small)
    have nnG:0≤∫z,G z ∂μ:=integral_nonneg (pos K)
    simpa only [ENNReal.toReal_ofReal nnG,ENNReal.toReal_ofReal kn] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top le
  let J:=fun z=>(H z+C*G z)/c
  have ji:Integrable J μ:=(hi.add (gm.const_mul C)).div_const c
  have ge:∀ᵐ z ∂μ,E.indicator D z≤J z:=by
    filter_upwards [low] with z h
    exact (le_div_iff₀ cp).mpr (by simpa only [mul_comm (E.indicator D z) c] using h)
  have jn:0≤ᵐ[μ] J:=ge.mono (fun z h=>(pos E z).trans h)
  rw [←id E me]
  calc
    _ ≤ ∫⁻z,ENNReal.ofReal (J z) ∂μ:=lintegral_mono_ae (ge.mono (fun _ h=>ENNReal.ofReal_le_ofReal h))
    _ = ENNReal.ofReal (∫z,J z ∂μ):=(ofReal_integral_eq_lintegral_ofReal ji jn).symm
    _ ≤ _:=by
      apply ENNReal.ofReal_le_ofReal
      change (∫z,(H z+C*G z)/c ∂μ)≤_
      rw [integral_div,integral_add hi (gm.const_mul C),integral_const_mul]
      exact div_le_div_of_nonneg_right (add_le_add ht (mul_le_mul_of_nonneg_left gk cn)) cp.le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.angular_trace_controls_localized_energy
