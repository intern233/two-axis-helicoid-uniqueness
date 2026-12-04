import TwoAxisHelicoid.PaperSpinFourierResolvent
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace TwoAxisHelicoid.Paper
open UnitAddTorus MeasureTheory Set Filter

theorem spinTorusScreened_coefficient {f fx fxx gy gyy : SpinWienerFunction}
    (dx : SpinTorusPartial 0 f fx) (dxx : SpinTorusPartial 0 fx fxx)
    (dy : SpinTorusPartial 1 (spinTorusScreen f fxx) gy) (dyy : SpinTorusPartial 1 gy gyy) (k : SpinFourierFrequency) :
    spinTorusResolvent (spinTorusScreen (spinTorusScreen f fxx) gyy) k = mFourierCoeff f k := by
  change (spinFrequencyPairWeight k : ℂ) * spinTorusCoeff k (spinTorusScreen (spinTorusScreen f fxx) gyy) = spinTorusCoeff k f
  rw [spinTorusCoeff_screen dy dyy,spinTorusCoeff_screen dx dxx]
  have h0 : (1:ℂ)+(k 0:ℂ)^2 ≠ 0 := by exact_mod_cast (show (1:ℝ)+(k 0:ℝ)^2 ≠ 0 by positivity)
  have h1 : (1:ℂ)+(k 1:ℂ)^2 ≠ 0 := by exact_mod_cast (show (1:ℝ)+(k 1:ℝ)^2 ≠ 0 by positivity)
  simp only [spinFrequencyPairWeight,spinFrequencyWeight,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_pow,Complex.ofReal_intCast]
  field_simp

theorem spinTorusScreened_reconstruct {f fx fxx gy gyy : SpinWienerFunction}
    (dx : SpinTorusPartial 0 f fx) (dxx : SpinTorusPartial 0 fx fxx)
    (dy : SpinTorusPartial 1 (spinTorusScreen f fxx) gy) (dyy : SpinTorusPartial 1 gy gyy) :
    spinWienerSynthesis (spinTorusResolvent (spinTorusScreen (spinTorusScreen f fxx) gyy)) = f := by
  let a := spinTorusResolvent (spinTorusScreen (spinTorusScreen f fxx) gyy)
  have hc (k : SpinFourierFrequency) : a k = mFourierCoeff f k := spinTorusScreened_coefficient dx dxx dy dyy k
  have hs : Summable (mFourierCoeff f) := (spinWiener_summable a).of_norm.congr hc
  change (∑' k, a k • mFourier k) = f
  simp_rw [hc]
  exact (hasSum_mFourier_series_of_summable hs).tsum_eq

theorem spinTorus_continuous_step (i : Fin 2) : Continuous (spinTorusStep i) := by
  apply continuous_pi
  intro j
  by_cases hj : j=i
  · subst j
    simpa [spinTorusStep] using (AddCircle.continuous_mk' (p:=(1:ℝ)))
  · simp [spinTorusStep,Pi.single_eq_of_ne hj,continuous_const]

theorem spinTorus_translate_path (i : Fin 2) (f : SpinWienerFunction) :
    Continuous (fun t => spinTorusTranslate (spinTorusStep i t) f) := by
  let G : C(ℝ × SpinWienerTorus,ℂ) := ⟨fun p=> f (p.2 + spinTorusStep i p.1),
    f.continuous.comp (continuous_snd.add ((spinTorus_continuous_step i).comp continuous_fst))⟩
  exact G.curry.continuous

theorem spinTorusPartial_of_pointwise {i : Fin 2} {f df : SpinWienerFunction}
    (hd : ∀ x t, HasDerivAt (fun s => f (x + spinTorusStep i s)) (df (x + spinTorusStep i t)) t) :
    SpinTorusPartial i f df := by
  let g := fun t=> spinTorusTranslate (spinTorusStep i t) df
  have hg : Continuous g := spinTorus_translate_path i df
  have hg0 : g 0 = df := by ext x; simp [g,spinTorusTranslate,spinTorusStep]
  have heq : (fun t=> spinTorusTranslate (spinTorusStep i t) f) = fun t=> f + ∫ s in (0:ℝ)..t, g s := by
    funext t
    ext x
    have h := (ContinuousMap.evalCLM ℂ (M:=ℂ) x).intervalIntegral_comp_comm (hg.intervalIntegrable (μ:=volume) 0 t)
    have h' := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=t) (fun s _ => hd x s)
      ((df.continuous.comp (continuous_const.add (spinTorus_continuous_step i))).intervalIntegrable (μ:=volume) 0 t)
    change f (x+spinTorusStep i t) = f x + (∫ s in (0:ℝ)..t, g s) x
    change (∫ s in (0:ℝ)..t, df (x+spinTorusStep i s)) = (∫ s in (0:ℝ)..t, g s) x at h
    rw [←h,h']
    simp [spinTorusStep]
  unfold SpinTorusPartial
  rw [heq,←hg0]
  exact (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable (μ:=volume) 0 0)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add f

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinTorusScreened_reconstruct
#print axioms TwoAxisHelicoid.Paper.spinTorusPartial_of_pointwise
