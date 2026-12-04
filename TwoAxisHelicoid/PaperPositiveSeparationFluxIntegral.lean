import TwoAxisHelicoid.PaperPositiveMeanLogSlope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology MeasureTheory
open scoped Topology ContDiff Interval

/-- A nonnegative separation with a primitive-flux upper comparison
and decaying error has bounded radial integral whenever the flux is
bounded above on an unbounded sequence of radii. -/
theorem positive_separation_integral_bounded_by_flux (w V D:ℝ → ℝ)
    {C d M:ℝ}(cp:0 ≤ C)(dp:0 < d)(cw:ContinuousOn w (Ici 0))(cd:ContinuousOn D (Ici 0))
    (nonneg:∀s:ℝ,0 ≤ s → 0 ≤ w s)(deriv₀:∀s:ℝ,0 ≤ s → HasDerivAt V (D s) s)
    (compare:∀s:ℝ,0 ≤ s → w s ≤ D s+C*Real.exp (-d*s))
    (along:∀T:ℝ,∃r:ℝ,T ≤ r ∧ V r ≤ M):
    ∀t:ℝ,0 ≤ t → (∫s in (0:ℝ)..t,w s) ≤ M-V 0+C/d := by
  intro t pt
  obtain ⟨r,tr,bound⟩ := along t
  have pr := pt.trans tr
  let g(s:ℝ) := V s-(C/d)*Real.exp (-d*s)
  let G(s:ℝ) := D s+C*Real.exp (-d*s)
  have ce:Continuous (fun s:ℝ=>Real.exp (-d*s)) := by fun_prop
  have cG:ContinuousOn G (Ici 0) := cd.add (continuousOn_const.mul ce.continuousOn)
  have der(s:ℝ)(ps:0 ≤ s):HasDerivAt g (G s) s := by
    have ds:HasDerivAt (fun s:ℝ=> -d*s) (-d) s := by simpa only [id_eq,mul_one] using (hasDerivAt_id s).const_mul (-d)
    have de := ((deriv₀ s ps).sub (ds.exp.const_mul (C/d)))
    convert de using 1
    dsimp [G];field_simp [dp.ne'];ring
  have sub₀(a b:ℝ)(z:0 ≤ a):Icc a b⊆Ici 0 := fun _ h=>z.trans h.1
  have wi(a b:ℝ)(z:0 ≤ a)(ab:a ≤ b):IntervalIntegrable w volume a b := 
    (cw.mono (sub₀ a b z)).intervalIntegrable_of_Icc ab
  have whole: (∫s in (0:ℝ)..r,G s)=g r-g 0 := 
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs=>der s (by rw [uIcc_of_le pr] at hs;exact hs.1))
      ((cG.mono (sub₀ 0 r le_rfl)).intervalIntegrable_of_Icc pr)
  have tail := intervalIntegral.integral_nonneg (μ := volume) tr (fun s hs=>nonneg s (pt.trans hs.1))
  have split := intervalIntegral.integral_add_adjacent_intervals (wi 0 t le_rfl pt) (wi t r pt tr)
  have major := intervalIntegral.integral_mono_on pr (wi 0 r le_rfl pr)
    ((cG.mono (sub₀ 0 r le_rfl)).intervalIntegrable_of_Icc pr) (fun s hs=>compare s hs.1)
  rw [whole] at major
  change _ ≤ (V r-(C/d)*Real.exp (-d*r))-(V 0-(C/d)*Real.exp (-d*0)) at major
  rw [mul_zero,Real.exp_zero,mul_one] at major
  linarith [mul_nonneg (div_nonneg cp dp.le) (Real.exp_pos (-d*r)).le]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.positive_separation_integral_bounded_by_flux
