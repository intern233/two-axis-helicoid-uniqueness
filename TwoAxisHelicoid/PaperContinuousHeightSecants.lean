import TwoAxisHelicoid.PaperFarHeightSecantFilling
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function MeasureTheory Topology
open scoped Topology ContDiff Interval

/-- Jointly continuous extension of the divided vertical secants to zero
displacement on the exterior. The value there is the actual horizontal
velocity along a level of physical height. -/
theorem continuous_height_secant_mean {P : ℂ → ℂ} {R : ℝ}
    (smooth : ∀ z : ℂ,R≤‖z‖ → ContDiffAt ℝ 1 P z) :
    ∃ A : (ℝ × ℂ) → ℂ,Continuous A ∧
      (∀ z : ℂ,R≤‖z‖ → A (0,z)=fderiv ℝ P z I) ∧
      (∀ (t : ℝ) (z : ℂ),0≤t → R+t≤‖z‖ →
        t • A (t,z)=P (z+(t:ℂ)*I)-P z) := by
  have cd : ContinuousOn (fun z => fderiv ℝ P z I) {z | R≤‖z‖} := by
    intro z hz
    exact (((smooth z hz).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const).continuousWithinAt
  obtain ⟨D,cD,eq⟩ := complex_extension_off_disk cd
  let f := fun (p : ℝ × ℂ) (u : ℝ) => D (p.2+u • (p.1 • I))
  let A := fun p : ℝ × ℂ => ∫ u in (0:ℝ)..1,f p u
  have fc : Continuous f.uncurry := by dsimp only [f,Function.uncurry]; fun_prop
  refine ⟨A,intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' fc 0 1,?_,?_⟩
  · intro z hz
    simp [A,f,eq z hz]
  · intro t z tp large
    let line := fun u : ℝ => z+u • (t • I)
    have dline (u : ℝ) : HasDerivAt line (t • I) u := by
      simpa [line] using ((hasDerivAt_id u).smul_const (t • I)).const_add z
    have inside {u : ℝ} (h : u∈uIcc (0:ℝ) 1) : R≤‖line u‖ := by
      rw [uIcc_of_le zero_le_one] at h
      have normshift : ‖u • (t • I)‖≤t := by
        simp only [norm_smul,norm_I,Real.norm_of_nonneg h.1,Real.norm_of_nonneg tp,mul_one]
        exact mul_le_of_le_one_left tp h.2
      have n := norm_sub_le (line u) (u • (t • I))
      have cancel : line u-u • (t • I)=z := by simp [line]
      rw [cancel] at n
      linarith
    have hd (u : ℝ) (hu : u∈uIcc (0:ℝ) 1) :
        HasDerivAt (P ∘ line) (t • f (t,z) u) u := by
      have h := inside hu
      have d := (((smooth _ h).differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt u (dline u)
      change HasDerivAt (P ∘ line) (t • D (line u)) u
      rw [eq _ h,←ContinuousLinearMap.map_smul]
      exact d
    have c : Continuous (f (t,z)) := by dsimp only [f]; fun_prop
    have cont : Continuous (fun x => t • f (t,z) x) := c.const_smul t
    have ints := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (cont.intervalIntegrable 0 1)
    simpa only [Function.comp_apply,line,A,Complex.real_smul,intervalIntegral.integral_const_mul,
      Complex.ofReal_one,Complex.ofReal_zero,one_mul,zero_mul,add_zero] using ints

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.continuous_height_secant_mean
