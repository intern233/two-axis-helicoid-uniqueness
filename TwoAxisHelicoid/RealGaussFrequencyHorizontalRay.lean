module

import TwoAxisHelicoid.OscillatoryHorizontalPrimitive
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Analytic.Constructions

public section

namespace TwoAxisHelicoid
open Set Complex Filter
open scoped Topology ContDiff ComplexConjugate

/-- With real nonzero exponential coefficient and no logarithmic winding,
the horizontal-level ray has bounded horizontal position. Conjugating the
reciprocal term in the actual Weierstrass velocity gives the same frequency
as the Gauss term, and the entire smooth amplitude is a function of 1/t. -/
theorem real_gauss_frequency_bounds_horizontal_position {W : ℝ → ℂ} {B : ℂ → ℂ} {a : ℝ}
    (nz : a≠0) (ba : AnalyticAt ℂ B 0) (bn : B 0≠0)
    (vel : ∀ᶠ t in atTop, let g := exp (((a*t:ℝ):ℂ)*I)*B ((-I)*((t⁻¹:ℝ):ℂ))
      HasDerivAt W ((conj (I/g)-I*g)/2) t) :
    ∃ L : ℝ, ∀ᶠ t in atTop, ‖W t‖≤L := by
  let U := fun t : ℝ => exp (((a*t:ℝ):ℂ)*I)
  let b := fun s : ℝ => B ((-I)*(s:ℂ))
  let A := fun s : ℝ => (-I/2)*(b s + (conj (b s))⁻¹)
  have ub (t : ℝ) : conj (U t)=(U t)⁻¹ := by
    dsimp [U]
    rw [←exp_conj,←exp_neg]
    congr 1
    simp
  have b1 : ContDiffAt ℝ 1 b 0 := by
    have realA : AnalyticAt ℝ B 0 := ba.restrictScalars
    have h : ContDiffAt ℝ 1 B ((-I)*((0:ℝ):ℂ)) := by simpa using realA.contDiffAt
    have line : ContDiffAt ℝ 1 (fun x : ℝ => (-I)*(x:ℂ)) 0 :=
      contDiffAt_const.mul (show ContDiffAt ℝ 1 (fun x : ℝ => (x:ℂ)) 0 from Complex.ofRealCLM.contDiff.contDiffAt)
    exact h.comp (g:=B) (f:=fun x : ℝ => (-I)*(x:ℂ)) 0 line
  have bc : ContDiffAt ℝ 1 (fun s => conj (b s)) 0 := Complex.conjCLE.contDiff.contDiffAt.comp 0 b1
  have nn : conj (b 0)≠0 := (map_ne_zero _).mpr (by simpa [b] using bn)
  have a1 : ContDiffAt ℝ 1 A 0 := contDiffAt_const.mul (b1.add (bc.inv nn))
  apply oscillatory_horizontal_primitive_bounded (A:=A) nz a1.continuousAt
    ((a1.eventually (by decide)).mono fun _ h => h.differentiableAt (by decide))
    ((a1.derivWithin (m:=0) (by decide)).continuousAt)
  filter_upwards [vel] with t d
  change HasDerivAt W ((conj (I/(U t*b t⁻¹))-I*(U t*b t⁻¹))/2) t at d
  convert d using 1
  change U t*A t⁻¹=_
  simp only [A,div_eq_mul_inv,map_mul,map_inv₀,Complex.conj_I,ub,mul_inv_rev,inv_inv]
  ring

end TwoAxisHelicoid
