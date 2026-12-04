import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex Metric
open scoped ContDiff Topology
def parabolicWedge (X α:ℝ):Set ℂ:={z|X<z.re ∧ |z.im|<z.re^(1+α)}
def parabolicBasis (i:Fin 2):ℂ:=if i=0 then 1 else I
def parabolicD (i:Fin 2) (f:ℂ→ℝ) (z:ℂ):ℝ:=fderiv ℝ f z (parabolicBasis i)
def parabolicOp (a:ℂ→Fin 2→Fin 2→ℝ) (b:ℂ→Fin 2→ℝ) (f:ℂ→ℝ) (z:ℂ):ℝ:=
  ∑ i,((∑ j,a z i j*parabolicD i (parabolicD j f) z)+b z i*parabolicD i f z)
def parabolicRad (p:ℝ) (z:ℂ):ℝ:=(z.re^2+z.im^2)^(p/2)
def parabolicMono (i j:ℕ) (p:ℝ) (z:ℂ):ℝ:=z.re^i*z.im^j*parabolicRad p z
def parabolicBarrier (m η:ℝ) (z:ℂ):ℝ:=parabolicMono 1 0 (-2) z+parabolicMono 1 0 (-m-1) z-η*parabolicMono 0 2 (-m-2) z

theorem parabolic_sq (z:ℂ):z.re^2+z.im^2=‖z‖^2:=by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply];ring

theorem parabolicRad_norm (p:ℝ) (z:ℂ):parabolicRad p z=‖z‖^p:=by
  rw [parabolicRad,parabolic_sq,←Real.rpow_natCast_mul (norm_nonneg z)]
  congr 1;ring

theorem parabolicRad_smooth (p:ℝ) {z:ℂ} (nz:z≠0):ContDiffAt ℝ ∞ (parabolicRad p) z:=by
  have r:ContDiff ℝ ∞ (fun w:ℂ=>w.re^2+w.im^2):=(Complex.reCLM.contDiff.pow _).add (Complex.imCLM.contDiff.pow _)
  exact r.contDiffAt.rpow_const_of_ne (by rw [parabolic_sq];exact pow_ne_zero _ (norm_ne_zero_iff.mpr nz))

theorem parabolicMono_smooth (i j:ℕ) (p:ℝ) {z:ℂ} (nz:z≠0):ContDiffAt ℝ ∞ (parabolicMono i j p) z:=
  (((Complex.reCLM.contDiff.contDiffAt.pow _).mul (Complex.imCLM.contDiff.contDiffAt.pow _)).mul (parabolicRad_smooth p nz))

theorem parabolicBarrier_smooth (m η:ℝ) {z:ℂ} (nz:z≠0):ContDiffAt ℝ ∞ (parabolicBarrier m η) z:=
  ((parabolicMono_smooth 1 0 _ nz).add (parabolicMono_smooth 1 0 _ nz)).sub (contDiffAt_const.mul (parabolicMono_smooth 0 2 _ nz))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.parabolicBarrier_smooth
