import TwoAxisHelicoid.PaperRawThirdAxisPairedDisks
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- A parametrized circle in the plane of the original lines, traced over
a prescribed number of half-turns. -/
def axialPlaneCircle (R:ℝ) (k:ℕ) : C(unitInterval,E3) where
  toFun u:=coordinateToEuclidean ![R*Real.cos (Real.pi*(k:ℝ)*(u:ℝ)),0,R*Real.sin (Real.pi*(k:ℝ)*(u:ℝ))]
  continuous_toFun:=by
    apply coordinateToEuclidean.continuous.comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop

theorem axialPlaneCircle_avoids_origin {R:ℝ} (rp:0<R) (k:ℕ) (s:unitInterval) :
    axialPlaneCircle R k s≠0 := by
  intro eq
  have a:=congrArg (fun p:E3=>p 0) eq
  have b:=congrArg (fun p:E3=>p 2) eq
  change R*Real.cos _=0 at a
  change R*Real.sin _=0 at b
  have ac:Real.cos (Real.pi*(k:ℝ)*(s:ℝ))=0:=(mul_eq_zero.mp a).resolve_left rp.ne'
  have bs:Real.sin (Real.pi*(k:ℝ)*(s:ℝ))=0:=(mul_eq_zero.mp b).resolve_left rp.ne'
  have one:=Real.sin_sq_add_cos_sq (Real.pi*(k:ℝ)*(s:ℝ))
  rw [ac,bs] at one
  norm_num at one

theorem axialPlaneCircle_horizontal (R:ℝ) (k:ℕ) (s:unitInterval) :
    inner ℝ (axialPlaneCircle R k s) (coordinateToEuclidean ![0,1,0])=0 := by
  simp [axialPlaneCircle,PiLp.inner_apply,Fin.sum_univ_succ]

theorem axialPlaneCircle_halfturn (R:ℝ) {k:ℕ} (kp:0<k) (s t:unitInterval)
    (shift:(t:ℝ)=(s:ℝ)+(k:ℝ)⁻¹) :
    axialPlaneCircle R k t=halfTurnY_E3 (axialPlaneCircle R k s) := by
  have kk:(k:ℝ)≠0:=by exact_mod_cast kp.ne'
  have phase:Real.pi*(k:ℝ)*(t:ℝ)=Real.pi*(k:ℝ)*(s:ℝ)+Real.pi:=by rw [shift,mul_add,mul_assoc Real.pi (k:ℝ) ((k:ℝ)⁻¹),mul_inv_cancel₀ kk,mul_one]
  change coordinateToEuclidean _=halfTurnY_E3 (coordinateToEuclidean _)
  rw [halfTurnY_E3_coord]
  congr 1
  ext i
  fin_cases i <;> simp [halfTurnY,phase,Real.cos_add_pi,Real.sin_add_pi]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.axialPlaneCircle_avoids_origin
#print axioms TwoAxisHelicoid.Paper.axialPlaneCircle_halfturn
