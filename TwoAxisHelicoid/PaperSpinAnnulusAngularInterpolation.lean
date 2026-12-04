import TwoAxisHelicoid.PaperSpinCircleLiftRegularity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Real
open scoped Topology ContDiff

structure SpinPositiveCircleCoordinate where
  angle : ℝ→ℝ
  smooth : ContDiff ℝ ∞ angle
  increasing : ∀x,0<deriv angle x
  next : ∀ x,angle (x+1)=angle x+1

namespace SpinPositiveCircleCoordinate
variable (F:SpinPositiveCircleCoordinate)

/-- The interpolated real angular coordinate. The transverse variable runs
from zero to one in the interior of the collar. -/
def blendAngle (r x:ℝ):ℝ:=(1-smoothTransition r)*x+smoothTransition r*F.angle x

theorem joint_smooth : ContDiff ℝ ∞ (fun (u : ℝ × ℝ)=>F.blendAngle u.2 u.1) :=
  ((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_snd)).mul contDiff_fst).add
    ((smoothTransition.contDiff.comp contDiff_snd).mul (F.smooth.comp contDiff_fst))

theorem blendDeriv (r x:ℝ) : HasDerivAt (F.blendAngle r)
    ((1-smoothTransition r)+smoothTransition r*deriv F.angle x) x := by
  convert! ((hasDerivAt_id' x).const_mul (1-smoothTransition r)).add
    ((F.smooth.differentiable (by simp) x).hasDerivAt.const_mul (smoothTransition r)) using 1
  simp

def blend (r:ℝ):SpinPositiveCircleCoordinate where
  angle:=F.blendAngle r
  smooth:= (contDiff_const.mul contDiff_id).add (contDiff_const.mul F.smooth)
  increasing x:=by
    rw [(F.blendDeriv r x).deriv]
    have top:=smoothTransition.le_one r
    have bot:=smoothTransition.nonneg r
    rcases bot.eq_or_lt with zero|pos
    · simp [←zero]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr top) (mul_pos pos (F.increasing x))
  next x:=by dsimp [blendAngle];rw [F.next];ring

theorem lift_int_shift (x:ℝ) (k:ℤ) : F.angle (x+k)=F.angle x+k := by
  have per:Periodic (fun y=>F.angle y-y) 1:=by intro y;dsimp;rw [F.next];ring
  have h:=per.zsmul k x
  simp only [zsmul_eq_mul,mul_one] at h
  linarith

theorem bijective_angle : Bijective F.angle := by
  refine ⟨(strictMono_of_deriv_pos F.increasing).injective,?_⟩
  intro y
  apply mem_range_of_exists_le_of_exists_ge F.smooth.continuous
  · refine ⟨(⌊y-F.angle 0⌋:ℤ),?_⟩
    have h:=F.lift_int_shift 0 ⌊y-F.angle 0⌋
    simp only [zero_add] at h
    rw [h]; linarith [Int.floor_le (y-F.angle 0)]
  · refine ⟨(⌈y-F.angle 0⌉:ℤ),?_⟩
    have h:=F.lift_int_shift 0 ⌈y-F.angle 0⌉
    simp only [zero_add] at h
    rw [h]; linarith [Int.le_ceil (y-F.angle 0)]

theorem blend_zero {r:ℝ} (hr:r≤0) (x:ℝ):F.blendAngle r x=x:=by simp [blendAngle,smoothTransition.zero_of_nonpos hr]
theorem blend_one {r:ℝ} (hr:1≤r) (x:ℝ):F.blendAngle r x=F.angle x:=by simp [blendAngle,smoothTransition.one_of_one_le hr]

end SpinPositiveCircleCoordinate
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinPositiveCircleCoordinate.blend
#print axioms TwoAxisHelicoid.Paper.SpinPositiveCircleCoordinate.bijective_angle
