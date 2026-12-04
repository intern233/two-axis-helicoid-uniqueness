import TwoAxisHelicoid.PaperSpinCompactRegularSublevel
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Complex
open scoped Topology ContDiff Manifold
def spin_radial_phase (s:ℝ):ℂ:=Complex.exp (s*I)
theorem spin_radial_phase_norm (s:ℝ):‖spin_radial_phase s‖=1:=by simp [spin_radial_phase,Complex.norm_exp]
theorem spin_radial_phase_neg (s:ℝ):spin_radial_phase (-s)*spin_radial_phase s=1:=by
  rw [spin_radial_phase,spin_radial_phase,←Complex.exp_add]
  simp
theorem spin_radial_phase_smooth : ContDiff ℝ ∞ spin_radial_phase:=by
  unfold spin_radial_phase
  have co:ContDiff ℝ ∞ (fun t:ℝ=>(t:ℂ)):=Complex.ofRealCLM.contDiff
  fun_prop

def spin_planar_twist (c:ℂ) (h:ℝ→ℝ) (z:ℂ):ℂ:=c+spin_radial_phase (h (‖z-c‖^2))*(z-c)
theorem spin_planar_twist_radial (c z:ℂ) (h:ℝ→ℝ):‖spin_planar_twist c h z-c‖=‖z-c‖:=by
  simp [spin_planar_twist,spin_radial_phase_norm]
theorem spin_planar_twist_inverse (c z:ℂ) (h:ℝ→ℝ):
    spin_planar_twist c (fun t=> -h t) (spin_planar_twist c h z)=z:=by
  unfold spin_planar_twist at *
  simp only [add_sub_cancel_left,norm_mul,spin_radial_phase_norm,one_mul,←mul_assoc,spin_radial_phase_neg]
  ring
theorem spin_planar_twist_contDiff (c:ℂ) {h:ℝ→ℝ} (sh:ContDiff ℝ ∞ h):ContDiff ℝ ∞ (spin_planar_twist c h):=by
  exact contDiff_const.add ((spin_radial_phase_smooth.comp (sh.comp ((contDiff_id.sub contDiff_const).norm_sq ℝ))).mul (contDiff_id.sub contDiff_const))

theorem spin_small_half_turn (c:ℂ) {r:ℝ} (rp:0<r):∃D:ℂ ≃ₘ^∞⟮𝓘(ℝ,ℂ),𝓘(ℝ,ℂ)⟯ ℂ,
    (∀z,‖z-c‖≤r/2→D z=2*c-z) ∧ (∀z,r≤‖z-c‖→D z=z) ∧ ∀z,‖D z-c‖=‖z-c‖:=by
  let h (t:ℝ):=Real.pi*Real.smoothTransition (2-2*t/r^2)
  have sh:ContDiff ℝ ∞ h:=by
    apply contDiff_const.mul (Real.smoothTransition.contDiff.comp _)
    fun_prop
  let D:ℂ ≃ₘ^∞⟮𝓘(ℝ,ℂ),𝓘(ℝ,ℂ)⟯ ℂ:=
    { toFun:=spin_planar_twist c h
      invFun:=spin_planar_twist c (fun t=> -h t)
      left_inv:=fun z=>spin_planar_twist_inverse c z h
      right_inv:=fun z=>by simpa only [neg_neg] using spin_planar_twist_inverse c z (fun t=> -h t)
      contMDiff_toFun:=(spin_planar_twist_contDiff c sh).contMDiff
      contMDiff_invFun:=(spin_planar_twist_contDiff c sh.neg).contMDiff }
  refine ⟨D,?_,?_,fun z=>spin_planar_twist_radial c z h⟩
  · intro z small
    have le:1≤2-2*(‖z-c‖^2)/r^2:=by
      have :2*‖z-c‖^2/r^2≤1:= (div_le_iff₀ (sq_pos_of_pos rp)).mpr (by nlinarith [sq_nonneg (r/2-‖z-c‖),mul_nonneg (show 0≤r/2-‖z-c‖ by linarith) (show 0≤r/2+‖z-c‖ by positivity)])
      linarith
    change c+spin_radial_phase (h (‖z-c‖^2))*(z-c)=_
    simp only [h,Real.smoothTransition.one_of_one_le le,mul_one,spin_radial_phase,Complex.exp_pi_mul_I]
    ring
  · intro z out
    have le:2-2*(‖z-c‖^2)/r^2≤0:=by
      have :2≤2*‖z-c‖^2/r^2:=(le_div_iff₀ (sq_pos_of_pos rp)).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr out) (show 0≤‖z-c‖+r by positivity)])
      linarith
    change c+spin_radial_phase (h (‖z-c‖^2))*(z-c)=_
    simp [h,Real.smoothTransition.zero_of_nonpos le,spin_radial_phase]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_small_half_turn
