import TwoAxisHelicoid.PaperSpinNormalizedDipoleChart
import TwoAxisHelicoid.PaperAnnularCollarIntersectionCut
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Complex
open scoped Topology
def spinSlitWidth (x:ℝ):ℝ:=x*(1-x)/4
def spinSlitCut (s:ℝ) (z:ℂ):OrientationCircle:=
  if 0<spinSlitWidth z.re then spinCollarCutCoordinate ((z.im-s)/spinSlitWidth z.re) else ((1/2:ℝ):OrientationCircle)
theorem spin_slit_width_pos {x:ℝ}:0<spinSlitWidth x ↔ x∈Ioo (0:ℝ) 1:=by
  unfold spinSlitWidth
  constructor
  · intro pos
    constructor <;> nlinarith [sq_nonneg x,sq_nonneg (x-1)]
  · rintro ⟨xp,x1⟩
    exact div_pos (mul_pos xp (sub_pos.mpr x1)) (by norm_num)
theorem spin_slit_width_bound (x:ℝ):spinSlitWidth x≤1/16:=by unfold spinSlitWidth;nlinarith [sq_nonneg (x-1/2)]
theorem spin_slit_zero_iff (s:ℝ) (z:ℂ):spinSlitCut s z=0 ↔ z.re∈Ioo (0:ℝ) 1 ∧ z.im=s:=by
  unfold spinSlitCut
  by_cases h:0<spinSlitWidth z.re
  · rw [ite_eq_left h,spinCollarCutCoordinate_eq_zero,div_eq_zero_iff]
    simp [spin_slit_width_pos.mp h,h.ne',sub_eq_zero]
  · rw [ite_eq_right h]
    simp only [←spin_slit_width_pos,h,false_and,iff_false]
    intro e
    obtain ⟨k,eq⟩:=(AddCircle.coe_eq_zero_iff (1:ℝ)).mp e
    simp only [zsmul_eq_mul,mul_one] at eq
    have lo:(0:ℤ)<k:=by exact_mod_cast (show (0:ℝ)<k by linarith)
    have hi:k<(1:ℤ):=by exact_mod_cast (show (k:ℝ)<1 by linarith)
    omega
theorem spin_slit_fixed_of_width {s:ℝ} {z:ℂ} (out:spinSlitWidth z.re≤|z.im-s|):spinSlitCut s z=((1/2:ℝ):OrientationCircle):=by
  unfold spinSlitCut
  split_ifs with h
  · apply spinCollarCutCoordinate_eq_base
    rintro ⟨lo,hi⟩
    have v:|(z.im-s)/spinSlitWidth z.re|<1:=abs_lt.mpr ⟨lo,hi⟩
    rw [abs_div,abs_of_pos h,div_lt_one h] at v
    exact (not_lt_of_ge out) v
  · rfl
theorem spin_slit_fixed_outside {s:ℝ} (sb:|s|≤1/4) {z:ℂ} (far:3/2≤‖z‖):spinSlitCut s z=((1/2:ℝ):OrientationCircle):=by
  apply spin_slit_fixed_of_width
  by_contra! h
  have hp:=spin_slit_width_pos.mp (lt_of_le_of_lt (abs_nonneg _) h)
  have imag:|z.im|≤|z.im-s|+|s|:=by simpa using abs_add_le (z.im-s) s
  have nb:=Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_pos hp.1] at nb
  linarith [hp.2,spin_slit_width_bound z.re]
theorem spin_slit_continuous_off_poles {s:ℝ} {z:ℂ} (zero:z.re=0→z.im≠s) (one:z.re=1→z.im≠s):
    ContinuousAt (spinSlitCut s) z:=by
  have cw:Continuous (fun w:ℂ=>spinSlitWidth w.re):=by unfold spinSlitWidth;fun_prop
  have ca:Continuous (fun w:ℂ=>|w.im-s|):=by fun_prop
  by_cases hp:0<spinSlitWidth z.re
  · have compare:spinSlitCut s =ᶠ[𝓝 z] fun w:ℂ=>spinCollarCutCoordinate ((w.im-s)/spinSlitWidth w.re):=by
      filter_upwards [cw.continuousAt (Ioi_mem_nhds hp)] with w hw
      exact ite_eq_left hw
    exact (spinCollarCutCoordinate_continuous.continuousAt.comp ((Complex.continuous_im.continuousAt.sub continuousAt_const).div cw.continuousAt hp.ne')).congr compare.symm
  · have lt:spinSlitWidth z.re < |z.im-s|:=by
      rcases lt_or_eq_of_le (le_of_not_gt hp) with neg|eq
      · exact neg.trans_le (abs_nonneg _)
      · have ends:z.re=0 ∨ z.re=1:=by
          have h:z.re*(1-z.re)=0:=by unfold spinSlitWidth at eq;linarith
          rcases mul_eq_zero.mp h with h|h
          · exact Or.inl h
          · exact Or.inr (by linarith)
        rcases ends with e|e
        · rw [eq];exact abs_pos.mpr (sub_ne_zero.mpr (zero e))
        · rw [eq];exact abs_pos.mpr (sub_ne_zero.mpr (one e))
    apply continuousAt_const.congr
    filter_upwards [(isOpen_lt cw ca).mem_nhds lt] with w hw
    change spinSlitWidth w.re < |w.im-s| at hw
    exact (spin_slit_fixed_of_width hw.le).symm
theorem spin_slit_real_coordinate_near {s:ℝ} {z:ℂ} (hp:z.re∈Ioo (0:ℝ) 1) (eq:z.im=s):
    spinSlitCut s =ᶠ[𝓝 z] fun w:ℂ=>(((w.im-s)/spinSlitWidth w.re/2:ℝ):OrientationCircle):=by
  have pos:=spin_slit_width_pos.mpr hp
  have cw:Continuous (fun w:ℂ=>spinSlitWidth w.re):=by unfold spinSlitWidth;fun_prop
  have cont:ContinuousAt (fun w:ℂ=>(w.im-s)/spinSlitWidth w.re) z:=(Complex.continuous_im.continuousAt.sub continuousAt_const).div cw.continuousAt pos.ne'
  have m:(z.im-s)/spinSlitWidth z.re∈Ioo (-1:ℝ) 1:=by simp [eq]
  filter_upwards [cont (isOpen_Ioo.mem_nhds m),cw.continuousAt (Ioi_mem_nhds pos)] with w hw pw
  change (w.im-s)/spinSlitWidth w.re∈Ioo (-1:ℝ) 1 at hw
  change 0<spinSlitWidth w.re at pw
  simp [spinSlitCut,pw,spinCollarCutCoordinate,min_eq_right hw.2.le,max_eq_right hw.1.le]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_slit_continuous_off_poles
