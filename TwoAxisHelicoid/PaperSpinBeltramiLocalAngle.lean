import TwoAxisHelicoid.PaperSpinFourierSmoothParametricFamily
import TwoAxisHelicoid.PaperSpinBeltramiPlaneCharacter
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

noncomputable section
namespace TwoAxisHelicoid.Paper
open Filter Set Metric Topology
open scoped ContDiff

def spinAngleBump : ContDiffBump (0 : ℝ) :=
  {rIn := 1/4, rOut := 1/2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num}

def spinAngleClip (s : ℝ) : ℝ := spinAngleBump s * s

theorem spinAngleClip_abs_lt_one (s : ℝ) : |spinAngleClip s|<1 := by
  by_cases hs : |s| < 1
  · rw [spinAngleClip,abs_mul,abs_of_nonneg spinAngleBump.nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) spinAngleBump.le_one).trans_lt hs
  · have he : spinAngleBump s = 0 := spinAngleBump.zero_of_le_dist (by
      change 1/2 ≤ dist s 0
      rw [Real.dist_eq,sub_zero]
      linarith)
    simp [spinAngleClip,he]

def spinLocalAngle (s : ℝ) : ℝ := Real.arcsin (spinAngleClip s) / (2*Real.pi)

theorem spinLocalAngle_smooth : ContDiff ℝ ∞ spinLocalAngle := by
  apply contDiff_iff_contDiffAt.mpr
  intro s
  have h := abs_lt.mp (spinAngleClip_abs_lt_one s)
  exact ((Real.contDiffAt_arcsin h.1.ne' h.2.ne).comp s (spinAngleBump.contDiff.mul contDiff_id).contDiffAt).div_const _

theorem spinLocalAngle_near_zero :
    (fun s : ℝ => spinLocalAngle (Real.sin (2*Real.pi*s))) =ᶠ[𝓝 0] id := by
  have h : Tendsto (fun s : ℝ => 2*Real.pi*s) (𝓝 0) (𝓝 0) := by
    have h0 : Continuous (fun s : ℝ => 2*Real.pi*s) := by fun_prop
    simpa only [mul_zero] using h0.continuousAt (x:=0) |>.tendsto
  have hs : Tendsto (fun s : ℝ => Real.sin (2*Real.pi*s)) (𝓝 0) (𝓝 0) := by simpa only [Function.comp_def,Real.sin_zero] using Real.continuous_sin.continuousAt.tendsto.comp h
  have hb := spinAngleBump.eventuallyEq_one.comp_tendsto hs
  have hr := h.eventually (Ioo_mem_nhds (show -(Real.pi/2) <0 by linarith [Real.pi_pos]) (show 0<Real.pi/2 by positivity))
  filter_upwards [hb,hr] with s hbs hrs
  change spinAngleBump (Real.sin (2*Real.pi*s)) = 1 at hbs
  change Real.arcsin (spinAngleBump (Real.sin (2*Real.pi*s)) * _) / (2*Real.pi) = s
  rw [hbs,one_mul,Real.arcsin_sin (by linarith [hrs.1]) hrs.2.le]
  field_simp

def spinAngleProjection (v : SpinTorusAmbient) : ℂ :=
  (spinLocalAngle (v 0).im : ℂ) + Complex.I * spinLocalAngle (v 1).im

theorem spinAngleProjection_smooth : ContDiff ℝ ∞ spinAngleProjection := by
  have hs (j : Fin 2) : ContDiff ℝ ∞ (fun v : SpinTorusAmbient => (spinLocalAngle (v j).im : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (spinLocalAngle_smooth.comp (Complex.imCLM.contDiff.comp (contDiff_apply ℝ _ j)))
  exact (hs 0).add (contDiff_const.mul (hs 1))

theorem spinAngle_fourier_im (s : ℝ) : (fourier (1:ℤ) (s : UnitAddCircle)).im = Real.sin (2*Real.pi*s) := by
  rw [fourier_coe_apply]
  have he : (2*(Real.pi:ℂ)*Complex.I*(1:ℤ)*s/1) = ((2*Real.pi*s:ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [Complex.ofReal_one,he,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_add,add_zero,mul_one]

theorem spinAngleProjection_plane :
    (fun z => spinAngleProjection (spinTorusAngles (spinPlaneTorus z))) =ᶠ[𝓝 0] id := by
  have hx := spinLocalAngle_near_zero.comp_tendsto (show Tendsto Complex.re (𝓝 0) (𝓝 0) from Complex.continuous_re.continuousAt.tendsto)
  have hy := spinLocalAngle_near_zero.comp_tendsto (show Tendsto Complex.im (𝓝 0) (𝓝 0) from Complex.continuous_im.continuousAt.tendsto)
  filter_upwards [hx,hy] with z hzx hzy
  change (spinLocalAngle (Real.sin (2*Real.pi*z.re))) = z.re at hzx
  change (spinLocalAngle (Real.sin (2*Real.pi*z.im))) = z.im at hzy
  change (spinLocalAngle (fourier (1:ℤ) (z.re : UnitAddCircle)).im : ℂ) + Complex.I * spinLocalAngle (fourier (1:ℤ) (z.im : UnitAddCircle)).im = z
  rw [spinAngle_fourier_im,spinAngle_fourier_im,hzx,hzy,mul_comm,Complex.re_add_im]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinAngleProjection_plane
