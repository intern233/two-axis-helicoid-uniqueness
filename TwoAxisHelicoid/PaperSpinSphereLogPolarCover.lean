import TwoAxisHelicoid.PaperSpinCircleAnnulusIsotopy
import TwoAxisHelicoid.PaperSpinCenteredSphereDisks
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Real
open scoped Manifold ContDiff
local notation "R2" => ℝ × ℝ

def spinLogPolarVector (p:R2):ℂ:=(p.2:ℂ)+((2*Real.pi*p.1:ℝ):ℂ)*Complex.I
def spinLogPolarCoordinates (z:ℂ):R2:=(z.im/(2*Real.pi),z.re)
def spinLogPolarExp (p:R2):ℂ:=Complex.exp (spinLogPolarVector p)
def spinLogPolarPrincipal (z:ℂ):R2:=spinLogPolarCoordinates (Complex.log z)
def spinLogPolarLocalLift (c:ℂ) (z:ℂ):R2:=spinLogPolarCoordinates (Complex.log (z/c)+Complex.log c)

theorem spinLogPolar_vec_regular:ContDiff ℝ ∞ spinLogPolarVector:=by
  exact (Complex.ofRealCLM.contDiff.comp contDiff_snd).add ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).mul contDiff_const)
theorem spinLogPolar_coords_regular:ContDiff ℝ ∞ spinLogPolarCoordinates:=by
  exact (Complex.imCLM.contDiff.div_const _).prodMk Complex.reCLM.contDiff
theorem spinLogPolar_regular:ContDiff ℝ ∞ spinLogPolarExp:=((Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ).comp spinLogPolar_vec_regular

theorem spinLogPolar_decode (p:R2):spinLogPolarCoordinates (spinLogPolarVector p)=p:=by
  apply Prod.ext
  · simp [spinLogPolarCoordinates,spinLogPolarVector,Real.pi_ne_zero]
  · simp [spinLogPolarCoordinates,spinLogPolarVector]

theorem spinLogPolar_encode (z:ℂ):spinLogPolarVector (spinLogPolarCoordinates z)=z:=by
  have alg:2*Real.pi*(z.im/(2*Real.pi))=z.im:=by field_simp
  change (z.re:ℂ)+((2*Real.pi*(z.im/(2*Real.pi)):ℝ):ℂ)*Complex.I=z
  rw [alg,Complex.re_add_im]

theorem spinLogPolar_norm (p:R2):‖spinLogPolarExp p‖=Real.exp p.2:=by
  rw [spinLogPolarExp,Complex.norm_exp];simp [spinLogPolarVector]

theorem spinLogPolar_section {z:ℂ} (nz:z≠0):spinLogPolarExp (spinLogPolarPrincipal z)=z:=by
  rw [spinLogPolarExp,spinLogPolarPrincipal,spinLogPolar_encode,Complex.exp_log nz]

theorem spinLogPolar_local_section {z c:ℂ} (nc:c≠0) (nz:z≠0):
    spinLogPolarExp (spinLogPolarLocalLift c z)=z:=by
  rw [spinLogPolarExp,spinLogPolarLocalLift,spinLogPolar_encode,Complex.exp_add,Complex.exp_log (div_ne_zero nz nc),Complex.exp_log nc,div_mul_cancel₀ _ nc]

theorem spinLogPolar_local_regular {c:ℂ} (nc:c≠0):ContDiffAt ℝ ∞ (spinLogPolarLocalLift c) c:=by
  have one:c/c∈Complex.slitPlane:=by rw [div_self nc];left;simp
  have dq:ContDiffAt ℂ ∞ (fun z:ℂ=>z/c) c:=by fun_prop
  have lg:ContDiffAt ℂ ∞ Complex.log ((fun z:ℂ=>z/c) c):=Complex.contDiffAt_log one
  have cs:ContDiffAt ℂ ∞ (fun z:ℂ=>Complex.log (z/c)+Complex.log c) c:=
    (lg.comp c (f:=fun z:ℂ=>z/c) dq).add contDiffAt_const
  exact spinLogPolar_coords_regular.contDiffAt.comp c (cs.restrict_scalars ℝ)

theorem spinLogPolar_period (k:ℤ) (q:R2):spinLogPolarVector (spinCylinderTranslate k q)=spinLogPolarVector q+(k:ℂ)*(2*Real.pi*Complex.I):=by
  dsimp [spinLogPolarVector,spinCylinderTranslate];push_cast;ring

theorem spinLogPolar_eq_iff (p q:R2):spinLogPolarExp p=spinLogPolarExp q ↔ ∃k:ℤ,p=spinCylinderTranslate k q:=by
  rw [spinLogPolarExp,spinLogPolarExp,Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr (fun k=>?_);rw [←spinLogPolar_period]
  exact ⟨fun e=>(spinLogPolar_decode p).symm.trans ((congrArg spinLogPolarCoordinates e).trans (spinLogPolar_decode _)),congrArg spinLogPolarVector⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinLogPolar_eq_iff
#print axioms TwoAxisHelicoid.Paper.spinLogPolar_local_regular
