import TwoAxisHelicoid.PolarDiagonalMetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Basic

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set
open scoped ContDiff TwoAxisHelicoid.PlateauOperators

/-- The actual unit direction of a polar parameter. -/
def polarUnitDirection (θ : ℝ) : ℂ := Complex.exp ((θ:ℂ)*I)

@[simp] theorem polarUnitDirection_norm (θ : ℝ) : ‖polarUnitDirection θ‖=1 := by
  exact Complex.norm_exp_ofReal_mul_I θ

theorem polarUnitDirection_nonzero (θ : ℝ) : polarUnitDirection θ≠0 := by
  intro zero
  have normOne := polarUnitDirection_norm θ
  rw [zero,norm_zero] at normOne
  norm_num at normOne

theorem polarUnitDirection_smooth : ContDiff ℝ ∞ polarUnitDirection :=
  (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

theorem polarUnitDirection_derivative (θ : ℝ) :
    HasDerivAt polarUnitDirection (I*polarUnitDirection θ) θ := by
  change HasDerivAt (fun t : ℝ => Complex.exp ((t:ℂ)*I))
    (I*Complex.exp ((θ:ℂ)*I)) θ
  simpa [mul_comm] using
    ((Complex.ofRealCLM.hasFDerivAt (x := θ)).hasDerivAt.mul_const I).cexp

/-- Polar coordinates on the whole parameter plane, with signed radius. -/
def polarCartesian (z : ℂ) : ℂ := z.re • polarUnitDirection z.im

def polarTransverse (z : ℂ) : ℂ := I*polarUnitDirection z.im

theorem polarCartesian_smooth : ContDiff ℝ ∞ polarCartesian :=
  Complex.reCLM.contDiff.smul (polarUnitDirection_smooth.comp Complex.imCLM.contDiff)

theorem polarTransverse_smooth : ContDiff ℝ ∞ polarTransverse :=
  contDiff_const.mul (polarUnitDirection_smooth.comp Complex.imCLM.contDiff)

@[simp] theorem polarTransverse_norm (z : ℂ) : ‖polarTransverse z‖=1 := by
  simp [polarTransverse]

theorem polarTransverse_nonzero (z : ℂ) : polarTransverse z≠0 :=
  mul_ne_zero Complex.I_ne_zero (polarUnitDirection_nonzero z.im)

theorem polar_unit_transverse_inner (θ : ℝ) :
    inner ℝ (polarUnitDirection θ) (I*polarUnitDirection θ)=0 := by
  change (Inner.rclikeToReal ℂ ℂ).inner (polarUnitDirection θ) (I • polarUnitDirection θ)=0
  exact real_inner_I_smul_self (𝕜 := ℂ) (polarUnitDirection θ)

/-- Smooth angular scale before multiplication by the signed radius. -/
def polarAngularFactor (b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (z : ℂ) : ℝ :=
  Real.sqrt (b (polarCartesian z) (polarTransverse z) (polarTransverse z))

/-- The signed angular density extends smoothly through radius zero.
For positive radius this is the positive angular length coefficient. -/
def signedPolarDensity (b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (z : ℂ) : ℝ :=
  z.re*polarAngularFactor b z

theorem polarAngularFactor_positive {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (positive : ∀ z v, v≠0 → 0<b z v v) (z : ℂ) : 0<polarAngularFactor b z :=
  Real.sqrt_pos.mpr (positive _ _ (polarTransverse_nonzero z))

theorem polarAngularFactor_smooth {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (smooth : ContDiff ℝ ∞ b) (positive : ∀ z v, v≠0 → 0<b z v v) :
    ContDiff ℝ ∞ (polarAngularFactor b) := by
  let : NormedAddCommGroup (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  exact (((smooth.comp polarCartesian_smooth).clm_apply polarTransverse_smooth).clm_apply
    polarTransverse_smooth).sqrt (fun z => ne_of_gt (positive _ _ (polarTransverse_nonzero z)))

theorem signedPolarDensity_smooth {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (smooth : ContDiff ℝ ∞ b) (positive : ∀ z v, v≠0 → 0<b z v v) :
    ContDiff ℝ ∞ (signedPolarDensity b) :=
  Complex.reCLM.contDiff.mul (polarAngularFactor_smooth smooth positive)

theorem signedPolarDensity_positive {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (positive : ∀ z v, v≠0 → 0<b z v v) {z : ℂ} (radius : 0<z.re) :
    0<signedPolarDensity b z := mul_pos radius (polarAngularFactor_positive positive z)

@[simp] theorem signedPolarDensity_axis (b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (θ : ℝ) :
    signedPolarDensity b ((θ:ℂ)*I)=0 := by
  simp [signedPolarDensity,Complex.mul_re]

theorem polarAngularFactor_axis {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (origin : ∀ u v, b 0 u v=inner ℝ u v) (θ : ℝ) :
    polarAngularFactor b ((θ:ℂ)*I)=1 := by
  unfold polarAngularFactor
  have center : polarCartesian ((θ:ℂ)*I)=0 := by simp [polarCartesian,Complex.mul_re]
  rw [center,origin,real_inner_self_eq_norm_sq,polarTransverse_norm]
  norm_num

theorem signedPolarDensity_radial_derivative_at_origin
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (smooth : ContDiff ℝ ∞ b) (positive : ∀ z v, v≠0 → 0<b z v v)
    (origin : ∀ u v, b 0 u v=inner ℝ u v) (θ : ℝ) :
    fderiv ℝ (signedPolarDensity b) ((θ:ℂ)*I) 1=1 := by
  have factor := (polarAngularFactor_smooth smooth positive).differentiable (by simp)
  have derivative := (Complex.reCLM.hasFDerivAt.mul (factor ((θ:ℂ)*I)).hasFDerivAt).fderiv
  change fderiv ℝ (fun z : ℂ => z.re*polarAngularFactor b z) ((θ:ℂ)*I) 1=1
  calc
    _ = ((Complex.reCLM ((θ:ℂ)*I)) • fderiv ℝ (polarAngularFactor b) ((θ:ℂ)*I)+
        polarAngularFactor b ((θ:ℂ)*I) • Complex.reCLM) 1 :=
      congrArg (fun D : ℂ →L[ℝ] ℝ => D 1) derivative
    _ = 1 := by simp [polarAngularFactor_axis origin θ,Complex.mul_re]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.signedPolarDensity_radial_derivative_at_origin
