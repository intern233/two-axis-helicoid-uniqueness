import TwoAxisHelicoid.PaperSpinFourierSmoothReconstruction
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FunProp

noncomputable section
namespace TwoAxisHelicoid.Paper
open UnitAddTorus
open scoped ContDiff
abbrev SpinTorusAmbient := Fin 2 → ℂ
abbrev SpinTorusFamilyInput := ℝ × SpinTorusAmbient

def spinTorusAngles (x : SpinWienerTorus) : SpinTorusAmbient := fun j => fourier 1 (x j)

theorem spinTorusAngles_continuous : Continuous spinTorusAngles :=
  continuous_pi (fun j => (fourier 1).continuous.comp (continuous_apply j))

def spinTorusVelocity (i : Fin 2) (v : SpinTorusAmbient) : SpinTorusAmbient :=
  Pi.single i (2*(Real.pi : ℂ)*Complex.I*(v i))

theorem spinTorusVelocity_smooth (i : Fin 2) : ContDiff ℝ ∞ (spinTorusVelocity i) := by
  apply contDiff_pi.mpr
  intro j
  by_cases h : j=i
  · subst j
    simp only [spinTorusVelocity,Pi.single_eq_same]
    fun_prop
  · simp only [spinTorusVelocity,Pi.single_eq_of_ne h]
    exact contDiff_const

theorem spinTorusAngles_hasDerivAt (x : SpinWienerTorus) (i : Fin 2) (t : ℝ) :
    HasDerivAt (fun s => spinTorusAngles (x + spinTorusStep i s))
      (spinTorusVelocity i (spinTorusAngles (x+spinTorusStep i t))) t := by
  apply hasDerivAt_pi.mpr
  intro j
  by_cases h : j=i
  · subst j
    have hsum (s : ℝ) : fourier (1:ℤ) (x i + (s : UnitAddCircle)) =
        fourier (1:ℤ) (x i) * fourier (1:ℤ) (s : UnitAddCircle) := by
      simp [fourier_apply,AddCircle.toCircle_add]
    simp only [spinTorusAngles,Pi.add_apply,spinTorusVelocity,spinTorusStep,Pi.single_eq_same,hsum]
    have hd := (hasDerivAt_fourier (1:ℝ) 1 t).const_mul (fourier 1 (x i))
    convert hd using 1
    push_cast
    ring
  · simp only [spinTorusAngles,Pi.add_apply,spinTorusVelocity,spinTorusStep,Pi.single_eq_of_ne h,add_zero]
    exact hasDerivAt_const _ _

def spinTorusAmbientPartial (i : Fin 2) (F : SpinTorusFamilyInput → ℂ) (v : SpinTorusFamilyInput) : ℂ :=
  fderiv ℝ F v (0,spinTorusVelocity i v.2)

theorem spinTorusAmbientPartial_smooth {F : SpinTorusFamilyInput → ℂ} (hF : ContDiff ℝ ∞ F) (i : Fin 2) :
    ContDiff ℝ ∞ (spinTorusAmbientPartial i F) :=
  (hF.fderiv_right (m:=∞) (by simp)).clm_apply
    (contDiff_const.prodMk ((spinTorusVelocity_smooth i).comp contDiff_snd))

def spinTorusRestrict {F : SpinTorusFamilyInput → ℂ} (hF : Continuous F) (p : ℝ) : SpinWienerFunction :=
  ⟨fun x => F (p,spinTorusAngles x),hF.comp (continuous_const.prodMk spinTorusAngles_continuous)⟩

theorem spinTorusRestrict_continuous {F : SpinTorusFamilyInput → ℂ} (hF : Continuous F) :
    Continuous (spinTorusRestrict hF) := by
  let G : C(ℝ × SpinWienerTorus,ℂ) := ⟨fun p=> F (p.1,spinTorusAngles p.2),
    hF.comp (continuous_fst.prodMk (spinTorusAngles_continuous.comp continuous_snd))⟩
  exact G.curry.continuous

theorem spinTorusRestrict_partial {F : SpinTorusFamilyInput → ℂ} (hF : ContDiff ℝ ∞ F) (i : Fin 2) (p : ℝ) :
    SpinTorusPartial i (spinTorusRestrict hF.continuous p)
      (spinTorusRestrict (spinTorusAmbientPartial_smooth hF i).continuous p) := by
  apply spinTorusPartial_of_pointwise
  intro x t
  let h := (hasDerivAt_const t p).prodMk (spinTorusAngles_hasDerivAt x i t)
  exact ((hF.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t h

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinTorusRestrict_partial
