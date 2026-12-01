import TwoAxisHelicoid.CompactIntervalDerivative
import TwoAxisHelicoid.SmoothRadialDivision
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Metric MeasureTheory Complex
open scoped Topology Interval ContDiff

/-- The actual Cartesian parameter `(r,θ) ↦ r+θ I` used to integrate
an angular metric density. -/
def polarParameterCLM : (ℝ × ℝ) →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap

@[simp] theorem polarParameterCLM_apply (r θ : ℝ) :
    polarParameterCLM (r,θ)=(r:ℂ)+(θ:ℂ)*I := by
  exact Complex.equivRealProdCLM_symm_apply (r,θ)

def polarLength (j : ℂ → ℝ) (r : ℝ) : ℝ :=
  ∫ θ in (0:ℝ)..2*Real.pi, j (polarParameterCLM (r,θ))

def radialPartial (j : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ j z 1

theorem radialPartial_smooth {j : ℂ → ℝ} (smooth : ContDiff ℝ ∞ j) :
    ContDiff ℝ ∞ (radialPartial j) :=
  (contDiff_infty_iff_fderiv.mp smooth).2.clm_apply contDiff_const

theorem polarLength_smooth {j : ℂ → ℝ} (smooth : ContDiff ℝ ∞ j) :
    ContDiff ℝ ∞ (polarLength j) :=
  smooth_compact_parameter_integral (smooth.comp polarParameterCLM.contDiff) 0 (2*Real.pi)

theorem polarLength_derivative {j : ℂ → ℝ} (smooth : ContDiff ℝ ∞ j) (r : ℝ) :
    HasDerivAt (polarLength j) (polarLength (radialPartial j) r) r := by
  let F : ℝ × ℝ → ℝ := j ∘ polarParameterCLM
  have smoothF : ContDiff ℝ ∞ F := smooth.comp polarParameterCLM.contDiff
  let D := fun θ : ℝ => (fderiv ℝ F (r,θ)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)
  have continuousD : Continuous D :=
    (((contDiff_infty_iff_fderiv.mp smoothF).2).continuous.comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  have derivative := (compact_interval_integral_hasFDerivAt
    (smoothF.of_le (by simp)) 0 (2*Real.pi) r).hasDerivAt
  have partialValue (θ : ℝ) : D θ 1=radialPartial j (polarParameterCLM (r,θ)) := by
    have chain : fderiv ℝ F (r,θ)=
        (fderiv ℝ j (polarParameterCLM (r,θ))).comp polarParameterCLM :=
      (((smooth.differentiable (by simp)) _).hasFDerivAt.comp (r,θ)
        polarParameterCLM.hasFDerivAt).fderiv
    change (fderiv ℝ F (r,θ)) ((ContinuousLinearMap.inl ℝ ℝ ℝ) 1)=_
    rw [chain]
    simp [radialPartial,ContinuousLinearMap.comp_apply]
  have value : (∫ θ in (0:ℝ)..2*Real.pi,D θ) 1=polarLength (radialPartial j) r := by
    rw [ContinuousLinearMap.intervalIntegral_apply (continuousD.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr (fun θ _ => partialValue θ)
  rw [value] at derivative
  exact derivative

theorem polarLength_initial {j : ℂ → ℝ}
    (atOrigin : ∀ θ : ℝ,j ((θ:ℂ)*I)=0) : polarLength j 0=0 := by
  simp [polarLength,atOrigin]

theorem polarLength_initial_derivative {j : ℂ → ℝ}
    (initial : ∀ θ : ℝ,fderiv ℝ j ((θ:ℂ)*I) 1=1) :
    polarLength (radialPartial j) 0=2*Real.pi := by
  simp [polarLength,radialPartial,initial]

/-- Actual angular integration supplies the two derivatives and both
initial data used by the scalar radial stability estimate. -/
theorem polarLength_second_derivative_data {j : ℂ → ℝ}
    (smooth : ContDiff ℝ ∞ j)
    (atOrigin : ∀ θ : ℝ,j ((θ:ℂ)*I)=0)
    (initial : ∀ θ : ℝ,fderiv ℝ j ((θ:ℂ)*I) 1=1) :
    (∀ r,HasDerivAt (polarLength j) (polarLength (radialPartial j) r) r) ∧
    (∀ r,HasDerivAt (polarLength (radialPartial j))
      (polarLength (radialPartial (radialPartial j)) r) r) ∧
    Continuous (polarLength (radialPartial (radialPartial j))) ∧
    polarLength j 0=0 ∧ polarLength (radialPartial j) 0=2*Real.pi :=
  ⟨polarLength_derivative smooth,polarLength_derivative (radialPartial_smooth smooth),
    (polarLength_smooth (radialPartial_smooth (radialPartial_smooth smooth))).continuous,
    polarLength_initial atOrigin,polarLength_initial_derivative initial⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.polarLength_second_derivative_data
