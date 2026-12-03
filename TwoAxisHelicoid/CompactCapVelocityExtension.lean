module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Abel

public section
namespace TwoAxisHelicoid
open Set MeasureTheory

/-- Extend a planar cap and its actual first derivative from a closed
interval. Continuity of the velocity is required only on the cap. -/
theorem compact_cap_velocity_extension (γ : ℝ → ℂ)
    (diff : ∀ s∈Icc (0:ℝ) 1, DifferentiableAt ℝ γ s)
    (cv : ContinuousOn (deriv γ) (Icc (0:ℝ) 1)) :
    ∃ η : ℝ → ℂ, ContDiff ℝ 1 η ∧
      ∀ s∈Icc (0:ℝ) 1, η s=γ s ∧ deriv η s=deriv γ s := by
  let clip (t : ℝ) := max 0 (min t 1)
  have cclip : Continuous clip := continuous_const.max (continuous_id.min continuous_const)
  have mem (t : ℝ) : clip t∈Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩
  let v := deriv γ ∘ clip
  have continuousV : Continuous v := cv.comp_continuous cclip mem
  have agrees (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : v t=deriv γ t := by
    simp only [v, Function.comp_apply,clip,min_eq_left ht.2,max_eq_right ht.1]
  let η (s : ℝ) := γ 0+∫ t in (0:ℝ)..s, v t
  have dη (s : ℝ) : HasDerivAt η (v s) s :=
    (continuousV.integral_hasStrictDerivAt 0 s).hasDerivAt.const_add _
  have d : deriv η=v := funext fun s => (dη s).deriv
  refine ⟨η,contDiff_one_iff_deriv.mpr ⟨fun s => (dη s).differentiableAt,by rwa [d]⟩,?_⟩
  intro s hs
  have inside (x : ℝ) (hx : x∈uIcc (0:ℝ) s) : x∈Icc (0:ℝ) 1 := by
    rw [uIcc_of_le hs.1] at hx
    exact ⟨hx.1,hx.2.trans hs.2⟩
  have int := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => (agrees x (inside x hx)).symm ▸ (diff x (inside x hx)).hasDerivAt)
    (continuousV.intervalIntegrable 0 s)
  exact ⟨by change γ 0+(∫ t in (0:ℝ)..s, v t)=γ s; rw [int]; abel,
    (dη s).deriv.trans (agrees s hs)⟩

end TwoAxisHelicoid
