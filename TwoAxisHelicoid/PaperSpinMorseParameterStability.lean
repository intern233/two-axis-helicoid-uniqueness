import TwoAxisHelicoid.PaperSpinLocalMorseTilt
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Filter Metric MeasureTheory InnerProductSpace
open scoped Topology ContDiff Gradient

variable {P A : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem spin_family_spatial_fderiv_smooth {F : P × ℂ → A} {w : P × ℂ} (sm : ContDiffAt ℝ ∞ F w) :
    ContDiffAt ℝ ∞ (fun v : P × ℂ =>fderiv ℝ (fun z=>F (v.1,z)) v.2) w := by
  have lift : ContDiffAt ℝ ∞ (fun s : (P × ℂ) × ℂ =>F (s.1.1,s.2)) (w,w.2) :=
    sm.comp _ ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  exact lift.fderiv contDiffAt_snd (by simp)

def spinFamilyGradient (F : P × ℂ → ℝ) (w : P × ℂ) : ℂ := gradient (fun z=>F (w.1,z)) w.2

theorem spin_family_gradient_smooth {F : P × ℂ → ℝ} {w : P × ℂ} (sm : ContDiffAt ℝ ∞ F w) :
    ContDiffAt ℝ ∞ (spinFamilyGradient F) w :=
  (toDual ℝ ℂ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp w (spin_family_spatial_fderiv_smooth sm)

def spinMorseParameterGood (F : P × ℂ → ℝ) (K : Set ℂ) : Set P :=
  {p | ∀ z∈K,spinFamilyGradient F (p,z)=0 → (fderiv ℝ (fun t=>spinFamilyGradient F (p,t)) z).det≠0}

/-- The Morse condition on a fixed compact chart core is open in every
jointly smooth normed parameter family. -/
theorem spinMorseParameterGood_isOpen {F : P × ℂ → ℝ} {K : Set ℂ} (compact : IsCompact K)
    (sm : ∀ p z,z∈K → ContDiffAt ℝ ∞ F (p,z)) : IsOpen (spinMorseParameterGood F K) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp compact
  let g (u : P × K) := spinFamilyGradient F (u.1,u.2.1)
  let d (u : P × K) := (fderiv ℝ (fun z=>spinFamilyGradient F (u.1,z)) u.2.1).det
  have inc : Continuous (fun u : P × K=>(u.1,u.2.1)) := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have cg : Continuous g := continuous_iff_continuousAt.mpr (fun u=>
    (spin_family_gradient_smooth (sm u.1 u.2.1 u.2.2)).continuousAt.comp_of_eq (inc.continuousAt (x:=u)) rfl)
  have cd : Continuous d := continuous_iff_continuousAt.mpr (fun u=>
    ContinuousLinearMap.continuous_det.continuousAt.comp
      ((spin_family_spatial_fderiv_smooth (spin_family_gradient_smooth (sm u.1 u.2.1 u.2.2))).continuousAt.comp_of_eq (inc.continuousAt (x:=u)) rfl))
  let B : Set (P × K) := {u | g u=0}∩{u | d u=0}
  have closed : IsClosed (Prod.fst '' B) := isClosedMap_fst_of_compactSpace B ((isClosed_eq cg continuous_const).inter (isClosed_eq cd continuous_const))
  have eq : spinMorseParameterGood F K=(Prod.fst '' B)ᶜ := by
    ext p
    constructor
    · rintro h ⟨⟨p',z⟩,⟨zero,bad⟩,rfl⟩
      exact h z.1 z.2 zero bad
    · intro avoid z hz zero bad
      exact avoid ⟨⟨p,⟨z,hz⟩⟩,⟨zero,bad⟩,rfl⟩
  rw [eq]
  exact closed.isOpen_compl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinMorseParameterGood_isOpen
