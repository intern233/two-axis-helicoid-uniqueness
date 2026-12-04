import TwoAxisHelicoid.PaperSpinBeltramiContinuousPrimitive
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Tactic.Linarith

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped NNReal

abbrev SpinSmallBeltrami := {a : SpinWienerSeries // ‖a‖ < (1:ℝ)/8}

theorem spinSmallBeltrami_norm_lt_one (a : SpinSmallBeltrami) : ‖a.1‖ < 1 :=
  a.2.trans (by norm_num)

theorem spinSmallBeltrami_solution_bound (a : SpinSmallBeltrami) : 2 * ‖spinBeltramiSolution a.1‖ ≤ 1/2 := by
  let b := spinBeltramiSolution a.1
  have h : b = a.1 + spinBeltramiIteration a.1 b := spinBeltramiSolution_eq (spinSmallBeltrami_norm_lt_one a)
  have h' := norm_add_le a.1 (spinBeltramiIteration a.1 b)
  rw [←h] at h'
  have hop := (spinBeltramiIteration a.1).le_opNorm b
  have hA := a.2.le
  have hprod := mul_le_mul_of_nonneg_right ((spinBeltramiIteration_norm a.1).trans hA) (norm_nonneg b)
  change 2 * ‖b‖ ≤ 1/2
  linarith

theorem spinSmallBeltrami_approximates (a : SpinSmallBeltrami) :
    ApproximatesLinearOn (spinPlaneBeltramiCoordinate a.1) (ContinuousLinearEquiv.refl ℝ ℂ : ℂ →L[ℝ] ℂ) univ (1/2) := by
  apply ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith.mpr
  have heq : spinPlaneBeltramiCoordinate a.1 - (fun z : ℂ => (ContinuousLinearEquiv.refl ℝ ℂ) z) =
      spinPlanePrimitive (spinBeltramiSolution a.1) := by
    funext z
    change (z + _)-z=_
    abel
  change LipschitzOnWith _ (spinPlaneBeltramiCoordinate a.1 - (fun z : ℂ => (ContinuousLinearEquiv.refl ℝ ℂ) z)) _
  rw [heq]
  apply (spinPlanePrimitive_lipschitz _).lipschitzOnWith.weaken
  exact_mod_cast spinSmallBeltrami_solution_bound a

def spinSmallBeltramiHomeomorph (a : SpinSmallBeltrami) : ℂ ≃ₜ ℂ :=
  ApproximatesLinearOn.toHomeomorph (f' := ContinuousLinearEquiv.refl ℝ ℂ) (spinPlaneBeltramiCoordinate a.1) (spinSmallBeltrami_approximates a) <|
    Or.inr (by change (1/2 : ℝ≥0) < ‖ContinuousLinearMap.id ℝ ℂ‖₊⁻¹; rw [ContinuousLinearMap.nnnorm_id]; norm_num)

@[simp] theorem spinSmallBeltramiHomeomorph_apply (a : SpinSmallBeltrami) (z : ℂ) :
    spinSmallBeltramiHomeomorph a z = spinPlaneBeltramiCoordinate a.1 z := rfl

theorem spinSmallBeltramiHomeomorph_joint :
    Continuous (fun p : SpinSmallBeltrami × ℂ => spinSmallBeltramiHomeomorph p.1 p.2) := by
  have h : Continuous (fun a : SpinSmallBeltrami => spinBeltramiSolution a.1) := continuous_iff_continuousAt.mpr
    (fun a => (spinBeltramiSolution_continuousAt (spinSmallBeltrami_norm_lt_one a)).comp continuous_subtype_val.continuousAt)
  exact continuous_snd.add (spinPlanePrimitive_jointContinuous.comp ((h.comp continuous_fst).prodMk continuous_snd))

theorem spinSmallBeltramiHomeomorph_inverse_bound (a : SpinSmallBeltrami) (x y : ℂ) :
    dist x y ≤ 2 * dist (spinSmallBeltramiHomeomorph a x) (spinSmallBeltramiHomeomorph a y) := by
  have h := spinSmallBeltrami_approximates a x trivial y trivial
  change ‖spinSmallBeltramiHomeomorph a x - spinSmallBeltramiHomeomorph a y - (x-y)‖ ≤ ((1/2 : ℝ≥0) : ℝ)*‖x-y‖ at h
  have ht := norm_sub_le (spinSmallBeltramiHomeomorph a x - spinSmallBeltramiHomeomorph a y)
    (spinSmallBeltramiHomeomorph a x - spinSmallBeltramiHomeomorph a y - (x-y))
  rw [sub_sub_cancel] at ht
  rw [dist_eq_norm,dist_eq_norm]
  push_cast at h
  linarith

theorem spinSmallBeltramiHomeomorph_inverse_joint :
    Continuous (fun p : SpinSmallBeltrami × ℂ => (spinSmallBeltramiHomeomorph p.1).symm p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let x := (spinSmallBeltramiHomeomorph p.1).symm p.2
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h : Continuous (fun q : SpinSmallBeltrami × ℂ => (2 : ℝ) * dist q.2 (spinSmallBeltramiHomeomorph q.1 x)) :=
    continuous_const.mul (continuous_snd.dist (spinSmallBeltramiHomeomorph_joint.comp (continuous_fst.prodMk continuous_const)))
  have hp : (2 : ℝ) * dist p.2 (spinSmallBeltramiHomeomorph p.1 x) = 0 := by simp [x]
  apply squeeze_zero (fun _ => dist_nonneg) _ (hp ▸ h.continuousAt.tendsto)
  intro q
  simpa only [Homeomorph.apply_symm_apply] using spinSmallBeltramiHomeomorph_inverse_bound q.1 ((spinSmallBeltramiHomeomorph q.1).symm q.2) x

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinSmallBeltramiHomeomorph_inverse_joint
