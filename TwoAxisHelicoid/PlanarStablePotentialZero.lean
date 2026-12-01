import TwoAxisHelicoid.PlanarPositivePotentialInstability
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.Algebra.Group.ContinuousDiv

set_option autoImplicit false

namespace TwoAxisHelicoid
open Set MeasureTheory Function
open scoped ContDiff

local instance : (volume : Measure (ℝ × ℝ)).IsAddRightInvariant := by
  rw [Measure.volume_eq_prod]
  exact Measure.prod.instIsAddRightInvariant (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))

theorem planarQuadraticEnergy_translate_vector {W v : ℝ × ℝ → ℝ}
    (smooth : ContDiff ℝ ∞ v) (a : ℝ × ℝ) :
    planarQuadraticEnergy W (fun p => v (p-a))=
      planarQuadraticEnergy (fun p => W (p+a)) v := by
  have derivative (p : ℝ × ℝ) :
      fderiv ℝ (fun q => v (q-a)) p=fderiv ℝ v (p-a) := by
    have h := (((smooth.differentiable (by simp)) (p-a)).hasFDerivAt.comp p
      ((hasFDerivAt_id p).sub_const a)).fderiv
    simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using h
  unfold planarQuadraticEnergy
  simp_rw [derivative]
  have integral := integral_sub_right_eq_self (μ := volume)
    (fun p : ℝ × ℝ => (fderiv ℝ v p (1,0))^2+(fderiv ℝ v p (0,1))^2-W (p+a)*v p^2) a
  simpa only [sub_add_cancel] using integral

/-- A nonzero nonnegative planar potential cannot have nonnegative
Jacobi energy on every smooth compact test. The translation is performed
on the actual test and its Lebesgue integral. -/
theorem stable_nonnegative_planar_potential_zero {W : ℝ × ℝ → ℝ}
    (continuousW : Continuous W) (nonnegative : ∀ p, 0≤W p)
    (stable : ∀ v : ℝ × ℝ → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      0≤planarQuadraticEnergy W v) : ∀ p, W p=0 := by
  intro p
  by_contra nonzero
  have positive : 0<W p := lt_of_le_of_ne (nonnegative p) (Ne.symm nonzero)
  obtain ⟨v,smooth,compact,negative⟩ := exists_planar_general_potential_negative_direction
    (W := fun q : ℝ × ℝ => W (q+p))
    (continuousW.comp (continuous_id.add continuous_const))
    (fun q => nonnegative (q+p)) (by simpa only [zero_add] using positive)
  have shifted : ContDiff ℝ ∞ (fun q => v (q-p)) := smooth.comp (contDiff_id.sub contDiff_const)
  have shiftedCompact : HasCompactSupport (fun q => v (q-p)) :=
    compact.comp_homeomorph (Homeomorph.subRight p)
  have nonnegativeEnergy := stable _ shifted shiftedCompact
  rw [planarQuadraticEnergy_translate_vector smooth p] at nonnegativeEnergy
  exact negative.not_ge nonnegativeEnergy

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.stable_nonnegative_planar_potential_zero
