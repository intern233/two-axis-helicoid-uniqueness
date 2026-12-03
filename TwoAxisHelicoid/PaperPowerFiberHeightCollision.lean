import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact

open Set Metric Complex
namespace TwoAxisHelicoid.Paper
/-- A continuous height on a full circle cannot separate every sheet of a nontrivial power. -/
theorem power_fiber_height_collision {m : ℕ} (hm : 1 < m) {r : ℝ} (hr : 0 < r)
    {h : ℂ → ℝ} (hc : ContinuousOn h (sphere 0 r)) :
    ∃ z w : ℂ, z ≠ w ∧ ‖z‖ = r ∧ ‖w‖ = r ∧ z ^ m = w ^ m ∧ h z = h w := by
  let ζ := exp (2 * (Real.pi : ℂ) * I / m)
  have prim : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m (by omega)
  have hp := prim.pow_eq_one
  have hz : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hp (by omega)
  have hn : ζ ≠ 1 := by
    intro e
    have hd := prim.dvd_of_pow_eq_one 1 (by simp [e])
    exact hm.not_ge (Nat.le_of_dvd (by decide) hd)
  let a : Circle := ⟨ζ, mem_sphere_zero_iff_norm.mpr hz⟩
  let p : Circle → ℂ := fun t => (r : ℂ) * (t : ℂ)
  have pn (t : Circle) : ‖p t‖ = r := by simp [p, abs_of_pos hr]
  have pc : Continuous p := continuous_const.mul continuous_subtype_val
  let H : Circle → ℝ := h ∘ p
  have hH : Continuous H := hc.comp_continuous pc (fun t => mem_sphere_zero_iff_norm.mpr (pn t))
  obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Circle).Nonempty) hH.continuousOn
  obtain ⟨v, _, hv⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty : (univ : Set Circle).Nonempty) hH.continuousOn
  have hc' : Continuous (fun t : Circle => H (a * t)) := hH.comp (continuous_const.mul continuous_id)
  obtain ⟨t, ht⟩ := intermediate_value_univ₂ hH hc' (hu (mem_univ (a * u))) (hv (mem_univ (a * v)))
  have e (t : Circle) : p (a * t) = ζ * p t := by
    simp only [p, Circle.coe_mul]
    change (r : ℂ) * (ζ * (t : ℂ)) = ζ * ((r : ℂ) * (t : ℂ))
    ring
  refine ⟨p t, p (a * t), ?_, pn _, pn _, ?_, ht⟩
  · intro he
    have ne : p t ≠ 0 := norm_pos_iff.mp ((pn t).symm ▸ hr)
    have eq : (1 : ℂ) * p t = ζ * p t := by simpa [e] using he
    exact hn (mul_right_cancel₀ ne eq).symm
  · rw [e, mul_pow ζ (p t), hp, one_mul]
end TwoAxisHelicoid.Paper
