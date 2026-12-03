import TwoAxisHelicoid.MeromorphicHeightPowerCoordinate
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

open Complex Filter Set
open scoped Topology
namespace TwoAxisHelicoid.Paper

/-- A real C¹ unit in front of a complex pole can be absorbed in a real local coordinate.
This allows the coefficient to depend on the complex conjugate, as a horizontal projection does. -/
theorem real_unit_pole_power_coordinate {A H : ℂ → ℂ} {m : ℕ} (hm : 0 < m)
    (ha : ContDiffAt ℝ 1 A 0) (ha0 : A 0 ≠ 0)
    (hg : ∀ᶠ z in 𝓝[≠] (0 : ℂ), H z = A z / z ^ m) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, 0 ∈ e.source ∧ e 0 = 0 ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), H z = ((e z) ^ m)⁻¹ := by
  let root := fun x : ℂ => exp (-(log (x / A 0) + log (A 0)) / (m : ℂ))
  have sl : A 0 / A 0 ∈ slitPlane := by rw [div_self ha0]; exact one_mem_slitPlane
  have ar : AnalyticAt ℂ root (A 0) :=
    analyticAt_cexp.comp ((((analyticAt_id.div analyticAt_const ha0).clog sl).add analyticAt_const).neg.div_const)
  let v := root ∘ A
  have av : ContDiffAt ℝ 1 v 0 :=
    ((ar.contDiffAt : ContDiffAt ℂ 1 root (A 0)).restrict_scalars ℝ).comp 0 ha
  have nv : v 0 ≠ 0 := exp_ne_zero _
  have nth {z : ℂ} (hu : A z ≠ 0) : v z ^ m = (A z)⁻¹ := by
    have hn : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    change exp (-(log (A z / A 0) + log (A 0)) / (m : ℂ)) ^ m = _
    rw [← Complex.exp_nat_mul, show (m : ℂ) * (-(log (A z / A 0) + log (A 0)) / (m : ℂ)) =
        -(log (A z / A 0) + log (A 0)) by field_simp, Complex.exp_neg, Complex.exp_add,
      Complex.exp_log (div_ne_zero hu ha0), Complex.exp_log ha0, div_mul_cancel₀ _ ha0]
  let f := fun z : ℂ => z * v z
  let D : ℂ →L[ℝ] ℂ := v 0 • ContinuousLinearMap.id ℝ ℂ
  have hd : HasStrictFDerivAt f D 0 := by
    simpa only [id_eq, zero_smul, zero_add] using!
      (hasStrictFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).mul (av.hasStrictFDerivAt (by decide))
  have act (w : ℂ) : D w = v 0 * w := rfl
  have bij : Function.Bijective D := by
    constructor
    · intro x y h
      exact mul_left_cancel₀ nv ((act x).symm.trans (h.trans (act y)))
    · intro y
      exact ⟨y / v 0, by rw [act]; field_simp⟩
  let E : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr bij.1) (LinearMap.range_eq_top.mpr bij.2)
  have he : HasStrictFDerivAt f (E : ℂ →L[ℝ] ℂ) 0 := hd
  let e := he.toOpenPartialHomeomorph f
  have eapply (z : ℂ) : e z = f z := rfl
  refine ⟨e, he.mem_toOpenPartialHomeomorph_source, by rw [eapply]; exact zero_mul _, ?_⟩
  filter_upwards [hg, (ha.continuousAt.eventually_ne ha0).filter_mono nhdsWithin_le_nhds] with z hz hu
  rw [hz, eapply, show f z = z * v z from rfl, mul_pow, nth hu, mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
end TwoAxisHelicoid.Paper
