import TwoAxisHelicoid.MeromorphicHeightPowerCoordinate
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Filter Set Topology

private def polarDerivativeUnit (m : ℕ) (A : ℂ → ℂ) (z : ℂ) : ℂ :=
  (m : ℂ)*A z-z*deriv A z

private theorem polarDerivativeUnit_analytic {A : ℂ → ℂ} {z : ℂ}
    (an : AnalyticAt ℂ A z) (m : ℕ) : AnalyticAt ℂ (polarDerivativeUnit m A) z :=
  (analyticAt_const.mul an).sub (analyticAt_id.mul an.deriv)

/-- Differentiate the actual exterior polar expression, with a holomorphic
coefficient depending on the inverted physical height. -/
private theorem exterior_polar_deriv (n : ℕ) (A : ℂ → ℂ) {w : ℂ} (nw : w ≠ 0)
    (an : DifferentiableAt ℂ A w⁻¹) :
    HasDerivAt (fun u : ℂ => u^(n+1) * A u⁻¹)
      (w^n * polarDerivativeUnit (n+1) A w⁻¹) w := by
  have d := ((hasDerivAt_pow (n+1) w).mul
    (an.hasDerivAt.comp w ((hasDerivAt_id w).inv nw)))
  convert d using 1
  · rfl
  · simp only [polarDerivativeUnit,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,Function.comp_apply,id_eq,pow_succ]
    field_simp
    ring

/-- Near infinity a logarithmic Gauss pole of order n+2 forces the leading
orders n+1 and n of its first two derivatives, in the original univalent
height variable. Both leading units are recorded at the same puncture. -/
theorem exterior_higher_pole_derivative_units {G : ℂ → ℂ} (n : ℕ)
    (mer : MeromorphicAt (fun z : ℂ => G z⁻¹) 0)
    (order : meromorphicOrderAt (fun z : ℂ => G z⁻¹) 0 = (-(n+2 : ℕ) : ℤ)) :
    ∃ A B C : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ A 0 ≠ 0 ∧ AnalyticAt ℂ B 0 ∧
      AnalyticAt ℂ C 0 ∧ B 0 = (n+2 : ℂ)*A 0 ∧ C 0 = (n+1 : ℂ)*B 0 ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), G z⁻¹ = (z⁻¹)^(n+2)*A z ∧
        deriv G z⁻¹ = (z⁻¹)^(n+1)*B z ∧ deriv (deriv G) z⁻¹ = (z⁻¹)^n*C z := by
  obtain ⟨A,an,unit,germ⟩ := (meromorphicOrderAt_eq_int_iff mer).mp order
  let B := polarDerivativeUnit (n+2) A
  let C := polarDerivativeUnit (n+1) B
  have ab : AnalyticAt ℂ B 0 := polarDerivativeUnit_analytic an _
  have ac : AnalyticAt ℂ C 0 := polarDerivativeUnit_analytic ab _
  refine ⟨A,B,C,an,unit,ab,ac,by simp [B,polarDerivativeUnit],by simp [C,polarDerivativeUnit],?_⟩
  have first : ∀ᶠ z in 𝓝[≠] (0 : ℂ), G z⁻¹ = (z⁻¹)^(n+2)*A z := by
    filter_upwards [germ] with z hz
    simp only [sub_zero] at hz
    change G z⁻¹ = z ^ (-(↑(n+2 : ℕ) : ℤ)) • A z at hz
    simpa only [zpow_neg,zpow_natCast,inv_pow,smul_eq_mul] using hz
  have derivativeGerm (k : ℕ) (U V : ℂ → ℂ) (au : AnalyticAt ℂ U 0)
      (h : ∀ᶠ z in 𝓝[≠] (0:ℂ), V z⁻¹ = (z⁻¹)^(k+1)*U z) :
      ∀ᶠ z in 𝓝[≠] (0:ℂ), deriv V z⁻¹ = (z⁻¹)^k * polarDerivativeUnit (k+1) U z := by
    filter_upwards [eventually_eventually_nhdsWithin.2 h,au.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z near az nz
    have hn : z ≠ 0 := nz
    have nearby : ∀ᶠ u in 𝓝 z, V u⁻¹ = (u⁻¹)^(k+1)*U u :=
      (nhdsWithin_eq_nhds.mpr (isOpen_compl_singleton.mem_nhds hn)) ▸ near
    have tend : Tendsto (fun u : ℂ => u⁻¹) (𝓝 z⁻¹) (𝓝 z) := by
      simpa using (continuousAt_inv₀ (inv_ne_zero hn)).tendsto
    have agree : V =ᶠ[𝓝 z⁻¹] (fun u : ℂ => u^(k+1)*U u⁻¹) := by
      change ∀ᶠ u in 𝓝 z⁻¹, V u = u^(k+1)*U u⁻¹
      simpa only [inv_inv] using tend.eventually nearby
    rw [agree.deriv_eq]
    simpa using (exterior_polar_deriv k U (inv_ne_zero hn) (by simpa using az.differentiableAt)).deriv
  have firstD := derivativeGerm (n+1) A G an first
  exact first.and (firstD.and (derivativeGerm n B (deriv G) ab firstD))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.exterior_higher_pole_derivative_units
