import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TwoAxisHelicoid.PaperFirstContactWithAConicalSideCannotPrecedeTheAngleForcedByTheLogarithmicDerivativeOfTrueConsecutiveSheetSeparation
noncomputable section
namespace TwoAxisHelicoid
open Set Filter
open scoped Topology
/-- Data along the radius exp L up to contact with a side of the physical cone. The initial turn fits in half the available cone and the last consecutive difference is only used where both values exist. -/
structure CMFirstConicalContact (h : ℝ → ℝ) (P b Q L : ℝ) : Prop where
  endpoint : 0 ≤ b
  center : ∀ θ ∈ Icc 0 P, θ ≤ b → |h θ| ≤ Q * Real.exp L
  wall : 2 * Q * Real.exp L ≤ |h b|
  positive : ∀ θ ∈ Icc 0 (b-P), 0 < h θ-h (θ+P)
  smooth : ∀ θ ∈ Icc 0 (b-P), DifferentiableAt ℝ (fun t => h t-h (t+P)) θ
  rate : ∀ θ ∈ Icc 0 (b-P), deriv (fun t => h t-h (t+P)) θ ≤ (1/8) * (h θ-h (θ+P))

/-- Uniform advancement at every large radius and every first actual side contact. The only extra smallness requested is on the already protected part of the angle (or just at zero for the first step); the proof excludes a putative early side wall by summing genuine sheet separations up to that wall. -/
theorem at_large_physical_radius_a_first_conical_side_contact_lies_one_full_logarithmic_unit_past_the_previous_angular_width
    {P Q A H : ℝ} (period : 0 < P) (margin : 0 < Q) (A0 : 0 ≤ A) (H0 : 0 ≤ H) :
    ∀ᶠ L : ℝ in atTop, ∀ {h : ℝ → ℝ} {b : ℝ}, CMFirstConicalContact h P b Q L →
    (∀ θ ∈ Icc 0 (b-P), θ ≤ max 0 ((A-1)*L) → h θ-h (θ+P) ≤ H * Real.exp (L/4)) →
    (A+1)*L < b := by
  let D := ((A+1)/P)*H
  have rate : Tendsto (fun x:ℝ => D * (x * Real.exp (-(1/2)*x))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1/2) (by norm_num)).const_mul D
  filter_upwards [eventually_gt_atTop (0:ℝ),rate.eventually_lt_const margin] with L lp small
  intro h b slice central
  by_contra! early
  let K := max 0 ((A-1)*L)
  have K0 : 0 ≤ K := le_max_left _ _
  have WG : 0 ≤ H*Real.exp (L/4) := mul_nonneg H0 (Real.exp_pos _).le
  have bound := a_real_angular_slice_of_an_ordered_conical_multigraph_at_its_first_side_contact_obeys_a_total_height_bound_from_central_separation period slice.endpoint K0 WG (by norm_num : 0 ≤ (1/8:ℝ)) slice.center slice.positive slice.smooth slice.rate central
  have width : max (b-P-K) 0 ≤ 2*L := by
    apply max_le
    · have k : (A-1)*L ≤ K := le_max_right _ _
      nlinarith only [k,early,period]
    · positivity
  have fac : Real.exp ((1/8)*max (b-P-K) 0) ≤ Real.exp (L/4) := by
    apply Real.exp_le_exp.mpr
    linarith only [width]
  have sum : b/P * (H*Real.exp (L/4)*Real.exp ((1/8)*max (b-P-K) 0)) ≤
      (A+1)*L/P * (H*Real.exp (L/4)*Real.exp (L/4)) := by
    exact mul_le_mul (div_le_div_of_nonneg_right early period.le) (mul_le_mul_of_nonneg_left fac WG) (mul_nonneg WG (Real.exp_pos _).le) (div_nonneg (mul_nonneg (by linarith) lp.le) period.le)
  have id : (A+1)*L/P * (H*Real.exp (L/4)*Real.exp (L/4)) =
      D*(L*Real.exp (-(1/2)*L))*Real.exp L := by
    dsimp only [D]
    have eq : Real.exp (-(1/2)*L)*Real.exp L=Real.exp (L/4)*Real.exp (L/4) := by rw [←Real.exp_add,←Real.exp_add];congr 1;ring
    linear_combination -((A+1)/P*H*L)*eq
  have m := mul_lt_mul_of_pos_right small (Real.exp_pos L)
  have side := slice.wall
  rw [id] at sum
  linarith only [sum,m,bound,side]
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.at_large_physical_radius_a_first_conical_side_contact_lies_one_full_logarithmic_unit_past_the_previous_angular_width
