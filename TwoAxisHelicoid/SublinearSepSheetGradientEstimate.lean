import TwoAxisHelicoid.SublinearSepSheetGradientLaplace
import TwoAxisHelicoid.SublinearSepSheetGradientConformal
import TwoAxisHelicoid.SublinearSeparationGradient

/-!
# The linear gradient estimate between two minimal graphs

`sublinear_sep_sheet_grad_estimate` proves the hypothesis
`SublinearSepSheetGradientEstimate C` of `SublinearSeparationGradient` for the
explicit universal constant `C = sublinearSepSheetGradientConstant`: for two
ordered smooth minimal graphs `v₁ < v₂` over `D_r(0)` with slopes at most `1/2`,

`|∇(v₂ - v₁)(0)| ≤ C (v₂ - v₁)(0) / r`.

Proof.

1. `minimal_graph_actual_conformal_disk` gives a conformal harmonic
   parametrization `X = euclideanGraph v₁ ∘ φ` of the graph of `v₁` over
   `D_{r/128}(0)` (parameter disk), with `φ 0 = 0`,
   `φ(D_{r/128}) ⊆ D_{r/4}` and Gauss value `‖G‖ ≤ 6`.
2. In this chart `f = v₁ ∘ φ - v₂ ∘ φ` satisfies `|Δf| ≤ K |∇f|` with
   `K = 96 (37/2)³ · 86016 / r` (`sublinear_sep_sheet_grad_pointwise`, using
   the Hessian entries of `v₂` bounded through Heinz's estimate on
   `D_{3r/4}(φ ζ)`, `sublinear_sep_sheet_grad_hessian_entries`).
3. Harnack (`minimal_graph_separation_harnack` on `D_{r/2}`) bounds
   `|f| = v₂ ∘ φ - v₁ ∘ φ ≤ C_H (v₂ - v₁)(0)` on the parameter disk.
4. The interior estimate `sublinear_sep_sheet_grad_laplace_interior` gives
   `(r/128) |∇f(0)| ≤ Ψ(κ₀) C_H (v₂ - v₁)(0)` with `κ₀ = K r / 128`.
5. `Dφ(0)` is invertible with `‖k‖² ≤ 5 ‖Dφ(0) k‖²`
   (`sublinear_sep_sheet_grad_null_lower`), so
   `|∇(v₂ - v₁)(0)|² ≤ 10 |∇f(0)|²`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped ContDiff Topology

/-- `κ₀ = 96 (37/2)³ · 672`, the value of `K · (r/128)` in the chart. -/
def sublinearSepSheetGradChartConstant : ℝ := 96 * (37 / 2) ^ 3 * 672

/-- **The universal constant** of the linear estimate between the sheets:
`C = 512 Ψ(κ₀) C_H`, with `Ψ = sublinearSepSheetGradLaplaceConstant` and
`C_H = minimalGraphSeparationHarnackConstant`. -/
def sublinearSepSheetGradientConstant : ℝ :=
  512 * sublinearSepSheetGradLaplaceConstant sublinearSepSheetGradChartConstant *
    minimalGraphSeparationHarnackConstant

theorem sublinearSepSheetGradientConstant_pos : 0 < sublinearSepSheetGradientConstant := by
  have h1 := sublinearSepSheetGradLaplaceConstant_pos
    (κ := sublinearSepSheetGradChartConstant)
    (by unfold sublinearSepSheetGradChartConstant; norm_num)
  have h2 : 0 < minimalGraphSeparationHarnackConstant := planarHarnackConstant_pos _ _
  unfold sublinearSepSheetGradientConstant
  positivity

/-- **The linear estimate between the sheets** (`SublinearSepSheetGradientEstimate`),
with the explicit universal constant `sublinearSepSheetGradientConstant`. -/
theorem sublinear_sep_sheet_grad_estimate :
    SublinearSepSheetGradientEstimate sublinearSepSheetGradientConstant := by
  intro v₁ v₂ r hr data
  have sm₁ : ∀ x ∈ ball (0 : ℂ) r, ContDiffAt ℝ ∞ v₁ x := fun x hx => (data x hx).1
  have sm₂ : ∀ x ∈ ball (0 : ℂ) r, ContDiffAt ℝ ∞ v₂ x := fun x hx => (data x hx).2.1
  have mi₁ : ∀ x ∈ ball (0 : ℂ) r, MinimalGraphEquation v₁ x := fun x hx => (data x hx).2.2.1
  have mi₂ : ∀ x ∈ ball (0 : ℂ) r, MinimalGraphEquation v₂ x := fun x hx => (data x hx).2.2.2.1
  have sl₁ : ∀ x ∈ ball (0 : ℂ) r, fderiv ℝ v₁ x 1 ^ 2 + fderiv ℝ v₁ x I ^ 2 ≤ 1 / 4 :=
    fun x hx => (data x hx).2.2.2.2.1
  have sl₂ : ∀ x ∈ ball (0 : ℂ) r, fderiv ℝ v₂ x 1 ^ 2 + fderiv ℝ v₂ x I ^ 2 ≤ 1 / 4 :=
    fun x hx => (data x hx).2.2.2.2.2.1
  have od : ∀ x ∈ ball (0 : ℂ) r, v₁ x < v₂ x := fun x hx => (data x hx).2.2.2.2.2.2
  have hr' : r ≠ 0 := hr.ne'
  have h0r : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  -- the conformal disk of the first sheet
  have hr2 : 0 < r / 2 := by positivity
  have sub2 : ball (0 : ℂ) (r / 2) ⊆ ball 0 r := ball_subset_ball (by linarith)
  obtain ⟨φ, G, center, analytic, cd⟩ := minimal_graph_actual_conformal_disk hr2
    (fun z hz => sm₁ z (sub2 hz)) (fun z hz => mi₁ z (sub2 hz))
  have deriv : ∀ z ∈ ball (0 : ℂ) (r / 2 / 64), HasFDerivAt (euclideanGraph v₁ ∘ φ)
      (nullRealDerivative (finiteGaussTriple (G z) 1)) z := fun z hz => (cd z hz).2.2.2
  obtain ⟨-, Xharm, -⟩ := actual_finite_gauss_primitive_regular isOpen_ball analytic deriv
  have inside : ∀ z ∈ ball (0 : ℂ) (r / 2 / 64), φ z ∈ ball (0 : ℂ) (r / 2 / 2) :=
    fun z hz => (cd z hz).1
  have quarter : ∀ y ∈ ball (0 : ℂ) (r / 2 / 2), y ∈ ball (0 : ℂ) r :=
    fun y hy => ball_subset_ball (by linarith) hy
  -- Harnack on `D_{r/4}`
  have harnack : ∀ y ∈ ball (0 : ℂ) (r / 2 / 2),
      v₂ y - v₁ y ≤ minimalGraphSeparationHarnackConstant * (v₂ 0 - v₁ 0) := by
    intro y hy
    exact minimal_graph_separation_harnack isOpen_ball hr2
      (closedBall_subset_ball (by linarith))
      (fun z hz => (sm₁ z hz).of_le (by norm_num)) (fun z hz => (sm₂ z hz).of_le (by norm_num))
      mi₁ mi₂ sl₁ sl₂ (fun z hz => od z (sub2 hz)) hy (mem_ball_self (by positivity))
  -- the Hessian of the second sheet on `D_{r/4}`
  have H₀ : 3 * (7 * (3072 / (3 * r / 4))) = 86016 / r := by
    field_simp
    ring
  have entries : ∀ y ∈ ball (0 : ℂ) (r / 2 / 2),
      |fderiv ℝ (fderiv ℝ v₂) y 1 1| ≤ 86016 / r ∧
        |fderiv ℝ (fderiv ℝ v₂) y 1 I| ≤ 86016 / r ∧
        |fderiv ℝ (fderiv ℝ v₂) y I I| ≤ 86016 / r := by
    intro y hy
    have hb : ball y (3 * r / 4) ⊆ ball (0 : ℂ) r := by
      intro x hx
      have h1 := mem_ball.mp hx
      have h2 := mem_ball.mp hy
      exact mem_ball.mpr (lt_of_le_of_lt (dist_triangle x y 0) (by linarith))
    have e := sublinear_sep_sheet_grad_hessian_entries (u := v₂) (y := y) (ρ := 3 * r / 4)
      (by positivity) (fun x hx => sm₂ x (hb hx)) (fun x hx => mi₂ x (hb hx))
      (sl₂ y (quarter y hy))
    rw [H₀] at e
    exact e
  -- the separation in the chart
  have smoothf : ContDiffOn ℝ 2 (fun w => v₁ (φ w) - v₂ (φ w)) (ball (0 : ℂ) (r / 2 / 64)) := by
    intro ζ hζ
    have hφ2 : ContDiffAt ℝ 2 φ ζ := ((cd ζ hζ).2.2.1).of_le (by norm_num)
    have hy := quarter _ (inside ζ hζ)
    exact ((((sm₁ _ hy).of_le (by norm_num)).comp ζ hφ2).sub
      (((sm₂ _ hy).of_le (by norm_num)).comp ζ hφ2)).contDiffWithinAt
  have hM : ∀ ζ ∈ ball (0 : ℂ) (r / 2 / 64),
      |(fun w => v₁ (φ w) - v₂ (φ w)) ζ| ≤
        minimalGraphSeparationHarnackConstant * (v₂ 0 - v₁ 0) := by
    intro ζ hζ
    have hy := inside ζ hζ
    have h1 := harnack _ hy
    have h2 := od _ (quarter _ hy)
    show |v₁ (φ ζ) - v₂ (φ ζ)| ≤ _
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h2)]
    exact h1
  have hΔ : ∀ ζ ∈ ball (0 : ℂ) (r / 2 / 64),
      |Laplacian.laplacian (fun w => v₁ (φ w) - v₂ (φ w)) ζ| ≤
        96 * (37 / 2) ^ 3 * (86016 / r) * ‖fderiv ℝ (fun w => v₁ (φ w) - v₂ (φ w)) ζ‖ := by
    intro ζ hζ
    have hy := quarter _ (inside ζ hζ)
    obtain ⟨e11, e1I, eII⟩ := entries _ (inside ζ hζ)
    exact sublinear_sep_sheet_grad_pointwise (Xharm ζ hζ) (deriv ζ hζ) (cd ζ hζ).2.1
      ((sm₁ _ hy).of_le (by norm_num)) ((sm₂ _ hy).of_le (by norm_num)) (mi₂ _ hy) (sl₂ _ hy)
      e11 e1I eII
  have hK : 0 ≤ 96 * (37 / 2) ^ 3 * (86016 / r) := by positivity
  have hKR : 96 * (37 / 2) ^ 3 * (86016 / r) * (r / 2 / 64) ≤ sublinearSepSheetGradChartConstant := by
    unfold sublinearSepSheetGradChartConstant
    apply le_of_eq
    field_simp
    ring
  have interior := sublinear_sep_sheet_grad_laplace_interior (c := 0) (R := r / 2 / 64)
    (by positivity) hK hKR smoothf hM hΔ
  -- back to the Cartesian gradient
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (r / 2 / 64) := mem_ball_self (by positivity)
  have hφ0 : DifferentiableAt ℝ φ 0 := ((cd 0 h0).2.2.1).differentiableAt (by simp)
  have s₁0 : ContDiffAt ℝ 2 v₁ (φ 0) := by
    rw [center]
    exact (sm₁ 0 h0r).of_le (by norm_num)
  have lower : ∀ k : ℂ, ‖k‖ ^ 2 ≤ 5 * ‖fderiv ℝ φ 0 k‖ ^ 2 := fun k =>
    sublinear_sep_sheet_grad_null_lower (deriv 0 h0) hφ0 s₁0
      (by rw [center]; exact sl₁ 0 h0r) k
  have inj : Function.Injective (fderiv ℝ φ 0) := by
    intro k₁ k₂ hk
    have h := lower (k₁ - k₂)
    rw [map_sub, hk, sub_self, norm_zero] at h
    have hn : ‖k₁ - k₂‖ = 0 := by nlinarith [norm_nonneg (k₁ - k₂)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  have surj : Function.Surjective (fderiv ℝ φ 0) :=
    (LinearMap.injective_iff_surjective (f := (fderiv ℝ φ 0 : ℂ →ₗ[ℝ] ℂ))).mp inj
  have d₁ : DifferentiableAt ℝ v₁ 0 := (sm₁ 0 h0r).differentiableAt (by simp)
  have d₂ : DifferentiableAt ℝ v₂ 0 := (sm₂ 0 h0r).differentiableAt (by simp)
  have df : ∀ k : ℂ, fderiv ℝ (fun w => v₁ (φ w) - v₂ (φ w)) 0 k =
      fderiv ℝ v₁ 0 (fderiv ℝ φ 0 k) - fderiv ℝ v₂ 0 (fderiv ℝ φ 0 k) := by
    intro k
    have e₁ : DifferentiableAt ℝ v₁ (φ 0) := by rw [center]; exact d₁
    have e₂ : DifferentiableAt ℝ v₂ (φ 0) := by rw [center]; exact d₂
    have hd₁ : HasFDerivAt (fun w => v₁ (φ w)) ((fderiv ℝ v₁ (φ 0)).comp (fderiv ℝ φ 0)) 0 :=
      e₁.hasFDerivAt.comp 0 hφ0.hasFDerivAt
    have hd₂ : HasFDerivAt (fun w => v₂ (φ w)) ((fderiv ℝ v₂ (φ 0)).comp (fderiv ℝ φ 0)) 0 :=
      e₂.hasFDerivAt.comp 0 hφ0.hasFDerivAt
    rw [(hd₁.fun_sub hd₂).fderiv]
    simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, center]
  have dw : fderiv ℝ (fun x => v₂ x - v₁ x) 0 = fderiv ℝ v₂ 0 - fderiv ℝ v₁ 0 :=
    (d₂.hasFDerivAt.fun_sub d₁.hasFDerivAt).fderiv
  have each : ∀ e : ℂ, ‖e‖ = 1 → (fderiv ℝ (fun x => v₂ x - v₁ x) 0 e) ^ 2 ≤
      5 * ‖fderiv ℝ (fun w => v₁ (φ w) - v₂ (φ w)) 0‖ ^ 2 := by
    intro e he
    obtain ⟨k, hk⟩ := surj e
    have hk5 : ‖k‖ ^ 2 ≤ 5 := by
      have h := lower k
      rw [hk, he] at h
      linarith
    have h := (fderiv ℝ (fun w => v₁ (φ w) - v₂ (φ w)) 0).le_opNorm k
    rw [df k, Real.norm_eq_abs] at h
    rw [dw, _root_.sub_apply, ← hk]
    have sq : (fderiv ℝ v₂ 0 (fderiv ℝ φ 0 k) - fderiv ℝ v₁ 0 (fderiv ℝ φ 0 k)) ^ 2 =
        |fderiv ℝ v₁ 0 (fderiv ℝ φ 0 k) - fderiv ℝ v₂ 0 (fderiv ℝ φ 0 k)| ^ 2 := by
      rw [sq_abs]
      ring
    rw [sq]
    calc |fderiv ℝ v₁ 0 (fderiv ℝ φ 0 k) - fderiv ℝ v₂ 0 (fderiv ℝ φ 0 k)| ^ 2
        ≤ (‖fderiv ℝ (fun w => v₁ (φ w) - v₂ (φ w)) 0‖ * ‖k‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = ‖fderiv ℝ (fun w => v₁ (φ w) - v₂ (φ w)) 0‖ ^ 2 * ‖k‖ ^ 2 := by ring
      _ ≤ ‖fderiv ℝ (fun w => v₁ (φ w) - v₂ (φ w)) 0‖ ^ 2 * 5 :=
          mul_le_mul_of_nonneg_left hk5 (sq_nonneg _)
      _ = 5 * ‖fderiv ℝ (fun w => v₁ (φ w) - v₂ (φ w)) 0‖ ^ 2 := by ring
  have hgrad : sublinearSepGradSq (fun x => v₂ x - v₁ x) 0 ≤
      10 * ‖fderiv ℝ (fun w => v₁ (φ w) - v₂ (φ w)) 0‖ ^ 2 := by
    unfold sublinearSepGradSq
    have h1 := each 1 (by simp)
    have h2 := each I (by simp)
    linarith
  -- the constants
  have hw0 : 0 < v₂ 0 - v₁ 0 := sub_pos.mpr (od 0 h0r)
  have hΨ := sublinearSepSheetGradLaplaceConstant_pos (κ := sublinearSepSheetGradChartConstant)
    (by unfold sublinearSepSheetGradChartConstant; norm_num)
  have hCH : 0 < minimalGraphSeparationHarnackConstant := planarHarnackConstant_pos _ _
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 128 * (sublinearSepSheetGradLaplaceConstant
      sublinearSepSheetGradChartConstant * (minimalGraphSeparationHarnackConstant *
        (v₂ 0 - v₁ 0))) / r := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hDf : ‖fderiv ℝ (fun w => v₁ (φ w) - v₂ (φ w)) 0‖ ≤ X := by
    rw [hX, le_div_iff₀ hr]
    linarith
  have hC : sublinearSepSheetGradientConstant * (v₂ 0 - v₁ 0) / r = 4 * X := by
    rw [hX]
    unfold sublinearSepSheetGradientConstant
    ring
  rw [hC]
  calc sublinearSepGradSq (fun x => v₂ x - v₁ x) 0
      ≤ 10 * ‖fderiv ℝ (fun w => v₁ (φ w) - v₂ (φ w)) 0‖ ^ 2 := hgrad
    _ ≤ 10 * X ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hDf 2
        linarith
    _ ≤ (4 * X) ^ 2 := by nlinarith [sq_nonneg X]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.sublinearSepSheetGradientConstant_pos
#print axioms TwoAxisHelicoid.sublinear_sep_sheet_grad_estimate
