import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.Order.IntermediateValue

/-!
# The tilt estimate for disjoint nearby sheets (CM II (2.12))

Two disjoint sheets, graphs `x + v + h₁(v) N₁` over `N₁⊥` and
`y + w + h₂(w) N₂` over `N₂⊥` with quadratic height bounds
`|hᵢ| ≤ c |·|²`, whose base points are `ρ`-close, are nearly parallel: the
component of `N₁` orthogonal to `N₂` (of length `sin θ`) satisfies
`τ sin θ ≤ ρ + 10 c τ²` for every scale `ρ ≤ τ` with `c τ ≤ 1` and `4τ < r`.

Otherwise the second sheet, followed along its steepest direction over
`[-τ, τ]`, has height relative to the first sheet of both signs; by the
intermediate value theorem the two sheets meet. This is the argument of
Colding–Minicozzi, *Multi-valued graphs*, l. 451–459, which then makes both
sheets graphs over the same plane.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Metric Topology
open scoped RealInnerProductSpace

theorem disjointSheet_projection_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : E} (unit : ‖N‖ = 1) (D : E) : ‖D - ⟪D, N⟫ • N‖ ≤ ‖D‖ := by
  have h : ‖D - ⟪D, N⟫ • N‖ ^ 2 = ‖D‖ ^ 2 - ⟪D, N⟫ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, unit, mul_one, sq_abs]
    ring
  have h' : ‖D - ⟪D, N⟫ • N‖ ^ 2 ≤ ‖D‖ ^ 2 := by rw [h]; nlinarith [sq_nonneg ⟪D, N⟫]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h'

theorem disjointSheet_projection_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : E} (unit : ‖N‖ = 1) (D : E) : ⟪D - ⟪D, N⟫ • N, N⟫ = 0 := by
  rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, unit]
  simp

/-- **Tilt estimate for disjoint nearby sheets.** -/
theorem disjoint_sheets_tilt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N₁ N₂ x y : E} (unit₁ : ‖N₁‖ = 1) (unit₂ : ‖N₂‖ = 1) {h₁ h₂ : E → ℝ}
    {c r ρ τ : ℝ} (hc : 0 ≤ c) (hτ : 0 < τ) (hρτ : ρ ≤ τ) (hcτ : c * τ ≤ 1) (room : 4 * τ < r)
    (continuous₁ : ContinuousOn h₁ (ball 0 r)) (continuous₂ : ContinuousOn h₂ (ball 0 r))
    (height₁ : ∀ v, ‖v‖ < r → |h₁ v| ≤ c * ‖v‖ ^ 2)
    (height₂ : ∀ w, ‖w‖ < r → |h₂ w| ≤ c * ‖w‖ ^ 2)
    (close : ‖y - x‖ ≤ ρ)
    (disjoint : ∀ v w, ⟪v, N₁⟫ = 0 → ‖v‖ < r → ⟪w, N₂⟫ = 0 → ‖w‖ < r →
      x + v + h₁ v • N₁ ≠ y + w + h₂ w • N₂) :
    τ * ‖N₁ - ⟪N₁, N₂⟫ • N₂‖ ≤ ρ + 10 * c * τ ^ 2 := by
  set n := N₁ - ⟪N₁, N₂⟫ • N₂ with hn
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans close
  by_cases hzero : ‖n‖ = 0
  · rw [hzero, mul_zero]
    positivity
  have hσ : 0 < ‖n‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
  set σ := ‖n‖ with hσdef
  have n_perp : ⟪n, N₂⟫ = 0 := by
    rw [hn, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, unit₂]
    simp
  have n_N₁ : ⟪n, N₁⟫ = σ ^ 2 := by
    have h1 : ⟪n, N₁⟫ = 1 - ⟪N₁, N₂⟫ ^ 2 := by
      rw [hn, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, unit₁,
        real_inner_comm N₂ N₁]
      simp
      ring
    have h2 : σ ^ 2 = ⟪n, N₁⟫ - ⟪N₁, N₂⟫ * ⟪n, N₂⟫ := by
      rw [hσdef, ← real_inner_self_eq_norm_sq]
      conv_lhs => rw [hn]
      rw [inner_sub_right, inner_smul_right]
    rw [h2, n_perp]
    ring
  set w₀ := σ⁻¹ • n with hw₀
  have w₀_perp : ⟪w₀, N₂⟫ = 0 := by rw [hw₀, inner_smul_left, n_perp]; simp
  have w₀_N₁ : ⟪w₀, N₁⟫ = σ := by
    rw [hw₀, inner_smul_left, n_N₁]
    simp only [conj_trivial]
    field_simp
  have w₀_norm : ‖w₀‖ = 1 := by
    rw [hw₀, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hσ]
    exact inv_mul_cancel₀ hσ.ne'
  clear_value w₀
  by_contra hbig
  rw [not_le] at hbig
  -- the second sheet along the steepest direction
  let P : ℝ → E := fun s => y + s • w₀ + h₂ (s • w₀) • N₂
  let D : ℝ → E := fun s => P s - x
  let V : ℝ → E := fun s => D s - ⟪D s, N₁⟫ • N₁
  let F : ℝ → ℝ := fun s => ⟪D s, N₁⟫ - h₁ (V s)
  have step (s : ℝ) (hs : s ∈ Icc (-τ) τ) : ‖s • w₀‖ < r := by
    rw [norm_smul, w₀_norm, mul_one, Real.norm_eq_abs]
    have := abs_le.mpr ⟨hs.1, hs.2⟩
    linarith
  have stepBall (s : ℝ) (hs : s ∈ Icc (-τ) τ) : s • w₀ ∈ ball (0 : E) r :=
    mem_ball_zero_iff.mpr (step s hs)
  have stepHeight (s : ℝ) (hs : s ∈ Icc (-τ) τ) : |h₂ (s • w₀)| ≤ c * τ ^ 2 := by
    have h := height₂ _ (step s hs)
    rw [norm_smul, w₀_norm, mul_one, Real.norm_eq_abs, sq_abs] at h
    have hs2 : s ^ 2 ≤ τ ^ 2 := by
      have := abs_le.mpr ⟨hs.1, hs.2⟩
      nlinarith [abs_nonneg s, sq_abs s]
    exact h.trans (mul_le_mul_of_nonneg_left hs2 hc)
  have DNorm (s : ℝ) (hs : s ∈ Icc (-τ) τ) : ‖D s‖ ≤ 3 * τ := by
    have e : D s = (y - x) + s • w₀ + h₂ (s • w₀) • N₂ := by
      simp only [D, P]; abel
    rw [e]
    have t1 := norm_add_le ((y - x) + s • w₀) (h₂ (s • w₀) • N₂)
    have t2 := norm_add_le (y - x) (s • w₀)
    have t3 : ‖s • w₀‖ ≤ τ := by
      rw [norm_smul, w₀_norm, mul_one, Real.norm_eq_abs]
      exact abs_le.mpr ⟨hs.1, hs.2⟩
    have t4 : ‖h₂ (s • w₀) • N₂‖ ≤ c * τ ^ 2 := by
      rw [norm_smul, unit₂, mul_one, Real.norm_eq_abs]
      exact stepHeight s hs
    have t5 : c * τ ^ 2 ≤ τ := by nlinarith
    linarith
  have VNorm (s : ℝ) (hs : s ∈ Icc (-τ) τ) : ‖V s‖ < r :=
    (disjointSheet_projection_norm unit₁ (D s)).trans_lt (by linarith [DNorm s hs])
  have VHeight (s : ℝ) (hs : s ∈ Icc (-τ) τ) : |h₁ (V s)| ≤ 9 * c * τ ^ 2 := by
    have h := height₁ _ (VNorm s hs)
    have hV := (disjointSheet_projection_norm unit₁ (D s)).trans (DNorm s hs)
    have hV2 : ‖V s‖ ^ 2 ≤ (3 * τ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hV 2
    nlinarith [mul_le_mul_of_nonneg_left hV2 hc]
  have DInner (s : ℝ) : ⟪D s, N₁⟫ = ⟪y - x, N₁⟫ + s * σ + h₂ (s • w₀) * ⟪N₂, N₁⟫ := by
    have e : D s = (y - x) + s • w₀ + h₂ (s • w₀) • N₂ := by
      simp only [D, P]; abel
    rw [e, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, w₀_N₁]
    simp
  have baseInner : |⟪y - x, N₁⟫| ≤ ρ := by
    have h := abs_real_inner_le_norm (y - x) N₁
    rw [unit₁, mul_one] at h
    exact h.trans close
  have crossInner : |⟪N₂, N₁⟫| ≤ 1 := by
    have h := abs_real_inner_le_norm N₂ N₁
    rwa [unit₁, unit₂, mul_one] at h
  have crossHeight (s : ℝ) (hs : s ∈ Icc (-τ) τ) :
      |h₂ (s • w₀) * ⟪N₂, N₁⟫| ≤ c * τ ^ 2 := by
    rw [abs_mul]
    nlinarith [stepHeight s hs, abs_nonneg (h₂ (s • w₀)), abs_nonneg ⟪N₂, N₁⟫]
  have left : (-τ) ∈ Icc (-τ) τ := ⟨le_rfl, by linarith⟩
  have right : τ ∈ Icc (-τ) τ := ⟨by linarith, le_rfl⟩
  have Fright : 0 < F τ := by
    have a1 := abs_le.mp baseInner
    have a2 := abs_le.mp (crossHeight τ right)
    have a3 := abs_le.mp (VHeight τ right)
    show 0 < ⟪D τ, N₁⟫ - h₁ (V τ)
    rw [DInner]
    nlinarith [a1.1, a2.1, a3.2]
  have Fleft : F (-τ) < 0 := by
    have a1 := abs_le.mp baseInner
    have a2 := abs_le.mp (crossHeight (-τ) left)
    have a3 := abs_le.mp (VHeight (-τ) left)
    show ⟪D (-τ), N₁⟫ - h₁ (V (-τ)) < 0
    rw [DInner]
    nlinarith [a1.2, a2.2, a3.1]
  have Fcont : ContinuousOn F (Icc (-τ) τ) := by
    have hlin : Continuous fun s : ℝ => s • w₀ := continuous_id.smul continuous_const
    have h₂c : ContinuousOn (fun s : ℝ => h₂ (s • w₀)) (Icc (-τ) τ) :=
      continuous₂.comp hlin.continuousOn fun s hs => stepBall s hs
    have Pc : ContinuousOn P (Icc (-τ) τ) :=
      ((continuous_const.add hlin).continuousOn).add (h₂c.smul continuousOn_const)
    have Dc : ContinuousOn D (Icc (-τ) τ) := Pc.sub continuousOn_const
    have Ic : ContinuousOn (fun s => ⟪D s, N₁⟫) (Icc (-τ) τ) :=
      Dc.inner continuousOn_const
    have Vc : ContinuousOn V (Icc (-τ) τ) := Dc.sub (Ic.smul continuousOn_const)
    have h₁c : ContinuousOn (fun s => h₁ (V s)) (Icc (-τ) τ) :=
      continuous₁.comp Vc fun s hs => mem_ball_zero_iff.mpr (VNorm s hs)
    exact Ic.sub h₁c
  obtain ⟨s, hs, hFs⟩ := intermediate_value_Icc (by linarith : -τ ≤ τ) Fcont
    ⟨Fleft.le, Fright.le⟩
  apply disjoint (V s) (s • w₀) (disjointSheet_projection_inner unit₁ (D s)) (VNorm s hs)
    (by rw [inner_smul_left, w₀_perp]; simp) (step s hs)
  have hF : ⟪D s, N₁⟫ = h₁ (V s) := by
    have : F s = 0 := hFs
    simp only [F] at this
    linarith
  show x + V s + h₁ (V s) • N₁ = P s
  rw [← hF]
  simp only [V, D]
  abel

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.disjoint_sheets_tilt
