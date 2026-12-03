import TwoAxisHelicoid.PaperParabolicLiouville
import TwoAxisHelicoid.PaperUnconditionalHalfspaceDoubleLeafBarrier

/-!
# Unconditional Gauss-Cap Planarity (Osserman/Bernstein Parabolic–Hyperbolic Dichotomy) for Double Blowdown Leaves

We prove the full unconditional **Gauss-cap omission planarity theorem** for every
single-accumulation double blowdown leaf `A.leaf x` (`o ∉ A.leaf x`, `closure (A.leaf x) ∩ S ⊆ {o}`):
if the oriented Gauss map `LeafOrientedComponent A reg → S²` omits **any** open spherical cap
`{u ∈ S² | u · m > 1 - ε}` (for any unit vector `m` and any `ε > 0`, e.g., if it lies in a
closed hemisphere), then `A.leaf x` is **unconditionally flat**, with ZERO `ExactOrderedAreaJacobiComparison`,
ZERO `RiemannianMetricComplete`, ZERO `OneSidedEmbeddedMinimalDiskEstimate`, and ZERO halfspace assumption!

Proof architecture:
1. Construct an oriented orthonormal basis `(e₁, e₂, m)` of `ℝ³` (`exists_oriented_onb`).
2. Prove the exact Enneper–Weierstrass stereographic identity `φ₃ / (φ₁ - i φ₂) = (N₁ + i N₂) / (1 - N₃)`
   with `|φ₁ - i φ₂|² = E (1 - N₃)² > 0`, establishing that stereographic projection of the
   oriented Gauss map is complex-analytic (`ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω`) on `LeafOrientedComponent A reg`.
3. Split on the Perron–Green dichotomy (`perron_green_dichotomy`) of the simply connected
   universal cover `M̃ = UniversalCoverSpace (LeafOrientedComponent A reg) base₀`:
   * **Hyperbolic case**: flat by `single_accumulation_double_leaf_planar_of_universalCover_hyperbolic`.
   * **Parabolic case**: `Re(g ∘ proj)` and `Im(g ∘ proj)` are globally bounded harmonic functions on `M̃`,
     hence constant by `parabolic_subharmonic_bounded_above_const`, forcing constant normal on
     `LeafOrientedComponent A reg` and hence constant tangent plane and flatness on `A.leaf x`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
noncomputable section

namespace TwoAxisHelicoid.Paper

open Set Filter Metric Topology Complex Matrix InnerProductSpace Function Manifold
open scoped Topology ContDiff Manifold Matrix RealInnerProductSpace

/-! ## Section 1: Oriented Orthonormal Basis & Stereographic Enneper–Weierstrass Algebra -/

private lemma cross3_dot_self_left (u v : Fin 3 → ℝ) : (u ⨯₃ v) ⬝ᵥ u = 0 := by
  simp [crossProduct, dotProduct, Fin.sum_univ_three]; ring

private lemma cross3_dot_self_right (u v : Fin 3 → ℝ) : (u ⨯₃ v) ⬝ᵥ v = 0 := by
  simp [crossProduct, dotProduct, Fin.sum_univ_three]; ring

private lemma cross3_dot_self (u v : Fin 3 → ℝ) :
    (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) = (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2 := by
  simp [crossProduct, dotProduct, Fin.sum_univ_three]; ring

private lemma cross3_anticomm (u v : Fin 3 → ℝ) : u ⨯₃ v = -(v ⨯₃ u) := by
  funext i; fin_cases i <;> simp [crossProduct] <;> ring

private lemma cross3_triple_expand (a b c : Fin 3 → ℝ) :
    a ⨯₃ (b ⨯₃ c) = (a ⬝ᵥ c) • b - (a ⬝ᵥ b) • c := by
  funext i; fin_cases i <;> simp [crossProduct, dotProduct, Fin.sum_univ_three] <;> ring

/-- Every unit vector `m : Fin 3 → ℝ` extends to an oriented orthonormal basis `(e₁, e₂, m)`
with exact dot-product and cross-product coordinate formulas. -/
private lemma exists_oriented_onb (m : Fin 3 → ℝ) (hm : m ⬝ᵥ m = 1) :
    ∃ e₁ e₂ : Fin 3 → ℝ,
      e₁ ⬝ᵥ e₁ = 1 ∧ e₂ ⬝ᵥ e₂ = 1 ∧ e₁ ⬝ᵥ e₂ = 0 ∧ e₁ ⬝ᵥ m = 0 ∧ e₂ ⬝ᵥ m = 0 ∧
      e₁ ⨯₃ e₂ = m ∧
      (∀ u v : Fin 3 → ℝ,
        u ⬝ᵥ v = (u ⬝ᵥ e₁) * (v ⬝ᵥ e₁) + (u ⬝ᵥ e₂) * (v ⬝ᵥ e₂) + (u ⬝ᵥ m) * (v ⬝ᵥ m)) ∧
      (∀ u v : Fin 3 → ℝ,
        (u ⨯₃ v) ⬝ᵥ e₁ = (u ⬝ᵥ e₂) * (v ⬝ᵥ m) - (u ⬝ᵥ m) * (v ⬝ᵥ e₂) ∧
        (u ⨯₃ v) ⬝ᵥ e₂ = (u ⬝ᵥ m) * (v ⬝ᵥ e₁) - (u ⬝ᵥ e₁) * (v ⬝ᵥ m) ∧
        (u ⨯₃ v) ⬝ᵥ m = (u ⬝ᵥ e₁) * (v ⬝ᵥ e₂) - (u ⬝ᵥ e₂) * (v ⬝ᵥ e₁)) := by
  let w : Fin 3 → ℝ := if |m 0| < 1 / 2 then ![1, 0, 0] else ![0, 1, 0]
  have hw_dot : w ⬝ᵥ w = 1 := by
    dsimp only [w]; split_ifs <;> simp [dotProduct, Fin.sum_univ_three]
  have hmw_sq : (m ⬝ᵥ w) ^ 2 ≤ 3 / 4 := by
    have hmsq : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three, sq] using hm
    dsimp only [w]
    split_ifs with hlt
    · have h1 : m ⬝ᵥ (![1, 0, 0] : Fin 3 → ℝ) = m 0 := by simp [dotProduct, Fin.sum_univ_three]
      rw [h1]
      have : m 0 ^ 2 < (1 / 2) ^ 2 := by nlinarith [abs_lt.mp hlt]
      linarith
    · push Not at hlt
      have h1 : m ⬝ᵥ (![0, 1, 0] : Fin 3 → ℝ) = m 1 := by simp [dotProduct, Fin.sum_univ_three]
      rw [h1]
      have h0sq : (1 / 4 : ℝ) ≤ m 0 ^ 2 := by
        rcases le_or_gt 0 (m 0) with hnn | hng
        · rw [abs_of_nonneg hnn] at hlt; nlinarith
        · rw [abs_of_neg hng] at hlt; nlinarith
      nlinarith [sq_nonneg (m 2)]
  let r_vec := m ⨯₃ w
  have hr_pos : 0 < r_vec ⬝ᵥ r_vec := by
    rw [cross3_dot_self, hm, hw_dot, one_mul]; linarith
  let s : ℝ := Real.sqrt (r_vec ⬝ᵥ r_vec)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hr_pos
  have hs_sq : s ^ 2 = r_vec ⬝ᵥ r_vec := Real.sq_sqrt hr_pos.le
  let e₁ : Fin 3 → ℝ := s⁻¹ • r_vec
  let e₂ : Fin 3 → ℝ := m ⨯₃ e₁
  have he₁_dot : e₁ ⬝ᵥ e₁ = 1 := by
    simp only [e₁, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← hs_sq]; field_simp [hs_pos.ne']
  have he₁_m : e₁ ⬝ᵥ m = 0 := by
    simp only [e₁, smul_dotProduct, smul_eq_mul, r_vec, cross3_dot_self_left, mul_zero]
  have he₂_m : e₂ ⬝ᵥ m = 0 := cross3_dot_self_left m e₁
  have he₁_e₂ : e₁ ⬝ᵥ e₂ = 0 := by
    rw [dotProduct_comm]; exact cross3_dot_self_right m e₁
  have he₂_dot : e₂ ⬝ᵥ e₂ = 1 := by
    rw [cross3_dot_self, hm, he₁_dot, dotProduct_comm m e₁, he₁_m]; norm_num
  have hcross12 : e₁ ⨯₃ e₂ = m := by
    dsimp only [e₂]
    rw [cross3_triple_expand, he₁_dot, he₁_m]; simp
  have hcross2m : e₂ ⨯₃ m = e₁ := by
    rw [cross3_anticomm, show m ⨯₃ e₂ = m ⨯₃ (m ⨯₃ e₁) from rfl, cross3_triple_expand,
        dotProduct_comm m e₁, he₁_m, hm]
    simp
  have hcrossm1 : m ⨯₃ e₁ = e₂ := rfl
  have hexpand : ∀ u : Fin 3 → ℝ, u = (u ⬝ᵥ e₁) • e₁ + (u ⬝ᵥ e₂) • e₂ + (u ⬝ᵥ m) • m := by
    intro u
    let r := u - ((u ⬝ᵥ e₁) • e₁ + (u ⬝ᵥ e₂) • e₂ + (u ⬝ᵥ m) • m)
    have hr1 : r ⬝ᵥ e₁ = 0 := by
      simp only [r, sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul,
        he₁_dot, dotProduct_comm e₂ e₁, he₁_e₂, dotProduct_comm m e₁, he₁_m]
      ring
    have hr2 : r ⬝ᵥ e₂ = 0 := by
      simp only [r, sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul,
        he₁_e₂, he₂_dot, dotProduct_comm m e₂, he₂_m]
      ring
    have hrm : r ⬝ᵥ m = 0 := by
      simp only [r, sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul,
        he₁_m, he₂_m, hm]
      ring
    have hrxm : r ⨯₃ m = 0 := by
      rw [← hcross12, cross3_triple_expand, hr2, hr1]; simp
    have hr0 : r = 0 := by
      have h1 : m ⨯₃ (r ⨯₃ m) = (m ⬝ᵥ m) • r - (m ⬝ᵥ r) • m := cross3_triple_expand m r m
      rw [hrxm, map_zero, hm, one_smul, dotProduct_comm m r, hrm, zero_smul, sub_zero] at h1
      exact h1.symm
    exact sub_eq_zero.mp hr0
  have hdot : ∀ u v : Fin 3 → ℝ,
      u ⬝ᵥ v = (u ⬝ᵥ e₁) * (v ⬝ᵥ e₁) + (u ⬝ᵥ e₂) * (v ⬝ᵥ e₂) + (u ⬝ᵥ m) * (v ⬝ᵥ m) := by
    intro u v
    conv_lhs => rw [hexpand u]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm e₁ v,
      dotProduct_comm e₂ v, dotProduct_comm m v]
  have hcross_coords : ∀ u v : Fin 3 → ℝ,
      (u ⨯₃ v) ⬝ᵥ e₁ = (u ⬝ᵥ e₂) * (v ⬝ᵥ m) - (u ⬝ᵥ m) * (v ⬝ᵥ e₂) ∧
      (u ⨯₃ v) ⬝ᵥ e₂ = (u ⬝ᵥ m) * (v ⬝ᵥ e₁) - (u ⬝ᵥ e₁) * (v ⬝ᵥ m) ∧
      (u ⨯₃ v) ⬝ᵥ m = (u ⬝ᵥ e₁) * (v ⬝ᵥ e₂) - (u ⬝ᵥ e₂) * (v ⬝ᵥ e₁) := by
    intro u v
    have hcr : u ⨯₃ v =
        ((u ⬝ᵥ e₂) * (v ⬝ᵥ m) - (u ⬝ᵥ m) * (v ⬝ᵥ e₂)) • e₁ +
        ((u ⬝ᵥ m) * (v ⬝ᵥ e₁) - (u ⬝ᵥ e₁) * (v ⬝ᵥ m)) • e₂ +
        ((u ⬝ᵥ e₁) * (v ⬝ᵥ e₂) - (u ⬝ᵥ e₂) * (v ⬝ᵥ e₁)) • m := by
      conv_lhs => rw [hexpand u, hexpand v]
      have hself : ∀ x : Fin 3 → ℝ, x ⨯₃ x = 0 := fun x => by
        funext i; fin_cases i <;> simp [crossProduct] <;> ring
      have h21 : e₂ ⨯₃ e₁ = -m := by rw [cross3_anticomm, hcross12]
      have hm2 : m ⨯₃ e₂ = -e₁ := by rw [cross3_anticomm, hcross2m]
      have h1m : e₁ ⨯₃ m = -e₂ := by rw [cross3_anticomm, hcrossm1]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        hself, hcross12, hcross2m, hcrossm1, h21, hm2, h1m, smul_zero, smul_neg,
        add_zero, zero_add]
      funext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
    rw [hcr]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [add_dotProduct, smul_dotProduct, smul_eq_mul, he₁_dot, he₂_dot, hm,
        he₁_e₂, he₁_m, he₂_m, dotProduct_comm e₂ e₁, dotProduct_comm m e₁, dotProduct_comm m e₂]
  exact ⟨e₁, e₂, he₁_dot, he₂_dot, he₁_e₂, he₁_m, he₂_m, hcross12, hdot, hcross_coords⟩

/-- Pure algebraic Enneper–Weierstrass stereographic identity for conformal derivatives. -/
private lemma conformal_stereographic_algebra
    (a₁ a₂ a₃ b₁ b₂ b₃ E : ℝ) (hE : 0 < E)
    (ha : a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 = E)
    (hb : b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 = E)
    (hab : a₁ * b₁ + a₂ * b₂ + a₃ * b₃ = 0) :
    let N₁ := (a₂ * b₃ - a₃ * b₂) / E
    let N₂ := (a₃ * b₁ - a₁ * b₃) / E
    let N₃ := (a₁ * b₂ - a₂ * b₁) / E
    let φ₁ : ℂ := ⟨a₁, -b₁⟩
    let φ₂ : ℂ := ⟨a₂, -b₂⟩
    let φ₃ : ℂ := ⟨a₃, -b₃⟩
    N₁ ^ 2 + N₂ ^ 2 + N₃ ^ 2 = 1 ∧
    Complex.normSq (φ₁ - I * φ₂) = E * (1 - N₃) ^ 2 ∧
    (φ₁ - I * φ₂) * (⟨N₁, N₂⟩ : ℂ) = φ₃ * ((1 - N₃ : ℝ) : ℂ) := by
  intro N₁ N₂ N₃ φ₁ φ₂ φ₃
  have hlag : (a₂ * b₃ - a₃ * b₂) ^ 2 + (a₃ * b₁ - a₁ * b₃) ^ 2 + (a₁ * b₂ - a₂ * b₁) ^ 2 = E ^ 2 := by
    have h1 : (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) * (b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2) - (a₁ * b₁ + a₂ * b₂ + a₃ * b₃) ^ 2 =
        (a₂ * b₃ - a₃ * b₂) ^ 2 + (a₃ * b₁ - a₁ * b₃) ^ 2 + (a₁ * b₂ - a₂ * b₁) ^ 2 := by ring
    rw [ha, hb, hab] at h1; linarith
  have hN_sq : N₁ ^ 2 + N₂ ^ 2 + N₃ ^ 2 = 1 := by
    dsimp only [N₁, N₂, N₃]
    field_simp [hE.ne']
    linarith
  have h3_sq : E * (a₃ ^ 2 + b₃ ^ 2) = E ^ 2 - (a₁ * b₂ - a₂ * b₁) ^ 2 := by
    have h1 : (a₂ * b₃ - a₃ * b₂) ^ 2 + (a₃ * b₁ - a₁ * b₃) ^ 2 =
        (a₁ ^ 2 + a₂ ^ 2) * b₃ ^ 2 + (b₁ ^ 2 + b₂ ^ 2) * a₃ ^ 2 - 2 * a₃ * b₃ * (a₁ * b₁ + a₂ * b₂) := by ring
    have h2 : a₁ ^ 2 + a₂ ^ 2 = E - a₃ ^ 2 := by linarith
    have h3 : b₁ ^ 2 + b₂ ^ 2 = E - b₃ ^ 2 := by linarith
    have h4 : a₁ * b₁ + a₂ * b₂ = -(a₃ * b₃) := by linarith
    rw [h2, h3, h4] at h1
    nlinarith
  have hnorm : Complex.normSq (φ₁ - I * φ₂) = E * (1 - N₃) ^ 2 := by
    have hre : (φ₁ - I * φ₂).re = a₁ - b₂ := by simp [φ₁, φ₂]
    have him : (φ₁ - I * φ₂).im = -b₁ - a₂ := by simp [φ₁, φ₂]
    rw [Complex.normSq_apply, hre, him]
    dsimp only [N₃]
    field_simp [hE.ne']
    nlinarith
  have hprod : (φ₁ - I * φ₂) * (⟨N₁, N₂⟩ : ℂ) = φ₃ * ((1 - N₃ : ℝ) : ℂ) := by
    have hre : (φ₁ - I * φ₂).re = a₁ - b₂ := by simp [φ₁, φ₂]
    have him : (φ₁ - I * φ₂).im = -b₁ - a₂ := by simp [φ₁, φ₂]
    have hkey_re : (a₁ - b₂) * (a₂ * b₃ - a₃ * b₂) - (-b₁ - a₂) * (a₃ * b₁ - a₁ * b₃) =
        a₃ * (E - (a₁ * b₂ - a₂ * b₁)) := by
      linear_combination a₃ * hb - b₃ * hab
    have hkey_im : (a₁ - b₂) * (a₃ * b₁ - a₁ * b₃) + (-b₁ - a₂) * (a₂ * b₃ - a₃ * b₂) =
        -b₃ * (E - (a₁ * b₂ - a₂ * b₁)) := by
      linear_combination -b₃ * ha + a₃ * hab
    apply Complex.ext
    · rw [Complex.mul_re, hre, him, Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, φ₃, mul_zero, sub_zero]
      dsimp only [N₁, N₂, N₃]
      field_simp [hE.ne']
      linarith [hkey_re]
    · rw [Complex.mul_im, hre, him, Complex.mul_im]
      simp only [Complex.ofReal_re, Complex.ofReal_im, φ₃, mul_zero]
      dsimp only [N₁, N₂, N₃]
      field_simp [hE.ne']
      linarith [hkey_im]
  exact ⟨hN_sq, hnorm, hprod⟩

/-- Inverse stereographic projection recovers a unit vector from its stereographic image. -/
private lemma stereo_injective_on_sphere {u₁ u₂ v₁ v₂ w₁ w₂ : ℝ}
    (hu : u₁ ^ 2 + v₁ ^ 2 + w₁ ^ 2 = 1) (hv : u₂ ^ 2 + v₂ ^ 2 + w₂ ^ 2 = 1)
    (hw1 : w₁ < 1) (hw2 : w₂ < 1)
    (heq1 : u₁ / (1 - w₁) = u₂ / (1 - w₂))
    (heq2 : v₁ / (1 - w₁) = v₂ / (1 - w₂)) :
    u₁ = u₂ ∧ v₁ = v₂ ∧ w₁ = w₂ := by
  have hd1 : 0 < 1 - w₁ := by linarith
  have hd2 : 0 < 1 - w₂ := by linarith
  have hsq : (1 + w₁) / (1 - w₁) = (1 + w₂) / (1 - w₂) := by
    have h1 : (u₁ / (1 - w₁)) ^ 2 + (v₁ / (1 - w₁)) ^ 2 = (1 + w₁) / (1 - w₁) := by
      field_simp [hd1.ne']; nlinarith
    have h2 : (u₂ / (1 - w₂)) ^ 2 + (v₂ / (1 - w₂)) ^ 2 = (1 + w₂) / (1 - w₂) := by
      field_simp [hd2.ne']; nlinarith
    rw [← h1, ← h2, heq1, heq2]
  have hw : w₁ = w₂ := by
    have hcross := (div_eq_div_iff hd1.ne' hd2.ne').mp hsq
    linarith
  subst hw
  have hu' : u₁ = u₂ := (div_left_inj' hd1.ne').mp heq1
  have hv' : v₁ = v₂ := (div_left_inj' hd1.ne').mp heq2
  exact ⟨hu', hv', rfl⟩

/-! ## Section 2: Harmonic Functions Under Conjugation & Cauchy–Riemann Derivative -/

private lemma harmonicOnNhd_comp_conj {f : ℂ → ℝ} {z₀ : ℂ} {r : ℝ}
    (hf : HarmonicOnNhd f (ball (star z₀) r)) :
    HarmonicOnNhd (f ∘ (star : ℂ → ℂ)) (ball z₀ r) := by
  obtain ⟨F, hF_an, hF_re⟩ := hf.exists_analyticOnNhd_ball_re_eq
  have hstar_ball : ∀ u ∈ ball z₀ r, star u ∈ ball (star z₀) r := fun u hu => by
    simpa only [mem_ball, dist_eq_norm, Complex.star_def, ← map_sub, Complex.norm_conj] using hu
  let G : ℂ → ℂ := fun w => star (F (star w))
  have hG_diff : DifferentiableOn ℂ G (ball z₀ r) := by
    intro w hw
    have hsw : star w ∈ ball (star z₀) r := hstar_ball w hw
    have hFd : HasDerivAt F (deriv F (star w)) (star w) := (hF_an (star w) hsw).differentiableAt.hasDerivAt
    have hGd : HasDerivAt G (star (deriv F (star w))) w := by
      rw [hasDerivAt_iff_tendsto_slope_zero] at hFd ⊢
      have h1 : ∀ t : ℂ, t⁻¹ • (G (w + t) - G w) = star ((star t)⁻¹ • (F (star w + star t) - F (star w))) := by
        intro t
        simp only [G, smul_eq_mul, Complex.star_def, map_add, map_sub, map_mul, map_inv₀, Complex.conj_conj]
      have hstar_tendsto : Tendsto (star : ℂ → ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨(Complex.conjCLE.continuous.continuousAt.mono_left nhdsWithin_le_nhds).trans (by simp), ?_⟩
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact star_ne_zero.mpr ht
      have hcomp := (Complex.conjCLE.continuous.tendsto (deriv F (star w))).comp (hFd.comp hstar_tendsto)
      exact hcomp.congr fun t => (h1 t).symm
    exact hGd.differentiableAt.differentiableWithinAt
  have hG_an : AnalyticOnNhd ℂ G (ball z₀ r) := hG_diff.analyticOnNhd isOpen_ball
  intro w hw
  refine (harmonicAt_congr_nhds ?_).mp (hG_an w hw).harmonicAt_re
  filter_upwards [isOpen_ball.mem_nhds hw] with u hu
  have hsu : star u ∈ ball (star z₀) r := hstar_ball u hu
  change (star (F (star u))).re = f (star u)
  rw [Complex.star_def, Complex.conj_re]
  exact hF_re hsu

private lemma analyticAt_deriv_re_im {F : ℂ → ℂ} {f : ℂ → ℝ} {w : ℂ}
    (hF : AnalyticAt ℂ F w) (heq : ∀ᶠ u in 𝓝 w, (F u).re = f u) :
    (deriv F w).re = fderiv ℝ f w 1 ∧ -(deriv F w).im = fderiv ℝ f w I := by
  have hFd : HasDerivAt F (deriv F w) w := hF.differentiableAt.hasDerivAt
  have hF_fderiv : HasFDerivAt F ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv F w)).restrictScalars ℝ) w :=
    hFd.hasFDerivAt.restrictScalars ℝ
  have hre : HasFDerivAt (fun u => (F u).re)
      (Complex.reCLM.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv F w)).restrictScalars ℝ)) w :=
    Complex.reCLM.hasFDerivAt.comp w hF_fderiv
  have hf : HasFDerivAt f
      (Complex.reCLM.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv F w)).restrictScalars ℝ)) w :=
    hre.congr_of_eventuallyEq (Filter.EventuallyEq.symm heq)
  have h1 := congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) hf.fderiv
  have hI := congrArg (fun L : ℂ →L[ℝ] ℝ => L I) hf.fderiv
  change fderiv ℝ f w 1 = ((1 : ℂ) * deriv F w).re at h1
  change fderiv ℝ f w I = (I * deriv F w).re at hI
  rw [one_mul] at h1
  rw [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at hI
  exact ⟨h1.symm, hI.symm⟩

/-! ## Section 3: Holomorphic Stereographic Gauss Map on `LeafOrientedComponent` -/

/-- Helper extracting `point` and `normal` of `(leafOrientedChart A reg e he σ).symm w`
directly via `map_target` and `right_inv` without unfolding `invFun`'s `dite`. -/
private lemma leafOrientedChart_symm_data
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) {x : E3} (reg : x ∈ L \ S) :
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := LeafOrientedDoubleCover.topology A reg
    ∀ (e : OpenPartialHomeomorph (IntrinsicBlowdownLeaf A x) ℂ)
      (he : e ∈ atlas ℂ (IntrinsicBlowdownLeaf A x)) (σ : Bool) (w : ℂ)
      (_hw : w ∈ (leafOrientedChart A reg e he σ).target),
      let flip : ℂ ≃ₜ ℂ := if σ then Homeomorph.refl ℂ else Complex.conjCLE.toHomeomorph
      flip.symm w ∈ e.target ∧
      ((leafOrientedChart A reg e he σ).symm w).point = e.symm (flip.symm w) ∧
      ((leafOrientedChart A reg e he σ).symm w).normal =
        (if σ then (1 : ℝ) else -1) •
          harmonicChartNormal (IntrinsicBlowdownLeaf.cartesian A ∘ e.symm) (flip.symm w) := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := LeafOrientedDoubleCover.topology A reg
  intro e he σ w hw
  let c := leafOrientedChart A reg e he σ
  have hsrc : c.symm w ∈ c.source := c.map_target hw
  have himg : c (c.symm w) = w := c.right_inv hw
  cases σ
  · have hpt_src : (c.symm w).point ∈ e.source := hsrc.1
    have he_eq : e (c.symm w).point = star w :=
      (star_star _).symm.trans (congrArg star (himg : star (e (c.symm w).point) = w))
    refine ⟨by change star w ∈ e.target; rw [← he_eq]; exact e.map_source hpt_src, ?_, ?_⟩
    · change (c.symm w).point = e.symm (star w)
      conv_rhs => rw [← he_eq]
      exact (e.left_inv hpt_src).symm
    · change (c.symm w).normal = (-1 : ℝ) • harmonicChartNormal _ (star w)
      conv_rhs => rw [← he_eq]
      exact hsrc.2
  · have hpt_src : (c.symm w).point ∈ e.source := hsrc.1
    have he_eq : e (c.symm w).point = w := himg
    refine ⟨by change w ∈ e.target; rw [← he_eq]; exact e.map_source hpt_src, ?_, ?_⟩
    · change (c.symm w).point = e.symm w
      conv_rhs => rw [← he_eq]
      exact (e.left_inv hpt_src).symm
    · change (c.symm w).normal = (1 : ℝ) • harmonicChartNormal _ w
      conv_rhs => rw [← he_eq]
      exact hsrc.2

/-- Stereographic projection of the oriented Gauss map from `m` in the oriented orthonormal basis `(e₁, e₂, m)`. -/
def leafOrientedStereoGauss {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) {x : E3} (reg : x ∈ L \ S)
    (e₁ e₂ m : Fin 3 → ℝ) (q : LeafOrientedComponent A reg) : ℂ :=
  ⟨(q.1.normal ⬝ᵥ e₁) / (1 - q.1.normal ⬝ᵥ m), (q.1.normal ⬝ᵥ e₂) / (1 - q.1.normal ⬝ᵥ m)⟩

/-- **Enneper–Weierstrass Holomorphicity on `LeafOrientedComponent A reg`**:
wherever the oriented normal omits `m` (`q.1.normal ⬝ᵥ m < 1`), the stereographic Gauss map
`leafOrientedStereoGauss A reg e₁ e₂ m` is complex-analytic (`ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω`). -/
theorem leafOrientedStereoGauss_contMDiffAt
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) {x : E3} (reg : x ∈ L \ S)
    {e₁ e₂ m : Fin 3 → ℝ}
    (hdot : ∀ u v : Fin 3 → ℝ,
      u ⬝ᵥ v = (u ⬝ᵥ e₁) * (v ⬝ᵥ e₁) + (u ⬝ᵥ e₂) * (v ⬝ᵥ e₂) + (u ⬝ᵥ m) * (v ⬝ᵥ m))
    (hcross : ∀ u v : Fin 3 → ℝ,
      (u ⨯₃ v) ⬝ᵥ e₁ = (u ⬝ᵥ e₂) * (v ⬝ᵥ m) - (u ⬝ᵥ m) * (v ⬝ᵥ e₂) ∧
      (u ⨯₃ v) ⬝ᵥ e₂ = (u ⬝ᵥ m) * (v ⬝ᵥ e₁) - (u ⬝ᵥ e₁) * (v ⬝ᵥ m) ∧
      (u ⨯₃ v) ⬝ᵥ m = (u ⬝ᵥ e₁) * (v ⬝ᵥ e₂) - (u ⬝ᵥ e₂) * (v ⬝ᵥ e₁))
    (q : LeafOrientedComponent A reg) (hmiss : q.1.normal ⬝ᵥ m < 1) :
    letI := LeafOrientedComponent.topology A reg
    letI := LeafOrientedComponent.chartedSpace A reg
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (leafOrientedStereoGauss A reg e₁ e₂ m) q := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := LeafOrientedDoubleCover.topology A reg
  let _ := LeafOrientedDoubleCover.chartedSpace A reg
  let _ := LeafOrientedDoubleCover.isManifold_complex A reg
  let _ := LeafOrientedComponent.topology A reg
  let _ := LeafOrientedComponent.chartedSpace A reg
  let _ := LeafOrientedComponent.isManifold_complex A reg
  let e_base := chartAt ℂ q.1.point
  have he_base : e_base ∈ atlas ℂ (IntrinsicBlowdownLeaf A x) := chart_mem_atlas ℂ q.1.point
  let σ : Bool := decide (q.1.normal = harmonicChartNormal
    (IntrinsicBlowdownLeaf.cartesian A ∘ e_base.symm) (e_base q.1.point))
  let c_dbl := leafOrientedChart A reg e_base he_base σ
  have hchart_dbl : chartAt ℂ q.1 = c_dbl := rfl
  let c_comp := chartAt ℂ q
  let z₀ : ℂ := c_comp q
  have hq_src : q ∈ c_comp.source := mem_chart_source ℂ q
  have hz₀_tgt : z₀ ∈ c_comp.target := c_comp.map_source hq_src
  have hcomp_src_sub : ∀ p : LeafOrientedComponent A reg, p ∈ c_comp.source → p.1 ∈ c_dbl.source := by
    intro p hp
    have h1 : p ∈ (c_dbl.subtypeRestr (s := LeafOrientedComponent.asOpen A reg) ⟨q⟩).source := hp
    rw [OpenPartialHomeomorph.subtypeRestr_source] at h1
    exact h1
  have hcomp_symm_val : ∀ w ∈ c_comp.target, (c_comp.symm w).1 = c_dbl.symm w := fun w hw => by
    have h1 : c_dbl (c_comp.symm w).1 = w := c_comp.right_inv hw
    have h2 : (c_comp.symm w).1 ∈ c_dbl.source := hcomp_src_sub _ (c_comp.map_target hw)
    exact (c_dbl.left_inv h2).symm.trans (congrArg c_dbl.symm h1)
  have hcomp_tgt_sub : c_comp.target ⊆ c_dbl.target := fun w hw => by
    have h1 : c_dbl (c_comp.symm w).1 = w := c_comp.right_inv hw
    have h2 : (c_comp.symm w).1 ∈ c_dbl.source := hcomp_src_sub _ (c_comp.map_target hw)
    rw [← h1]; exact c_dbl.map_source h2
  let flip : ℂ ≃ₜ ℂ := if σ then Homeomorph.refl ℂ else Complex.conjCLE.toHomeomorph
  have hflip_tgt : ∀ w ∈ c_dbl.target, flip.symm w ∈ e_base.target := fun w hw =>
    (leafOrientedChart_symm_data A reg e_base he_base σ w hw).1
  -- Choose a ball `ball z₀ r ⊆ c_comp.target` where `(c_comp.symm w).1.normal ⬝ᵥ m < 1`
  let hcont_n : Continuous (fun w : LeafOrientedComponent A reg => w.1.normal ⬝ᵥ m) :=
    ((continuous_pi fun j => (continuous_apply j).comp
      ((LeafOrientedDoubleCover.continuous_normal A reg).comp continuous_subtype_val)).dotProduct continuous_const)
  have hmiss_open : IsOpen ((fun w : LeafOrientedComponent A reg => w.1.normal ⬝ᵥ m) ⁻¹' Iio 1) :=
    isOpen_Iio.preimage hcont_n
  have hgood_open : IsOpen (c_comp.target ∩ c_comp.symm ⁻¹'
      ((fun w : LeafOrientedComponent A reg => w.1.normal ⬝ᵥ m) ⁻¹' Iio 1)) :=
    c_comp.isOpen_inter_preimage_symm hmiss_open
  have hz₀_good : z₀ ∈ c_comp.target ∩ c_comp.symm ⁻¹'
      ((fun w : LeafOrientedComponent A reg => w.1.normal ⬝ᵥ m) ⁻¹' Iio 1) := by
    refine ⟨hz₀_tgt, ?_⟩
    change (c_comp.symm (c_comp q)).1.normal ⬝ᵥ m < 1
    rw [c_comp.left_inv hq_src]; exact hmiss
  obtain ⟨r, hr, hball_sub⟩ := Metric.isOpen_iff.mp hgood_open z₀ hz₀_good
  -- Local position map `X : ℂ → Fin 3 → ℝ` on `ball z₀ r`
  let Y := IntrinsicBlowdownLeaf.cartesian A (x := x)
  let X : ℂ → Fin 3 → ℝ := fun w => Y (e_base.symm (flip.symm w))
  have hX_harm : ∀ v : Fin 3 → ℝ, HarmonicOnNhd (fun w => X w ⬝ᵥ v) (ball z₀ r) := by
    intro v
    have hbase_harm : HarmonicOnNhd (fun u => Y (e_base.symm u) ⬝ᵥ v) (ball (flip.symm z₀) r) := by
      intro u hu
      have hu_tgt : u ∈ e_base.target := by
        have hfu : flip u ∈ ball z₀ r := by
          by_cases hσ : σ = true
          · simpa [flip, hσ] using hu
          · have hσf : σ = false := Bool.eq_false_iff.mpr hσ
            simp only [flip, hσf, Bool.false_eq_true, ↓reduceIte, mem_ball, dist_eq_norm] at hu ⊢
            have hsub : Complex.conjCLE.toHomeomorph u - z₀ =
                (starRingEnd ℂ) (u - Complex.conjCLE.toHomeomorph.symm z₀) := by
              change (starRingEnd ℂ) u - z₀ = (starRingEnd ℂ) (u - (starRingEnd ℂ) z₀)
              rw [map_sub, Complex.conj_conj]
            rw [hsub, Complex.norm_conj]
            exact hu
        have := hflip_tgt (flip u) (hcomp_tgt_sub (hball_sub hfu).1)
        rwa [flip.symm_apply_apply] at this
      have hcoord : ∀ j : Fin 3, HarmonicAt (fun t => Y (e_base.symm t) j) u :=
        ((A.intrinsicLeaf_chart_geometry reg e_base he_base).2 u hu_tgt).1
      have hlin : (fun t => Y (e_base.symm t) ⬝ᵥ v) =
          fun t => v 0 • Y (e_base.symm t) 0 + (v 1 • Y (e_base.symm t) 1 + v 2 • Y (e_base.symm t) 2) := by
        ext t; simp [dotProduct, Fin.sum_univ_three, smul_eq_mul]; ring
      rw [hlin]
      exact (HarmonicAt.const_smul (c := v 0) (hcoord 0)).add
        ((HarmonicAt.const_smul (c := v 1) (hcoord 1)).add (HarmonicAt.const_smul (c := v 2) (hcoord 2)))
    by_cases hσ : σ = true
    · have hXeq : (fun w => X w ⬝ᵥ v) = (fun u => Y (e_base.symm u) ⬝ᵥ v) := by
        ext w; simp [X, flip, hσ]
      have hz_eq : flip.symm z₀ = z₀ := by simp [flip, hσ]
      rw [hXeq]; rwa [hz_eq] at hbase_harm
    · have hσf : σ = false := Bool.eq_false_iff.mpr hσ
      have hXeq : (fun w => X w ⬝ᵥ v) = (fun u => Y (e_base.symm u) ⬝ᵥ v) ∘ (star : ℂ → ℂ) := by
        ext w; simp only [X, flip, hσf, Bool.false_eq_true, ↓reduceIte, Function.comp_apply]; rfl
      have hz_eq : flip.symm z₀ = star z₀ := by
        simp only [flip, hσf, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [hXeq]
      exact harmonicOnNhd_comp_conj (hz_eq ▸ hbase_harm)
  obtain ⟨F₁, hF₁_an, hF₁_re⟩ := (hX_harm e₁).exists_analyticOnNhd_ball_re_eq
  obtain ⟨F₂, hF₂_an, hF₂_re⟩ := (hX_harm e₂).exists_analyticOnNhd_ball_re_eq
  obtain ⟨F₃, hF₃_an, hF₃_re⟩ := (hX_harm m).exists_analyticOnNhd_ball_re_eq
  let φ₁ : ℂ → ℂ := deriv F₁
  let φ₂ : ℂ → ℂ := deriv F₂
  let φ₃ : ℂ → ℂ := deriv F₃
  have hφ₁_an : AnalyticOnNhd ℂ φ₁ (ball z₀ r) := hF₁_an.deriv
  have hφ₂_an : AnalyticOnNhd ℂ φ₂ (ball z₀ r) := hF₂_an.deriv
  have hφ₃_an : AnalyticOnNhd ℂ φ₃ (ball z₀ r) := hF₃_an.deriv
  -- Pointwise equality `leafOrientedStereoGauss ... (c_comp.symm w) = φ₃ w / (φ₁ w - I * φ₂ w)` on `ball z₀ r`!
  have hformula : ∀ w ∈ ball z₀ r,
      φ₁ w - I * φ₂ w ≠ 0 ∧
      leafOrientedStereoGauss A reg e₁ e₂ m (c_comp.symm w) = φ₃ w / (φ₁ w - I * φ₂ w) := by
    intro w hw
    have hw_tgt : w ∈ c_comp.target := (hball_sub hw).1
    have hw_dbl : w ∈ c_dbl.target := hcomp_tgt_sub hw_tgt
    have hw_miss : (c_comp.symm w).1.normal ⬝ᵥ m < 1 := (hball_sub hw).2
    have hsymm_data := leafOrientedChart_symm_data A reg e_base he_base σ w hw_dbl
    have hfw_tgt : flip.symm w ∈ e_base.target := hsymm_data.1
    obtain ⟨hcd0, hinj0⟩ := (A.intrinsicLeaf_chart_geometry reg e_base he_base).1 (flip.symm w) hfw_tgt
    obtain ⟨_, hconf0, _⟩ := (A.intrinsicLeaf_chart_geometry reg e_base he_base).2 (flip.symm w) hfw_tgt
    -- Conformal + normal data for `X` at `w`
    have hX_geom : DifferentiableAt ℝ X w ∧ ConformalCoordinateDerivatives X w ∧
        Injective (fderiv ℝ X w) ∧ harmonicChartNormal X w = (c_comp.symm w).1.normal := by
      have hnorm_c : (c_comp.symm w).1.normal =
          (if σ then (1 : ℝ) else -1) • harmonicChartNormal (Y ∘ e_base.symm) (flip.symm w) := by
        rw [hcomp_symm_val w hw_tgt]
        exact hsymm_data.2.2
      by_cases hσ : σ = true
      · have hXeq : X = Y ∘ e_base.symm := by ext u; simp [X, flip, hσ]
        have hfw_eq : flip.symm w = w := by simp [flip, hσ]
        rw [hXeq]
        rw [hfw_eq] at hcd0 hconf0 hinj0 hnorm_c
        refine ⟨hcd0.differentiableAt (by simp), hconf0, hinj0, ?_⟩
        rw [hnorm_c]; simp [hσ]
      · have hσf : σ = false := Bool.eq_false_iff.mpr hσ
        have hXeq : X = (Y ∘ e_base.symm) ∘ (star : ℂ → ℂ) := by
          ext u j; simp only [X, flip, hσf, Bool.false_eq_true, ↓reduceIte, Function.comp_apply]; rfl
        have hfw_eq : flip.symm w = star w := by
          simp only [flip, hσf, Bool.false_eq_true, ↓reduceIte]; rfl
        rw [hXeq]
        rw [hfw_eq] at hcd0 hconf0 hinj0 hnorm_c
        have hconj := conformal_conj_data (f := Y ∘ e_base.symm) (z := w)
          (hcd0.differentiableAt (by simp)) hconf0 hinj0
        refine ⟨(hcd0.differentiableAt (by simp)).comp w Complex.conjCLE.differentiableAt,
          hconj.1, hconj.2.1, ?_⟩
        rw [hconj.2.2, hnorm_c]; simp [hσf]
    obtain ⟨hXd, hXconf, hXinj, hXnorm⟩ := hX_geom
    let dx := planePartial 1 X w
    let dy := planePartial I X w
    have hconf_dot := (conformalCoordinateDerivatives_iff_dot hXd).mp hXconf
    have hdx_eq_dy : dx ⬝ᵥ dx = dy ⬝ᵥ dy := hconf_dot.1
    have hdx_perp_dy : dx ⬝ᵥ dy = 0 := hconf_dot.2
    have hE_pos : 0 < dx ⬝ᵥ dx := by
      by_contra hle; push Not at hle
      have hsq : dx 0 ^ 2 + dx 1 ^ 2 + dx 2 ^ 2 ≤ 0 := by
        simpa [dotProduct, Fin.sum_univ_three, sq] using hle
      have h00 : dx 0 = 0 := by nlinarith [sq_nonneg (dx 0), sq_nonneg (dx 1), sq_nonneg (dx 2)]
      have h01 : dx 1 = 0 := by nlinarith [sq_nonneg (dx 0), sq_nonneg (dx 1), sq_nonneg (dx 2)]
      have h02 : dx 2 = 0 := by nlinarith [sq_nonneg (dx 0), sq_nonneg (dx 1), sq_nonneg (dx 2)]
      have h0 : dx = 0 := by funext j; fin_cases j <;> assumption
      have h10 : (1 : ℂ) = 0 := hXinj (by change dx = fderiv ℝ X w 0; rw [h0, map_zero])
      exact one_ne_zero h10
    -- Identify `φ_k w` with `⟨dx ⬝ᵥ v_k, -(dy ⬝ᵥ v_k)⟩`
    have hlin_fderiv : ∀ v : Fin 3 → ℝ,
        fderiv ℝ (fun u => X u ⬝ᵥ v) w 1 = dx ⬝ᵥ v ∧
        fderiv ℝ (fun u => X u ⬝ᵥ v) w I = dy ⬝ᵥ v := by
      intro v
      let L : (Fin 3 → ℝ) →L[ℝ] ℝ :=
        { toFun := fun y => y ⬝ᵥ v
          map_add' := fun a b => add_dotProduct a b v
          map_smul' := fun r a => by simp [smul_dotProduct]
          cont := (continuous_id.dotProduct continuous_const) }
      have hfd := L.hasFDerivAt.comp w hXd.hasFDerivAt
      have h1 := congrArg (fun M : ℂ →L[ℝ] ℝ => M 1) hfd.fderiv
      have hI := congrArg (fun M : ℂ →L[ℝ] ℝ => M I) hfd.fderiv
      exact ⟨h1, hI⟩
    have hφ1_eq : φ₁ w = ⟨dx ⬝ᵥ e₁, -(dy ⬝ᵥ e₁)⟩ := by
      have ⟨hr1, hi1⟩ := analyticAt_deriv_re_im (hF₁_an w hw)
        (Filter.mem_of_superset (isOpen_ball.mem_nhds hw) fun u hu => hF₁_re hu)
      have ⟨h1, hI⟩ := hlin_fderiv e₁
      apply Complex.ext
      · change (deriv F₁ w).re = dx ⬝ᵥ e₁; rw [hr1, h1]
      · change (deriv F₁ w).im = -(dy ⬝ᵥ e₁); linarith [hi1, hI]
    have hφ2_eq : φ₂ w = ⟨dx ⬝ᵥ e₂, -(dy ⬝ᵥ e₂)⟩ := by
      have ⟨hr2, hi2⟩ := analyticAt_deriv_re_im (hF₂_an w hw)
        (Filter.mem_of_superset (isOpen_ball.mem_nhds hw) fun u hu => hF₂_re hu)
      have ⟨h1, hI⟩ := hlin_fderiv e₂
      apply Complex.ext
      · change (deriv F₂ w).re = dx ⬝ᵥ e₂; rw [hr2, h1]
      · change (deriv F₂ w).im = -(dy ⬝ᵥ e₂); linarith [hi2, hI]
    have hφ3_eq : φ₃ w = ⟨dx ⬝ᵥ m, -(dy ⬝ᵥ m)⟩ := by
      have ⟨hr3, hi3⟩ := analyticAt_deriv_re_im (hF₃_an w hw)
        (Filter.mem_of_superset (isOpen_ball.mem_nhds hw) fun u hu => hF₃_re hu)
      have ⟨h1, hI⟩ := hlin_fderiv m
      apply Complex.ext
      · change (deriv F₃ w).re = dx ⬝ᵥ m; rw [hr3, h1]
      · change (deriv F₃ w).im = -(dy ⬝ᵥ m); linarith [hi3, hI]
    -- Apply pure algebraic Enneper–Weierstrass identity!
    have ha_sum : (dx ⬝ᵥ e₁) ^ 2 + (dx ⬝ᵥ e₂) ^ 2 + (dx ⬝ᵥ m) ^ 2 = dx ⬝ᵥ dx := by
      have := hdot dx dx; linarith
    have hb_sum : (dy ⬝ᵥ e₁) ^ 2 + (dy ⬝ᵥ e₂) ^ 2 + (dy ⬝ᵥ m) ^ 2 = dx ⬝ᵥ dx := by
      have := hdot dy dy; linarith [hdx_eq_dy]
    have hab_sum : (dx ⬝ᵥ e₁) * (dy ⬝ᵥ e₁) + (dx ⬝ᵥ e₂) * (dy ⬝ᵥ e₂) + (dx ⬝ᵥ m) * (dy ⬝ᵥ m) = 0 := by
      have := hdot dx dy; linarith [hdx_perp_dy]
    have ⟨_, hnorm_den, hprod⟩ := conformal_stereographic_algebra
      (dx ⬝ᵥ e₁) (dx ⬝ᵥ e₂) (dx ⬝ᵥ m) (dy ⬝ᵥ e₁) (dy ⬝ᵥ e₂) (dy ⬝ᵥ m) (dx ⬝ᵥ dx)
      hE_pos ha_sum hb_sum hab_sum
    -- Identify `harmonicChartNormal X w ⬝ᵥ {e₁, e₂, m}` with `N₁, N₂, N₃`
    have hE_ne : dx ⬝ᵥ dx ≠ 0 := hE_pos.ne'
    have hN_formula : ∀ v : Fin 3 → ℝ,
        (c_comp.symm w).1.normal ⬝ᵥ v = ((dx ⨯₃ dy) ⬝ᵥ v) / (dx ⬝ᵥ dx) := fun v => by
      rw [← hXnorm]
      change ((dx ⬝ᵥ dx)⁻¹ • (dx ⨯₃ dy)) ⬝ᵥ v = _
      rw [smul_dotProduct, smul_eq_mul, div_eq_inv_mul]
    obtain ⟨hcr1, hcr2, hcr3⟩ := hcross dx dy
    have hN1 : (c_comp.symm w).1.normal ⬝ᵥ e₁ = ((dx ⬝ᵥ e₂) * (dy ⬝ᵥ m) - (dx ⬝ᵥ m) * (dy ⬝ᵥ e₂)) / (dx ⬝ᵥ dx) := by
      rw [hN_formula e₁, hcr1]
    have hN2 : (c_comp.symm w).1.normal ⬝ᵥ e₂ = ((dx ⬝ᵥ m) * (dy ⬝ᵥ e₁) - (dx ⬝ᵥ e₁) * (dy ⬝ᵥ m)) / (dx ⬝ᵥ dx) := by
      rw [hN_formula e₂, hcr2]
    have hN3 : (c_comp.symm w).1.normal ⬝ᵥ m = ((dx ⬝ᵥ e₁) * (dy ⬝ᵥ e₂) - (dx ⬝ᵥ e₂) * (dy ⬝ᵥ e₁)) / (dx ⬝ᵥ dx) := by
      rw [hN_formula m, hcr3]
    have h1mN3_pos : 0 < 1 - (c_comp.symm w).1.normal ⬝ᵥ m := by linarith
    have hden_pos : 0 < Complex.normSq (φ₁ w - I * φ₂ w) := by
      rw [hφ1_eq, hφ2_eq, hnorm_den, ← hN3]
      exact mul_pos hE_pos (sq_pos_of_pos h1mN3_pos)
    have hden_ne : φ₁ w - I * φ₂ w ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hden_pos; exact lt_irrefl 0 hden_pos
    refine ⟨hden_ne, ?_⟩
    rw [eq_div_iff hden_ne, mul_comm]
    have hprod' : (φ₁ w - I * φ₂ w) *
        (⟨(c_comp.symm w).1.normal ⬝ᵥ e₁, (c_comp.symm w).1.normal ⬝ᵥ e₂⟩ : ℂ) =
        φ₃ w * ((1 - (c_comp.symm w).1.normal ⬝ᵥ m : ℝ) : ℂ) := by
      rw [hφ1_eq, hφ2_eq, hφ3_eq, hN1, hN2, hN3]
      exact hprod
    have h1mN3_c : ((1 - (c_comp.symm w).1.normal ⬝ᵥ m : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr h1mN3_pos.ne'
    have hst_mul : leafOrientedStereoGauss A reg e₁ e₂ m (c_comp.symm w) *
        ((1 - (c_comp.symm w).1.normal ⬝ᵥ m : ℝ) : ℂ) =
        (⟨(c_comp.symm w).1.normal ⬝ᵥ e₁, (c_comp.symm w).1.normal ⬝ᵥ e₂⟩ : ℂ) := by
      apply Complex.ext <;>
        simp [leafOrientedStereoGauss, div_mul_cancel₀ _ h1mN3_pos.ne']
    apply mul_right_cancel₀ h1mN3_c
    rw [mul_assoc, hst_mul]
    exact hprod'
  -- Conclude `ContMDiffAt` from `AnalyticAt` on `ball z₀ r`!
  rw [contMDiffAt_iff]
  refine ⟨?_, ?_⟩
  · have hden_ne : φ₁ z₀ - I * φ₂ z₀ ≠ 0 := (hformula z₀ (mem_ball_self hr)).1
    have hrat_an : AnalyticAt ℂ (fun w => φ₃ w / (φ₁ w - I * φ₂ w)) z₀ :=
      (hφ₃_an z₀ (mem_ball_self hr)).div
        ((hφ₁_an z₀ (mem_ball_self hr)).sub (analyticAt_const.mul (hφ₂_an z₀ (mem_ball_self hr)))) hden_ne
    have hev : leafOrientedStereoGauss A reg e₁ e₂ m =ᶠ[𝓝 q]
        fun p => (fun w => φ₃ w / (φ₁ w - I * φ₂ w)) (c_comp p) := by
      have hnbd : c_comp.source ∩ c_comp ⁻¹' ball z₀ r ∈ 𝓝 q :=
        (c_comp.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hq_src, mem_ball_self hr⟩
      filter_upwards [hnbd] with p hp
      have h1 := (hformula (c_comp p) hp.2).2
      rw [c_comp.left_inv hp.1] at h1
      exact h1
    exact (ContinuousAt.comp (g := fun w => φ₃ w / (φ₁ w - I * φ₂ w)) (f := c_comp)
      hrat_an.continuousAt (c_comp.continuousAt hq_src)).congr hev.symm
  · have hden_ne : φ₁ z₀ - I * φ₂ z₀ ≠ 0 := (hformula z₀ (mem_ball_self hr)).1
    have hrat_an : AnalyticAt ℂ (fun w => φ₃ w / (φ₁ w - I * φ₂ w)) z₀ :=
      (hφ₃_an z₀ (mem_ball_self hr)).div
        ((hφ₁_an z₀ (mem_ball_self hr)).sub (analyticAt_const.mul (hφ₂_an z₀ (mem_ball_self hr)))) hden_ne
    have hev : (leafOrientedStereoGauss A reg e₁ e₂ m ∘ c_comp.symm) =ᶠ[𝓝 z₀]
        (fun w => φ₃ w / (φ₁ w - I * φ₂ w)) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with w hw
      exact (hformula w hw).2
    exact (hrat_an.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt

/-! ## Section 4: Unconditional Gauss-Cap Omission Planarity Theorem -/

/-- Helper: every normal on `LeafOrientedDoubleCover` has unit Euclidean norm (`n ⬝ᵥ n = 1`). -/
private lemma leafOriented_normal_unit
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) {x : E3} (reg : x ∈ L \ S)
    (p : LeafOrientedDoubleCover A reg) :
    p.normal ⬝ᵥ p.normal = 1 := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let e := chartAt ℂ p.point
  have he : e ∈ atlas ℂ (IntrinsicBlowdownLeaf A x) := chart_mem_atlas ℂ p.point
  have hz : e p.point ∈ e.target := e.map_source (mem_chart_source ℂ p.point)
  obtain ⟨hcd, hinj⟩ := (A.intrinsicLeaf_chart_geometry reg e he).1 (e p.point) hz
  obtain ⟨_, hconf, _⟩ := (A.intrinsicLeaf_chart_geometry reg e he).2 (e p.point) hz
  let dx := planePartial 1 (IntrinsicBlowdownLeaf.cartesian A ∘ e.symm) (e p.point)
  let dy := planePartial I (IntrinsicBlowdownLeaf.cartesian A ∘ e.symm) (e p.point)
  have hdot := (conformalCoordinateDerivatives_iff_dot (hcd.differentiableAt (by simp))).mp hconf
  have hE_pos : 0 < dx ⬝ᵥ dx := by
    by_contra hle; push Not at hle
    have hsq : dx 0 ^ 2 + dx 1 ^ 2 + dx 2 ^ 2 ≤ 0 := by
      simpa [dotProduct, Fin.sum_univ_three, sq] using hle
    have h00 : dx 0 = 0 := by nlinarith [sq_nonneg (dx 0), sq_nonneg (dx 1), sq_nonneg (dx 2)]
    have h01 : dx 1 = 0 := by nlinarith [sq_nonneg (dx 0), sq_nonneg (dx 1), sq_nonneg (dx 2)]
    have h02 : dx 2 = 0 := by nlinarith [sq_nonneg (dx 0), sq_nonneg (dx 1), sq_nonneg (dx 2)]
    have h0 : dx = 0 := by funext j; fin_cases j <;> assumption
    exact one_ne_zero (hinj (by change dx = fderiv ℝ (IntrinsicBlowdownLeaf.cartesian A ∘ e.symm) (e p.point) 0; rw [h0, map_zero]))
  have hdx_dy : dx ⬝ᵥ dx = dy ⬝ᵥ dy := hdot.1
  have hdx_p : dx ⬝ᵥ dy = 0 := hdot.2
  have hunit : harmonicChartNormal (IntrinsicBlowdownLeaf.cartesian A ∘ e.symm) (e p.point) ⬝ᵥ
      harmonicChartNormal (IntrinsicBlowdownLeaf.cartesian A ∘ e.symm) (e p.point) = 1 := by
    change ((dx ⬝ᵥ dx)⁻¹ • (dx ⨯₃ dy)) ⬝ᵥ ((dx ⬝ᵥ dx)⁻¹ • (dx ⨯₃ dy)) = 1
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, cross3_dot_self,
        ← hdx_dy, hdx_p]
    field_simp [hE_pos.ne']
    ring
  rcases p.mem with h | h
  · rw [h]; exact hunit
  · rw [h, neg_dotProduct, dotProduct_neg, neg_neg]; exact hunit

/-- Helper: if `q.1.normal = n₀` everywhere on `LeafOrientedComponent A reg`, then
`IntrinsicBlowdownLeaf.cartesian A · ⬝ᵥ n₀` is constant on `A.leaf x`. -/
private lemma const_height_of_const_normal_on_component
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) {x : E3} (reg : x ∈ L \ S)
    {n₀ : Fin 3 → ℝ} (hconst_n : ∀ q : LeafOrientedComponent A reg, q.1.normal = n₀) :
    ∃ c : ℝ, ∀ y ∈ A.leaf x, n₀ ⬝ᵥ y.ofLp = c := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := LeafOrientedDoubleCover.topology A reg
  let _ := LeafOrientedDoubleCover.chartedSpace A reg
  let _ := LeafOrientedComponent.topology A reg
  let _ := LeafOrientedComponent.chartedSpace A reg
  let _ := LeafOrientedComponent.connectedSpace A reg
  let Y := IntrinsicBlowdownLeaf.cartesian A (x := x)
  let h : LeafOrientedComponent A reg → ℝ := fun q => n₀ ⬝ᵥ Y q.1.point
  have hloc : IsLocallyConstant h := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro q
    let e := chartAt ℂ q.1.point
    have he : e ∈ atlas ℂ (IntrinsicBlowdownLeaf A x) := chart_mem_atlas ℂ q.1.point
    let σ : Bool := decide (q.1.normal = harmonicChartNormal (Y ∘ e.symm) (e q.1.point))
    let c_dbl := leafOrientedChart A reg e he σ
    let c_comp := chartAt ℂ q
    have hq_src : q ∈ c_comp.source := mem_chart_source ℂ q
    have hz₀_tgt : c_comp q ∈ c_comp.target := c_comp.map_source hq_src
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp c_comp.open_target (c_comp q) hz₀_tgt
    let flip : ℂ ≃ₜ ℂ := if σ then Homeomorph.refl ℂ else Complex.conjCLE.toHomeomorph
    have hcomp_src_sub : ∀ p : LeafOrientedComponent A reg, p ∈ c_comp.source → p.1 ∈ c_dbl.source := by
      intro p hp
      have h1 : p ∈ (c_dbl.subtypeRestr (s := LeafOrientedComponent.asOpen A reg) ⟨q⟩).source := hp
      rw [OpenPartialHomeomorph.subtypeRestr_source] at h1
      exact h1
    have hcomp_symm_val : ∀ w ∈ c_comp.target, (c_comp.symm w).1 = c_dbl.symm w := fun w hw => by
      have h1 : c_dbl (c_comp.symm w).1 = w := c_comp.right_inv hw
      have h2 : (c_comp.symm w).1 ∈ c_dbl.source := hcomp_src_sub _ (c_comp.map_target hw)
      exact (c_dbl.left_inv h2).symm.trans (congrArg c_dbl.symm h1)
    have hcomp_tgt_sub : c_comp.target ⊆ c_dbl.target := fun w hw => by
      have h1 : c_dbl (c_comp.symm w).1 = w := c_comp.right_inv hw
      have h2 : (c_comp.symm w).1 ∈ c_dbl.source := hcomp_src_sub _ (c_comp.map_target hw)
      rw [← h1]; exact c_dbl.map_source h2
    -- Show `fderiv ℝ (h ∘ c_comp.symm) w = 0` on `ball (c_comp q) r`
    let g_loc : ℂ → ℝ := fun w => n₀ ⬝ᵥ Y (e.symm (flip.symm w))
    have hg_eq : ∀ w ∈ ball (c_comp q) r, h (c_comp.symm w) = g_loc w := fun w hw => by
      have hwt := hball hw
      have hwd := hcomp_tgt_sub hwt
      have hsymm_data := leafOrientedChart_symm_data A reg e he σ w hwd
      change n₀ ⬝ᵥ Y (c_comp.symm w).1.point = n₀ ⬝ᵥ Y (e.symm (flip.symm w))
      rw [hcomp_symm_val w hwt, hsymm_data.2.1]
    have hg_fd : ∀ w ∈ ball (c_comp q) r, HasFDerivAt g_loc (0 : ℂ →L[ℝ] ℝ) w := by
      intro w hw
      have hwt := hball hw
      have hwd := hcomp_tgt_sub hwt
      have hsymm_data := leafOrientedChart_symm_data A reg e he σ w hwd
      have hfw : flip.symm w ∈ e.target := hsymm_data.1
      obtain ⟨hcd0, hinj0⟩ := (A.intrinsicLeaf_chart_geometry reg e he).1 (flip.symm w) hfw
      obtain ⟨_, hconf0, _⟩ := (A.intrinsicLeaf_chart_geometry reg e he).2 (flip.symm w) hfw
      let X : ℂ → Fin 3 → ℝ := fun u => Y (e.symm (flip.symm u))
      have hXd : DifferentiableAt ℝ X w := by
        by_cases hσ : σ = true
        · have hXeq : X = Y ∘ e.symm := by ext u; simp [X, flip, hσ]
          have hfw_eq : flip.symm w = w := by simp [flip, hσ]
          rw [hXeq]; rw [hfw_eq] at hcd0; exact hcd0.differentiableAt (by simp)
        · have hσf : σ = false := Bool.eq_false_iff.mpr hσ
          have hXeq : X = (Y ∘ e.symm) ∘ (star : ℂ → ℂ) := by
            ext u j; simp only [X, flip, hσf, Bool.false_eq_true, ↓reduceIte, Function.comp_apply]; rfl
          have hfw_eq : flip.symm w = star w := by
            simp only [flip, hσf, Bool.false_eq_true, ↓reduceIte]; rfl
          rw [hXeq]; rw [hfw_eq] at hcd0
          exact (hcd0.differentiableAt (by simp)).comp w Complex.conjCLE.differentiableAt
      have hXnorm : harmonicChartNormal X w = n₀ := by
        rw [← hconst_n (c_comp.symm w), hcomp_symm_val w hwt, hsymm_data.2.2]
        by_cases hσ : σ = true
        · have hXeq : X = Y ∘ e.symm := by ext u; simp [X, flip, hσ]
          have hfw_eq : flip.symm w = w := by simp [flip, hσ]
          rw [hXeq, hfw_eq]; simp [hσ]; rfl
        · have hσf : σ = false := Bool.eq_false_iff.mpr hσ
          have hXeq : X = (Y ∘ e.symm) ∘ (star : ℂ → ℂ) := by
            ext u j; simp only [X, flip, hσf, Bool.false_eq_true, ↓reduceIte, Function.comp_apply]; rfl
          have hfw_eq : flip.symm w = star w := by
            simp only [flip, hσf, Bool.false_eq_true, ↓reduceIte]; rfl
          rw [hfw_eq] at hcd0 hconf0 hinj0
          have hconj := conformal_conj_data (f := Y ∘ e.symm) (z := w)
            (hcd0.differentiableAt (by simp)) hconf0 hinj0
          rw [hXeq, hconj.2.2, hfw_eq]; simp [hσf]; rfl
      let L : (Fin 3 → ℝ) →L[ℝ] ℝ :=
        { toFun := fun v => n₀ ⬝ᵥ v
          map_add' := fun a b => dotProduct_add n₀ a b
          map_smul' := fun r a => by simp [dotProduct_smul]
          cont := continuous_const.dotProduct continuous_id }
      have hfd := L.hasFDerivAt.comp w hXd.hasFDerivAt
      have hzero : L.comp (fderiv ℝ X w) = 0 := by
        ext v
        have hv : v = v.re • (1 : ℂ) + v.im • I := by apply Complex.ext <;> simp
        rw [hv, map_add, map_smul, map_smul]
        have h1 : L (fderiv ℝ X w 1) = 0 := by
          change n₀ ⬝ᵥ planePartial 1 X w = 0
          rw [← hXnorm]
          change ((planePartial 1 X w ⬝ᵥ planePartial 1 X w)⁻¹ • (planePartial 1 X w ⨯₃ planePartial I X w)) ⬝ᵥ planePartial 1 X w = 0
          rw [smul_dotProduct, cross3_dot_self_left, smul_zero]
        have hI : L (fderiv ℝ X w I) = 0 := by
          change n₀ ⬝ᵥ planePartial I X w = 0
          rw [← hXnorm]
          change ((planePartial 1 X w ⬝ᵥ planePartial 1 X w)⁻¹ • (planePartial 1 X w ⨯₃ planePartial I X w)) ⬝ᵥ planePartial I X w = 0
          rw [smul_dotProduct, cross3_dot_self_right, smul_zero]
        change (v.re • L (fderiv ℝ X w 1) + v.im • L (fderiv ℝ X w I)) = 0
        rw [h1, hI]; simp
      rw [← hzero]
      exact hfd
    have hg_const : ∀ w ∈ ball (c_comp q) r, g_loc w = g_loc (c_comp q) := fun w hw =>
      (convex_ball (c_comp q) r).is_const_of_fderivWithin_eq_zero
        (fun u hu => (hg_fd u hu).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [fderivWithin_of_isOpen isOpen_ball hu]
          exact (hg_fd u hu).fderiv)
        hw (mem_ball_self hr)
    have hnbd : c_comp.source ∩ c_comp ⁻¹' ball (c_comp q) r ∈ 𝓝 q :=
      (c_comp.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hq_src, mem_ball_self hr⟩
    filter_upwards [hnbd] with p hp
    have h1 := hg_eq (c_comp p) hp.2
    rw [c_comp.left_inv hp.1] at h1
    have h2 := hg_eq (c_comp q) (mem_ball_self hr)
    rw [c_comp.left_inv hq_src] at h2
    rw [h1, h2, hg_const (c_comp p) hp.2]
  let q₀ : LeafOrientedComponent A reg := ⟨LeafOrientedDoubleCover.basePoint A reg, mem_connectedComponent⟩
  refine ⟨h q₀, fun y hy => ?_⟩
  obtain ⟨q, hq⟩ := LeafOrientedComponent.surjective_proj A reg ⟨y, hy⟩
  have hpos : q.1.point.position = y := congrArg IntrinsicBlowdownLeaf.position hq
  have hEq : h q = h q₀ := congrFun (hloc.eq_const q₀) q
  simpa only [h, Y, IntrinsicBlowdownLeaf.cartesian, hpos] using hEq

/-- **Unconditional Gauss-Cap Planarity Theorem** (Osserman/Bernstein parabolic–hyperbolic dichotomy):
On ANY single-accumulation double blowdown leaf `A.leaf x` (`o ∉ A.leaf x`, `closure (A.leaf x) ∩ S ⊆ {o}`),
if the oriented Gauss map `LeafOrientedComponent A reg → S²` omits **any** open spherical cap
`{u ∈ S² | u · m > 1 - ε}` (`m ⬝ᵥ m = 1`, `ε > 0`), then `A.leaf x` is **UNCONDITIONALLY FLAT**
(zero `ExactOrderedAreaJacobiComparison`, zero `RiemannianMetricComplete`, zero `OneSidedEmbeddedMinimalDiskEstimate`,
zero halfspace hypothesis)! -/
theorem BlowdownRegularAtlas.single_accumulation_double_leaf_planar_of_gauss_omits_cap
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x : E3} (reg : x ∈ L \ S) (p : IntrinsicBlowdownLeaf A x)
    (double : HasDoubleNormalSheets s N a l S L p.position)
    {o : E3} (absent : o ∉ A.leaf x) (only : closure (A.leaf x) ∩ S ⊆ {o})
    {m : Fin 3 → ℝ} (hm_unit : m ⬝ᵥ m = 1) {ε : ℝ} (hε : 0 < ε)
    (homit : ∀ q : LeafOrientedComponent A reg, q.1.normal ⬝ᵥ m ≤ 1 - ε) :
    ∃ m₀ : E3, ‖m₀‖ = 1 ∧ (∃ c : ℝ, ∀ y ∈ A.leaf x, ⟪y, m₀⟫_ℝ = c) ∧
      (∀ y ∈ A.leaf x, ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, m₀⟫_ℝ = 0) := by
  let _ := A.intrinsicLeafTopology reg
  let _ := A.intrinsicLeafChartedSpace reg
  let _ := A.intrinsicLeaf_isManifold reg
  let _ := LeafOrientedDoubleCover.topology A reg
  let _ := LeafOrientedDoubleCover.chartedSpace A reg
  let _ := LeafOrientedDoubleCover.isManifold_complex A reg
  let _ := LeafOrientedComponent.topology A reg
  let _ := LeafOrientedComponent.chartedSpace A reg
  let _ := LeafOrientedComponent.isManifold_complex A reg
  let _ := LeafOrientedComponent.t2Space A reg
  let _ := LeafOrientedComponent.connectedSpace A reg
  let _ := LeafOrientedComponent.pathConnectedSpace A reg
  have _ : NoncompactSpace (LeafOrientedComponent A reg) :=
    LeafOrientedComponent.noncompactSpace A reg (A.intrinsicLeaf_noncompact reg)
  let base₀ : LeafOrientedComponent A reg :=
    ⟨LeafOrientedDoubleCover.basePoint A reg, mem_connectedComponent⟩
  let _ := UniversalCoverSpace.topology base₀
  let _ := UniversalCoverSpace.chartedSpace base₀
  let _ := UniversalCoverSpace.isManifold_complex base₀
  let _ := UniversalCoverSpace.t2Space base₀
  let _ := UniversalCoverSpace.simplyConnectedSpace base₀
  let _ := UniversalCoverSpace.noncompactSpace base₀
  rcases perron_green_dichotomy (M := UniversalCoverSpace (LeafOrientedComponent A reg) base₀)
      (UniversalCoverSpace.base base₀) with hhyp_U | hpar_U
  · -- Case 1: Universal cover is hyperbolic → unconditionally planar!
    obtain ⟨m_vec, c, hm_dot, hflat⟩ := A.single_accumulation_double_leaf_planar_of_universalCover_hyperbolic
      hN_cont hN_unit hN_perp hfiner regular hits outside reg p double o absent only hhyp_U
    let m₀ : E3 := WithLp.toLp 2 m_vec
    have hm₀_norm : ‖m₀‖ = 1 := by
      have hsq : ‖m₀‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        simpa only [m₀, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using hm_dot
      nlinarith [norm_nonneg m₀]
    have hconst : ∀ y ∈ A.leaf x, ⟪y, m₀⟫_ℝ = c := fun y hy => by
      simpa only [m₀, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using hflat y hy
    have hconst_T : A.leaf x ⊆ {y : E3 | innerSL ℝ m₀ y = c} := fun y hy => by
      change ⟪m₀, y⟫_ℝ = c; rw [real_inner_comm]; exact hconst y hy
    exact ⟨m₀, hm₀_norm, ⟨c, hconst⟩, fun y hy v hv =>
      (real_inner_comm _ _).trans (A.leaf_tangent_of_constant_height reg (innerSL ℝ m₀) hconst_T y hy v hv)⟩
  · -- Case 2: Universal cover is parabolic → bounded holomorphic stereographic Gauss map is constant!
    obtain ⟨e₁, e₂, _, _, _, _, _, _, hdot, hcross⟩ := exists_oriented_onb m hm_unit
    let g_L : LeafOrientedComponent A reg → ℂ := leafOrientedStereoGauss A reg e₁ e₂ m
    have hg_L_hol : ∀ q : LeafOrientedComponent A reg, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g_L q := fun q =>
      leafOrientedStereoGauss_contMDiffAt A reg hdot hcross q (by linarith [homit q])
    let g_U : UniversalCoverSpace (LeafOrientedComponent A reg) base₀ → ℂ := fun u => g_L u.proj
    have hg_U_hol : ∀ u : UniversalCoverSpace (LeafOrientedComponent A reg) base₀,
        ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g_U u := fun u => by
      have hproj_hol : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω UniversalCoverSpace.proj u := by
        rw [contMDiffAt_iff]
        refine ⟨(UniversalCoverSpace.isCoveringMap_proj base₀).continuous.continuousAt, ?_⟩
        let cu := chartAt ℂ u
        let eq := chartAt ℂ u.proj
        have hus : u ∈ cu.source := mem_chart_source ℂ u
        have hev : (eq ∘ UniversalCoverSpace.proj ∘ cu.symm) =ᶠ[𝓝 (cu u)] id := by
          filter_upwards [cu.open_target.mem_nhds (cu.map_source hus)] with z hz
          exact cu.right_inv hz
        exact contDiffWithinAt_id.congr_of_eventuallyEq
          (hev.filter_mono nhdsWithin_le_nhds) hev.self_of_nhds
      exact (hg_L_hol u.proj).comp u hproj_hol
    have hre_sub : ∀ u, SurfaceSubharmonicAt (fun w => (g_U w).re) u := fun u =>
      SurfaceHarmonicGerm.subharmonicAt ⟨g_U, hg_U_hol u, Eventually.of_forall fun _ => rfl⟩
    have him_sub : ∀ u, SurfaceSubharmonicAt (fun w => (g_U w).im) u := fun u =>
      SurfaceHarmonicGerm.subharmonicAt
        ⟨fun w => -I * g_U w, contMDiffAt_const.mul (hg_U_hol u),
          Eventually.of_forall fun w => by simp⟩
    have hcoord_le1 : ∀ q : LeafOrientedComponent A reg,
        (q.1.normal ⬝ᵥ e₁) ≤ 1 ∧ (q.1.normal ⬝ᵥ e₂) ≤ 1 := fun q => by
      have hsq := hdot q.1.normal q.1.normal
      rw [leafOriented_normal_unit A reg q.1] at hsq
      constructor <;> nlinarith [sq_nonneg (q.1.normal ⬝ᵥ e₁), sq_nonneg (q.1.normal ⬝ᵥ e₂),
        sq_nonneg (q.1.normal ⬝ᵥ m)]
    have hre_bdd : ∀ u, (g_U u).re ≤ 1 / ε := fun u => by
      change (u.proj.1.normal ⬝ᵥ e₁) / (1 - u.proj.1.normal ⬝ᵥ m) ≤ 1 / ε
      have hden : ε ≤ 1 - u.proj.1.normal ⬝ᵥ m := by linarith [homit u.proj]
      have hden_pos : 0 < 1 - u.proj.1.normal ⬝ᵥ m := hε.trans_le hden
      calc (u.proj.1.normal ⬝ᵥ e₁) / (1 - u.proj.1.normal ⬝ᵥ m)
          ≤ 1 / (1 - u.proj.1.normal ⬝ᵥ m) := div_le_div_of_nonneg_right (hcoord_le1 u.proj).1 hden_pos.le
        _ ≤ 1 / ε := one_div_le_one_div_of_le hε hden
    have him_bdd : ∀ u, (g_U u).im ≤ 1 / ε := fun u => by
      change (u.proj.1.normal ⬝ᵥ e₂) / (1 - u.proj.1.normal ⬝ᵥ m) ≤ 1 / ε
      have hden : ε ≤ 1 - u.proj.1.normal ⬝ᵥ m := by linarith [homit u.proj]
      have hden_pos : 0 < 1 - u.proj.1.normal ⬝ᵥ m := hε.trans_le hden
      calc (u.proj.1.normal ⬝ᵥ e₂) / (1 - u.proj.1.normal ⬝ᵥ m)
          ≤ 1 / (1 - u.proj.1.normal ⬝ᵥ m) := div_le_div_of_nonneg_right (hcoord_le1 u.proj).2 hden_pos.le
        _ ≤ 1 / ε := one_div_le_one_div_of_le hε hden
    have hre_const := parabolic_subharmonic_bounded_above_const hpar_U hre_sub hre_bdd
    have him_const := parabolic_subharmonic_bounded_above_const hpar_U him_sub him_bdd
    have hnorm_const : ∀ q : LeafOrientedComponent A reg, q.1.normal = base₀.1.normal := by
      intro q
      let u : UniversalCoverSpace (LeafOrientedComponent A reg) base₀ :=
        ⟨q, Quotient.mk _ (PathConnectedSpace.somePath base₀ q)⟩
      have hre_eq : (g_L q).re = (g_L base₀).re := hre_const u (UniversalCoverSpace.base base₀)
      have him_eq : (g_L q).im = (g_L base₀).im := him_const u (UniversalCoverSpace.base base₀)
      have hq_sq : (q.1.normal ⬝ᵥ e₁) ^ 2 + (q.1.normal ⬝ᵥ e₂) ^ 2 + (q.1.normal ⬝ᵥ m) ^ 2 = 1 := by
        have := hdot q.1.normal q.1.normal; rw [leafOriented_normal_unit A reg q.1] at this; linarith
      have hb_sq : (base₀.1.normal ⬝ᵥ e₁) ^ 2 + (base₀.1.normal ⬝ᵥ e₂) ^ 2 + (base₀.1.normal ⬝ᵥ m) ^ 2 = 1 := by
        have := hdot base₀.1.normal base₀.1.normal; rw [leafOriented_normal_unit A reg base₀.1] at this; linarith
      obtain ⟨h1, h2, h3⟩ := stereo_injective_on_sphere hq_sq hb_sq
        (by linarith [homit q]) (by linarith [homit base₀]) hre_eq him_eq
      have hdiff_zero : (q.1.normal - base₀.1.normal) ⬝ᵥ (q.1.normal - base₀.1.normal) = 0 := by
        rw [hdot]
        simp only [sub_dotProduct, h1, h2, h3, sub_self, mul_zero, add_zero]
      have hdiff : q.1.normal - base₀.1.normal = 0 := dotProduct_self_eq_zero.mp hdiff_zero
      exact sub_eq_zero.mp hdiff
    obtain ⟨c, hc⟩ := const_height_of_const_normal_on_component A reg hnorm_const
    let m₀ : E3 := WithLp.toLp 2 base₀.1.normal
    have hm₀_norm : ‖m₀‖ = 1 := by
      have hsq : ‖m₀‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        simpa only [m₀, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
          leafOriented_normal_unit A reg base₀.1
      nlinarith [norm_nonneg m₀]
    have hconst : ∀ y ∈ A.leaf x, ⟪y, m₀⟫_ℝ = c := fun y hy => by
      simpa only [m₀, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using hc y hy
    have hconst_T : A.leaf x ⊆ {y : E3 | innerSL ℝ m₀ y = c} := fun y hy => by
      change ⟪m₀, y⟫_ℝ = c; rw [real_inner_comm]; exact hconst y hy
    exact ⟨m₀, hm₀_norm, ⟨c, hconst⟩, fun y hy v hv =>
      (real_inner_comm _ _).trans (A.leaf_tangent_of_constant_height reg (innerSL ℝ m₀) hconst_T y hy v hv)⟩

/-- Corollary: any single-accumulation double blowdown leaf whose oriented Gauss map lies in
a closed hemisphere `{u ∈ S² | u · m ≥ 0}` is **unconditionally flat**! -/
theorem BlowdownRegularAtlas.single_accumulation_double_leaf_planar_of_gauss_in_hemisphere
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hfiner : (l : Filter ℕ) ≤ atTop)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x : E3} (reg : x ∈ L \ S) (p : IntrinsicBlowdownLeaf A x)
    (double : HasDoubleNormalSheets s N a l S L p.position)
    {o : E3} (absent : o ∉ A.leaf x) (only : closure (A.leaf x) ∩ S ⊆ {o})
    {m : Fin 3 → ℝ} (hm_unit : m ⬝ᵥ m = 1)
    (hhemi : ∀ q : LeafOrientedComponent A reg, 0 ≤ q.1.normal ⬝ᵥ m) :
    ∃ m₀ : E3, ‖m₀‖ = 1 ∧ (∃ c : ℝ, ∀ y ∈ A.leaf x, ⟪y, m₀⟫_ℝ = c) ∧
      (∀ y ∈ A.leaf x, ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, m₀⟫_ℝ = 0) :=
  A.single_accumulation_double_leaf_planar_of_gauss_omits_cap hN_cont hN_unit hN_perp hfiner
    regular hits outside reg p double absent only (m := -m) (by simp [hm_unit]) zero_lt_one
    (fun q => by simp only [dotProduct_neg, sub_self]; linarith [hhemi q])

end TwoAxisHelicoid.Paper
