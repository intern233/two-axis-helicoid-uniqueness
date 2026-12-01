import TwoAxisHelicoid.PStarSurfaceSCDepth
import TwoAxisHelicoid.PStarSurfaceSCHelpers
import TwoAxisHelicoid.PStarSurfaceWedgePrep
import TwoAxisHelicoid.PStarSurfaceSC

/-!
# Surface Bridge Module 4B-1: Height-Capped Convex-Trapezoid Induction (`pstar_sc_trapezoid_induction`)

Runs the height-capped convex-trapezoid induction in the normalized SC frame `(T_sc, Ψ_gV, u_g)`
directly inside the conformal minimal disk `(V₀, g_m)`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceSCStep

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology Matrix
  InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal Matrix RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ## 1. Trapezoid Geometry (`pstarSCT`, `pstarSCU`) -/

def pstarSCT (x_0 x_right c Δφ : ℝ) (N n : ℕ) : Set ℂ :=
  {z : ℂ | x_0 ≤ z.re ∧ z.re ≤ x_right ∧
    -(2 * Real.pi * (N : ℝ) - 2) ≤ z.im ∧ z.im ≤ -Real.pi + (n : ℝ) * Δφ ∧
    z.im ≤ c * (z.re - x_0)}

def pstarSCU (x_0 x_right c δ_EP : ℝ) (N n : ℕ) : Set ℂ :=
  ⋃ w ∈ pstarSCT x_0 x_right c (δ_EP / 4) N n, ball w δ_EP

theorem pstarSCT_convex (x_0 x_right c Δφ : ℝ) (N n : ℕ) :
    Convex ℝ (pstarSCT x_0 x_right c Δφ N n) := by
  intro a ha b hb t₁ t₂ ht₁ ht₂ hsum
  rcases ha with ⟨ha1, ha2, ha3, ha4, ha5⟩
  rcases hb with ⟨hb1, hb2, hb3, hb4, hb5⟩
  have hre : (t₁ • a + t₂ • b).re = t₁ * a.re + t₂ * b.re := by simp
  have him : (t₁ • a + t₂ • b).im = t₁ * a.im + t₂ * b.im := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hre]
    have h1 := mul_le_mul_of_nonneg_left ha1 ht₁
    have h2 := mul_le_mul_of_nonneg_left hb1 ht₂
    have h3 : (t₁ + t₂) * x_0 = x_0 := by rw [hsum, one_mul]
    linarith only [h1, h2, h3]
  · rw [hre]
    have h1 := mul_le_mul_of_nonneg_left ha2 ht₁
    have h2 := mul_le_mul_of_nonneg_left hb2 ht₂
    have h3 : (t₁ + t₂) * x_right = x_right := by rw [hsum, one_mul]
    linarith only [h1, h2, h3]
  · rw [him]
    have h1 := mul_le_mul_of_nonneg_left ha3 ht₁
    have h2 := mul_le_mul_of_nonneg_left hb3 ht₂
    have h3 : (t₁ + t₂) * -(2 * Real.pi * (N : ℝ) - 2) = -(2 * Real.pi * (N : ℝ) - 2) := by rw [hsum, one_mul]
    linarith only [h1, h2, h3]
  · rw [him]
    have h1 := mul_le_mul_of_nonneg_left ha4 ht₁
    have h2 := mul_le_mul_of_nonneg_left hb4 ht₂
    have h3 : (t₁ + t₂) * (-Real.pi + (n : ℝ) * Δφ) = -Real.pi + (n : ℝ) * Δφ := by rw [hsum, one_mul]
    linarith only [h1, h2, h3]
  · rw [hre, him]
    have h1 := mul_le_mul_of_nonneg_left ha5 ht₁
    have h2 := mul_le_mul_of_nonneg_left hb5 ht₂
    have h3 : t₁ * (c * (a.re - x_0)) + t₂ * (c * (b.re - x_0)) = c * (t₁ * a.re + t₂ * b.re - x_0) := by
      linear_combination -c * x_0 * hsum
    linarith only [h1, h2, h3]

theorem pstarSCU_isOpen (x_0 x_right c δ_EP : ℝ) (N n : ℕ) :
    IsOpen (pstarSCU x_0 x_right c δ_EP N n) :=
  isOpen_biUnion fun _ _ => isOpen_ball

theorem pstarSCU_convex (x_0 x_right c δ_EP : ℝ) (N n : ℕ) :
    Convex ℝ (pstarSCU x_0 x_right c δ_EP N n) := by
  intro a ha b hb t₁ t₂ ht₁ ht₂ hsum
  simp only [pstarSCU, mem_iUnion, exists_prop] at ha hb ⊢
  obtain ⟨wa, hwa, had⟩ := ha
  obtain ⟨wb, hwb, hbd⟩ := hb
  refine ⟨t₁ • wa + t₂ • wb, pstarSCT_convex _ _ _ _ _ _ hwa hwb ht₁ ht₂ hsum, ?_⟩
  rw [mem_ball, dist_eq_norm] at had hbd ⊢
  have hdiff : (t₁ • a + t₂ • b) - (t₁ • wa + t₂ • wb) = t₁ • (a - wa) + t₂ • (b - wb) := by
    simp only [smul_sub]; abel
  rw [hdiff]
  have htri := norm_add_le (t₁ • (a - wa)) (t₂ • (b - wb))
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ht₁, Real.norm_of_nonneg ht₂] at htri
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁p
  · have ht2 : t₂ = 1 := by linarith only [hsum]
    subst ht2; simp only [zero_mul, one_mul, zero_add] at htri; exact htri.trans_lt hbd
  · have h1 := mul_lt_mul_of_pos_left had ht₁p
    have h2 := mul_le_mul_of_nonneg_left hbd.le ht₂
    have h3 : (t₁ + t₂) * δ_EP = δ_EP := by rw [hsum, one_mul]
    linarith only [htri, h1, h2, h3]

theorem pstarSCT_mono {x_0 x_right c Δφ : ℝ} {N m n : ℕ} (hΔ : 0 < Δφ) (hmn : m ≤ n) :
    pstarSCT x_0 x_right c Δφ N m ⊆ pstarSCT x_0 x_right c Δφ N n := fun z hz =>
  ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1.trans (by
    have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    nlinarith only [hmnR, hΔ]), hz.2.2.2.2⟩

theorem pstarSCT_succ_ball_half_subset {x_0 x_right c δ_EP : ℝ} {N n : ℕ}
    (hN24 : (24 : ℝ) ≤ (N : ℝ)) (hδ_pos : 0 < δ_EP) (hδ_le : δ_EP ≤ 1 / 32000)
    {w : ℂ} (hw : w ∈ pstarSCT x_0 x_right c (δ_EP / 4) N (n + 1)) :
    ball w (δ_EP / 2) ⊆ pstarSCU x_0 x_right c δ_EP N n := by
  intro z hz
  simp only [pstarSCU, mem_iUnion, exists_prop]
  by_cases hle : w.im ≤ -Real.pi + (n : ℝ) * (δ_EP / 4)
  · exact ⟨w, ⟨hw.1, hw.2.1, hw.2.2.1, hle, hw.2.2.2.2⟩, ball_subset_ball (by linarith only [hδ_pos]) hz⟩
  · push Not at hle
    let w' : ℂ := w - ((δ_EP / 4 : ℝ) : ℂ) * I
    have hw'_im : w'.im = w.im - δ_EP / 4 := by simp [w']
    have hw'_re : w'.re = w.re := by simp [w']
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    have hw'_in : w' ∈ pstarSCT x_0 x_right c (δ_EP / 4) N n :=
      ⟨by rw [hw'_re]; exact hw.1, by rw [hw'_re]; exact hw.2.1,
       by rw [hw'_im]; nlinarith only [hle, hN24, hpi3, hδ_le, hδ_pos, hn_nn],
       by rw [hw'_im]; have h1 := hw.2.2.2.1; push_cast at h1; linarith only [h1],
       by rw [hw'_re, hw'_im]; linarith only [hw.2.2.2.2, hδ_pos]⟩
    refine ⟨w', hw'_in, ?_⟩
    have htri := dist_triangle z w w'
    have hd1 : dist z w < δ_EP / 2 := mem_ball.mp hz
    have hd2 : dist w w' = δ_EP / 4 := by
      rw [dist_eq_norm, show w - w' = ((δ_EP / 4 : ℝ) : ℂ) * I by dsimp only [w']; ring, norm_mul,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [mem_ball]; linarith only [htri, hd1, hd2, hδ_pos]

theorem pstarSCT_succ_subset {x_0 x_right c δ_EP : ℝ} {N n : ℕ}
    (hN24 : (24 : ℝ) ≤ (N : ℝ)) (hδ_pos : 0 < δ_EP) (hδ_le : δ_EP ≤ 1 / 32000) :
    pstarSCT x_0 x_right c (δ_EP / 4) N (n + 1) ⊆ pstarSCU x_0 x_right c δ_EP N n :=
  fun _ hw => pstarSCT_succ_ball_half_subset hN24 hδ_pos hδ_le hw (mem_ball_self (by positivity))

theorem pstar_sc_norm_lg {M : Type*} {Y : M → Fin 3 → ℝ} {y q : M}
    {T_sc : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (hTsc_orth : ∀ a b, T_sc a ⬝ᵥ T_sc b = a ⬝ᵥ b)
    {z : ℂ} {h_q : ℝ} (hgr : T_sc (Y q - Y y) = ![(Complex.exp z).re, (Complex.exp z).im, h_q]) :
    dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ^ 2 =
      Real.exp z.re ^ 2 + h_q ^ 2 := by
  rw [dist_eq_norm, ← map_sub, ← pstar_orth_norm_eq T_sc hTsc_orth, hgr,
    coordinateToEuclidean_apply, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hxy : (Complex.exp z).re ^ 2 + (Complex.exp z).im ^ 2 = Real.exp z.re ^ 2 := by
    have h1 : (Complex.exp z).re ^ 2 + (Complex.exp z).im ^ 2 = ‖Complex.exp z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [h1, Complex.norm_exp]
  linarith only [hxy]

/-! ## 2. Modular Induction Step Helpers (Steps A, B, E) -/

/-- Step A: A priori depth, height, and ambient radius bounds on `w ∈ T_{n+1}` with `-π/2 ≤ w.im`. -/
theorem pstar_sc_step_depth
    {M V₀ : Type} {Y : M → Fin 3 → ℝ} {y : M} {ιV : V₀ → M}
    {s R_loc : ℝ} {N n : ℕ} {ε C₂ C₁bar M_sh N_α x_0 x_right B_uts : ℝ}
    (hN24 : (24 : ℝ) ≤ (N : ℝ)) (hN4 : 4 ≤ N) (hs : 0 < s) (hε1000 : ε ≤ 1 / 1000)
    (hC₁bar : 1 ≤ C₁bar) (hM : 1 ≤ M_sh) (hNα : 10 < N_α)
    (hx0_lo : Real.log (100 * s) ≤ x_0) (hB_nn : 0 ≤ B_uts)
    (hB_small : pstarSCDepthFactor M_sh N_α (1 / (64000 * C₁bar)) * B_uts ≤ 1 / (40000000 * C₁bar))
    (hre_in_Ω : ∀ x : ℝ, x_0 - 1 ≤ x → x ≤ x_right + 1 →
      Real.log (s / 4) < x ∧ x < Real.log (R_loc / (2 * C₂)))
    {T_sc : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (hTsc_orth : ∀ a b, T_sc a ⬝ᵥ T_sc b = a ⬝ᵥ b)
    {Ψ_gV Φ_n : ℂ → V₀} {u_g u_n : ℂ → ℝ}
    (hΨ_ht : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N,
      |u_g w| ≤ 3 * s + ε * Real.exp w.re)
    (hrot : ∀ (x₀ φ₀ : ℝ) (u : ℂ → ℝ),
      SublinearSepMinimalGraph u {z : ℂ | |z.re - x₀| < N_α + 1 ∧ |z.im - φ₀| < Real.pi * N_α + 2 * Real.pi + 1} →
      (∀ z : ℂ, |z.re - x₀| < N_α → |z.im - φ₀| < Real.pi * N_α → sublinearSepSeparation u z < 0) →
      sublinearSepGradSq (fun w => Real.log (-sublinearSepSeparation u w)) ((x₀ : ℂ) + (φ₀ : ℂ) * I) ≤
        (pstarSCAlpha M_sh) ^ 2)
    (huts_base : ∀ x ∈ Icc x_0 x_right,
      -sublinearSepSeparation u_g ((x : ℂ) + (-(3 * Real.pi) : ℂ) * I) ≤ B_uts * Real.exp x)
    (hgr_n : ∀ z ∈ pstarSCU x_0 x_right (pstarSCSlope M_sh) (1 / (32000 * C₁bar)) N n,
      T_sc (Y (ιV (Φ_n z)) - Y y) = logarithmicGraph u_n z)
    (hmg_n : SublinearSepMinimalGraph u_n (pstarSCU x_0 x_right (pstarSCSlope M_sh) (1 / (32000 * C₁bar)) N n))
    (hneg_n : ∀ z ∈ pstarSCU x_0 x_right (pstarSCSlope M_sh) (1 / (32000 * C₁bar)) N n,
      z + logarithmicGraphStep ∈ pstarSCU x_0 x_right (pstarSCSlope M_sh) (1 / (32000 * C₁bar)) N n →
      sublinearSepSeparation u_n z < 0)
    (hagree_n : ∀ z ∈ pstarSCU x_0 x_right (pstarSCSlope M_sh) (1 / (32000 * C₁bar)) N n,
      z ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N →
      Φ_n z = Ψ_gV z ∧ u_n z = u_g z)
    {w : ℂ} (hw : w ∈ pstarSCT x_0 x_right (pstarSCSlope M_sh) (1 / (32000 * C₁bar) / 4) N (n + 1))
    (hw_im : -(Real.pi / 2) ≤ w.im) :
    let Ω_g := almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N
    let δ_EP := 1 / (32000 * C₁bar)
    let k_φ : ℕ := Nat.floor ((w.im + 3 * Real.pi) / (2 * Real.pi))
    let w₁ : ℂ := w - ((k_φ : ℝ) : ℂ) * logarithmicGraphStep
    w₁ ∈ Ω_g ∧ w₁ ∈ pstarSCU x_0 x_right (pstarSCSlope M_sh) δ_EP N n ∧
    -(3 * Real.pi) ≤ w₁.im ∧ w₁.im < -Real.pi ∧
    |u_n w - u_g w₁| ≤ (1 / (40000000 * C₁bar)) * Real.exp w.re ∧
    |u_n w| ≤ (1 / 20 : ℝ) * Real.exp w.re ∧
    Real.exp w.re ≤ dist (coordinateToEuclidean (Y (ιV (Φ_n w)))) (coordinateToEuclidean (Y y)) ∧
    dist (coordinateToEuclidean (Y (ιV (Φ_n w)))) (coordinateToEuclidean (Y y)) ≤ (11 / 10 : ℝ) * Real.exp w.re := by
  intro Ω_g δ_EP k_φ w₁
  have hpi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hC₁_pos : 0 < C₁bar := by linarith only [hC₁bar]
  have hδ_pos : 0 < δ_EP := by dsimp only [δ_EP]; positivity
  have hδ_le : δ_EP ≤ 1 / 32000 := by
    dsimp only [δ_EP]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hC₁bar])
  have hc_pos : 0 < pstarSCSlope M_sh := by unfold pstarSCSlope; positivity
  have hδh_eq : δ_EP / 2 = 1 / (64000 * C₁bar) := by dsimp only [δ_EP]; ring
  rcases hw with ⟨hw1, hw2, hw3, hw4, hw5⟩
  have hw_mem : w ∈ pstarSCT x_0 x_right (pstarSCSlope M_sh) (δ_EP / 4) N (n + 1) := ⟨hw1, hw2, hw3, hw4, hw5⟩
  have harg_ge : (1 : ℝ) ≤ (w.im + 3 * Real.pi) / (2 * Real.pi) := by
    rw [one_le_div (by positivity)]; linarith only [hw_im, hpi]
  have hk_le : (k_φ : ℝ) * (2 * Real.pi) ≤ w.im + 3 * Real.pi :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by linarith only [harg_ge]))
  have hk_gt : w.im + 3 * Real.pi < ((k_φ : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have hw₁_re : w₁.re = w.re := by simp [w₁, logarithmicGraphStep]
  have hw₁_im : w₁.im = w.im - (k_φ : ℝ) * (2 * Real.pi) := by simp [w₁, logarithmicGraphStep]
  have hw₁_lo : -(3 * Real.pi) ≤ w₁.im := by linarith only [hw₁_im, hk_le]
  have hw₁_hi : w₁.im < -Real.pi := by linarith only [hw₁_im, hk_gt]
  have hw₁_Ω : w₁ ∈ Ω_g := by
    have hrb := hre_in_Ω w.re (by linarith only [hw1]) (by linarith only [hw2])
    refine ⟨by rw [hw₁_re]; exact hrb.1, by rw [hw₁_re]; exact hrb.2,
      by nlinarith only [hw₁_lo, hN24, hpi3],
      by have : -(2 * Real.pi * (N : ℝ)) + 2 * Real.pi * (N : ℝ) = 0 := by ring
         linarith only [hw₁_hi, hpi, this]⟩
  have hw₁_Un : w₁ ∈ pstarSCU x_0 x_right (pstarSCSlope M_sh) δ_EP N n := by
    simp only [pstarSCU, mem_iUnion, exists_prop]
    have hT0 : w₁ ∈ pstarSCT x_0 x_right (pstarSCSlope M_sh) (δ_EP / 4) N 0 :=
      ⟨by rw [hw₁_re]; exact hw1, by rw [hw₁_re]; exact hw2,
       by nlinarith only [hw₁_lo, hN24, hpi3], by simp; linarith only [hw₁_hi],
       by rw [hw₁_re]; have : 0 ≤ pstarSCSlope M_sh * (w.re - x_0) := mul_nonneg hc_pos.le (sub_nonneg.mpr hw1)
          linarith only [hw₁_hi, hpi, this]⟩
    exact ⟨w₁, pstarSCT_mono (by positivity) (Nat.zero_le n) hT0, mem_ball_self hδ_pos⟩
  have htelesc : u_n w₁ - u_n w =
      ∑ j ∈ Finset.Icc 1 k_φ, (-sublinearSepSeparation u_n (w - ((j : ℝ) : ℂ) * logarithmicGraphStep)) := by
    have hIcc : Finset.Icc 1 k_φ = (Finset.range k_φ).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨j - 1, by omega, by omega⟩
      · rintro ⟨m, hm, rfl⟩; omega
    rw [hIcc, Finset.sum_map]
    have hstep_eq : ∀ m : ℕ, -sublinearSepSeparation u_n (w - (((m + 1 : ℕ) : ℝ) : ℂ) * logarithmicGraphStep) =
        u_n (w - (((m + 1 : ℕ) : ℝ) : ℂ) * logarithmicGraphStep) -
        u_n (w - ((m : ℝ) : ℂ) * logarithmicGraphStep) := fun m => by
      unfold sublinearSepSeparation
      have h1 : w - (((m + 1 : ℕ) : ℝ) : ℂ) * logarithmicGraphStep + logarithmicGraphStep =
          w - ((m : ℝ) : ℂ) * logarithmicGraphStep := by push_cast; ring
      rw [h1]; ring
    simp_rw [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one, hstep_eq]
    rw [Finset.sum_range_sub (fun m : ℕ => u_n (w - ((m : ℝ) : ℂ) * logarithmicGraphStep))]
    simp [w₁]
  have hsum_pos : 0 ≤ u_n w₁ - u_n w := by
    rw [htelesc]; apply Finset.sum_nonneg; intro j hj
    rw [Finset.mem_Icc] at hj
    set zj := w - ((j : ℝ) : ℂ) * logarithmicGraphStep
    have hj_le : (j : ℝ) ≤ (k_φ : ℝ) := by exact_mod_cast hj.2
    have hj_ge : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
    have hzj_T : zj ∈ pstarSCT x_0 x_right (pstarSCSlope M_sh) (δ_EP / 4) N (n + 1) :=
      ⟨by simp [zj, logarithmicGraphStep]; exact hw1, by simp [zj, logarithmicGraphStep]; exact hw2,
       by simp [zj, logarithmicGraphStep]; nlinarith only [hw₁_im, hw₁_lo, hj_le, hN24, hpi3],
       by simp [zj, logarithmicGraphStep]; dsimp only [δ_EP]; push_cast at hw4; nlinarith only [hw4, hj_ge, hpi],
       by simp [zj, logarithmicGraphStep]; nlinarith only [hw5, hj_ge, hpi]⟩
    have hzjs_T : zj + logarithmicGraphStep ∈ pstarSCT x_0 x_right (pstarSCSlope M_sh) (δ_EP / 4) N (n + 1) :=
      ⟨by simp [zj, logarithmicGraphStep]; exact hw1, by simp [zj, logarithmicGraphStep]; exact hw2,
       by simp [zj, logarithmicGraphStep]; nlinarith only [hw₁_im, hw₁_lo, hj_le, hN24, hpi3],
       by simp [zj, logarithmicGraphStep]; dsimp only [δ_EP]; push_cast at hw4; nlinarith only [hw4, hj_ge, hpi],
       by simp [zj, logarithmicGraphStep]; nlinarith only [hw5, hj_ge, hpi]⟩
    have hneg := hneg_n zj (pstarSCT_succ_subset hN24 hδ_pos hδ_le hzj_T)
      (pstarSCT_succ_subset hN24 hδ_pos hδ_le hzjs_T)
    linarith only [hneg]
  have hstep_bd := pstar_sc_apriori_depth_step (M_sh := M_sh) (N_α := N_α) (δ_h := δ_EP / 2)
    (x_0 := x_0) (x_right := x_right) (h_cap := -Real.pi + ((n + 1 : ℕ) : ℝ) * (δ_EP / 4)) (B_uts := B_uts)
    (N := N) (u := u_n) (U := pstarSCU x_0 x_right (pstarSCSlope M_sh) δ_EP N n)
    hM hNα (by positivity) (by linarith only [hδ_le]) hN4 hB_nn
    (fun x₀ φ₀ hmg hneg => hrot x₀ φ₀ u_n hmg hneg) hmg_n hneg_n
    (fun z h1 h2 h3 h4 h5 => pstarSCT_succ_ball_half_subset hN24 hδ_pos hδ_le ⟨h1, h2, h3, h4, h5⟩)
    (fun x hx => by
      have hz_in : (x : ℂ) + (-(3 * Real.pi) : ℂ) * I ∈ pstarSCU x_0 x_right (pstarSCSlope M_sh) δ_EP N n := by
        simp only [pstarSCU, mem_iUnion, exists_prop]
        refine ⟨(x : ℂ) + (-(3 * Real.pi) : ℂ) * I, pstarSCT_mono (by positivity) (Nat.zero_le n) ?_, mem_ball_self hδ_pos⟩
        exact ⟨by simp; exact hx.1, by simp; exact hx.2, by simp; nlinarith only [hN24, hpi3],
          by simp; linarith only [hpi], by simp; nlinarith only [hc_pos, hx.1, hpi]⟩
      have hz_s_in : (x : ℂ) + (-(3 * Real.pi) : ℂ) * I + logarithmicGraphStep ∈
          pstarSCU x_0 x_right (pstarSCSlope M_sh) δ_EP N n := by
        simp only [pstarSCU, mem_iUnion, exists_prop]
        refine ⟨(x : ℂ) + (-(3 * Real.pi) : ℂ) * I + logarithmicGraphStep,
          pstarSCT_mono (by positivity) (Nat.zero_le n) ?_, mem_ball_self hδ_pos⟩
        exact ⟨by simp [logarithmicGraphStep]; exact hx.1, by simp [logarithmicGraphStep]; exact hx.2,
          by simp [logarithmicGraphStep]; nlinarith only [hN24, hpi3],
          by simp [logarithmicGraphStep]; linarith only [hpi],
          by simp [logarithmicGraphStep]; nlinarith only [hc_pos, hx.1, hpi]⟩
      have hrb := hre_in_Ω x (by linarith only [hx.1]) (by linarith only [hx.2])
      have hz_Ω : (x : ℂ) + (-(3 * Real.pi) : ℂ) * I ∈ Ω_g :=
        ⟨by simp; exact hrb.1, by simp; exact hrb.2, by simp; nlinarith only [hN24, hpi3],
         by
           have h0 : -(2 * Real.pi * (N : ℝ)) + 2 * Real.pi * (N : ℝ) = 0 := by ring
           simp; linarith only [hpi, h0]⟩
      have hz_s_Ω : (x : ℂ) + (-(3 * Real.pi) : ℂ) * I + logarithmicGraphStep ∈ Ω_g :=
        ⟨by simp [logarithmicGraphStep]; exact hrb.1, by simp [logarithmicGraphStep]; exact hrb.2,
         by simp [logarithmicGraphStep]; nlinarith only [hN24, hpi3],
         by
           have h0 : -(2 * Real.pi * (N : ℝ)) + 2 * Real.pi * (N : ℝ) = 0 := by ring
           simp [logarithmicGraphStep]; linarith only [hpi, h0]⟩
      have hsep_eq : sublinearSepSeparation u_n ((x : ℂ) + (-(3 * Real.pi) : ℂ) * I) =
          sublinearSepSeparation u_g ((x : ℂ) + (-(3 * Real.pi) : ℂ) * I) := by
        unfold sublinearSepSeparation; rw [(hagree_n _ hz_in hz_Ω).2, (hagree_n _ hz_s_in hz_s_Ω).2]
      rw [hsep_eq]; exact huts_base x hx)
    hw1 hw2 hw_im hw4 hw5 (by linarith only [hw₁_im, hw₁_lo, hpi])
  rw [← htelesc, hδh_eq] at hstep_bd
  have hdiff_le : |u_n w - u_g w₁| ≤ (1 / (40000000 * C₁bar)) * Real.exp w.re := by
    rw [← (hagree_n w₁ hw₁_Un hw₁_Ω).2, abs_sub_comm, abs_of_nonneg hsum_pos]
    exact hstep_bd.trans (mul_le_mul_of_nonneg_right hB_small (Real.exp_pos _).le)
  have hexp_100 : 100 * s ≤ Real.exp w.re := by
    rw [← Real.exp_log (by positivity : 0 < 100 * s)]; exact Real.exp_le_exp.mpr (hx0_lo.trans hw1)
  have hu1_bd : |u_g w₁| ≤ 3 * s + ε * Real.exp w.re := by
    have h1 := hΨ_ht w₁ hw₁_Ω; rwa [hw₁_re] at h1
  have huw_bd : |u_n w| ≤ (1 / 20 : ℝ) * Real.exp w.re := by
    have htri := abs_add_le (u_n w - u_g w₁) (u_g w₁)
    rw [sub_add_cancel] at htri
    have hsmall_c : 1 / (40000000 * C₁bar) ≤ (1 / 40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hC₁bar])
    nlinarith only [htri, hdiff_le, hu1_bd, hexp_100, hε1000, hsmall_c, Real.exp_pos w.re]
  have hnsq := pstar_sc_norm_lg hTsc_orth (hgr_n w (pstarSCT_succ_subset hN24 hδ_pos hδ_le hw_mem))
  have hd_ge : Real.exp w.re ≤ dist (coordinateToEuclidean (Y (ιV (Φ_n w)))) (coordinateToEuclidean (Y y)) :=
    (sq_le_sq₀ (Real.exp_pos _).le dist_nonneg).mp (by nlinarith only [hnsq, sq_nonneg (u_n w)])
  have hd_le : dist (coordinateToEuclidean (Y (ιV (Φ_n w)))) (coordinateToEuclidean (Y y)) ≤
      (11 / 10 : ℝ) * Real.exp w.re := by
    have husq : (u_n w) ^ 2 ≤ ((1 / 20 : ℝ) * Real.exp w.re) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) huw_bd 2
    exact (sq_le_sq₀ dist_nonneg (by positivity)).mp (by nlinarith only [hnsq, husq, Real.exp_pos w.re])
  exact ⟨hw₁_Ω, hw₁_Un, hw₁_lo, hw₁_hi, hdiff_le, huw_bd, hd_ge, hd_le⟩

/-- Step B: Local EP tilt-and-lift around `w ∈ T_{n+1}` with `-π/2 ≤ w.im`. -/
theorem pstar_sc_step_ep_local
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc t : ℝ} {N n : ℕ} {ε C₂ C₃ C₁bar M_sh x_0 x_right : ℝ}
    (hN : 2 * utsGrowthSheets + 24 ≤ (N : ℝ))
    (hs : 0 < s) (hε0 : 0 < ε) (hε1000 : ε ≤ 1 / 1000)
    (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100)
    (hC₂ : 8 ≤ C₂) (hC₁bar : 1 ≤ C₁bar)
    (hRloc_ball : dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r)
    (ht_pos : 0 < t) (hRloc_t : 64 * C₂ * t < R_loc) (hRloc_100 : 100 * C₂ * s < R_loc)
    (hx0_lo : Real.log (100 * s) ≤ x_0) (hxR_hi : x_right ≤ Real.log (t / 4))
    (hre_in_Ω : ∀ x : ℝ, x_0 - 1 ≤ x → x ≤ x_right + 1 →
      Real.log (s / 4) < x ∧ x < Real.log (R_loc / (2 * C₂)))
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃) (oh : ThinSlabOtherHalfData d g)
    {V₀ : Type} [TopologicalSpace V₀] [T2Space V₀] [ChartedSpace ℂ V₀] [IsManifold 𝓘(ℝ,ℂ) ∞ V₀]
    (g_m : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀)
    (ιV : V₀ → M) (yV : V₀) (hιV_y : ιV yV = y)
    (hEmbV : IsEmbedding (Y ∘ ιV)) (hSmV : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ (Y ∘ ιV))
    (hIsoV : ∀ (q : V₀) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q w⟫ =
      g_m.inner q v w)
    (hRegV : ∀ q : V₀, RegularImmersionChart (Y ∘ ιV) (chartAt ℂ q))
    (hMinV : ∀ q : V₀, coordinateMeanCurvature ((Y ∘ ιV) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {N_V : V₀ → SurfaceEuclideanSpace} (hN_cont : Continuous N_V) (hN_unit : ∀ q, ‖N_V q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ ((Y ∘ ιV) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N_V q⟫ = 0)
    (hCurvV : ∀ q : V₀, surfaceCurvatureScale (Y ∘ ιV) q = surfaceCurvatureScale Y (ιV q))
    (hPropV : ∀ (p : V₀) {ρ : ℝ}, 0 ≤ ρ →
      dist (coordinateToEuclidean (Y (ιV p))) 0 + 2 * ρ < 2 * r →
      IsClosed (range (Y ∘ ιV) ∩ closedBall ((Y ∘ ιV) p) ρ))
    (hEdistV : ∀ (p : V₀) {ρ : ℝ}, 0 < ρ →
      dist (coordinateToEuclidean (Y (ιV p))) 0 + ρ < 2 * r →
      ∀ q : V₀, riemannianEDistOf g_m p q < ENNReal.ofReal ρ ↔
        thinSlabIntrinsicEDist d (ιV p) (ιV q) < ENNReal.ofReal ρ)
    (hcurv_amb : ∀ q : M, q ∈ oh.SigmaMinus ∪ oh.Ehat →
      8 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) →
      dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < 12 * t →
      surfaceCurvatureScale Y q ≤ C₁bar / dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)))
    {T_sc : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ_gV Φ_n : ℂ → V₀} {u_g u_n : ℂ → ℝ}
    (hTsc_orth : ∀ a b, T_sc a ⬝ᵥ T_sc b = a ⬝ᵥ b)
    (hΨ_inj : InjOn Ψ_gV (almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N))
    (hΨ_gr : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N,
      T_sc (Y (ιV (Ψ_gV w)) - Y y) = logarithmicGraph u_g w)
    (hΨ_sl : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N,
      ‖utsMgSlope u_g w‖ ≤ ε)
    (hΨ_mg : SublinearSepMinimalGraph u_g
      (almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N))
    (hΨ_ht : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N,
      |u_g w| ≤ 3 * s + ε * Real.exp w.re)
    (hΨ_curv : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N,
      surfaceCurvatureScale Y (ιV (Ψ_gV w)) ≤ ε / Real.exp w.re)
    (hΨ_buf : ∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (-(2 * Real.pi)) 1,
      ιV (Ψ_gV w) ∈ oh.SigmaMinus)
    (hgr_n : ∀ z ∈ pstarSCU x_0 x_right (pstarSCSlope M_sh) (1 / (32000 * C₁bar)) N n,
      T_sc (Y (ιV (Φ_n z)) - Y y) = logarithmicGraph u_n z)
    (hagree_n : ∀ z ∈ pstarSCU x_0 x_right (pstarSCSlope M_sh) (1 / (32000 * C₁bar)) N n,
      z ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N →
      Φ_n z = Ψ_gV z ∧ u_n z = u_g z)
    (hpos_n : ∀ z ∈ pstarSCU x_0 x_right (pstarSCSlope M_sh) (1 / (32000 * C₁bar)) N n,
      0 ≤ z.im → ιV (Φ_n z) ∈ oh.SigmaMinus ∧ ιV (Φ_n z) ∉ oh.Ehat)
    {w : ℂ} (hw : w ∈ pstarSCT x_0 x_right (pstarSCSlope M_sh) (1 / (32000 * C₁bar) / 4) N (n + 1))
    (hw_im : -(Real.pi / 2) ≤ w.im)
    (hw₁_Ω : w - ((Nat.floor ((w.im + 3 * Real.pi) / (2 * Real.pi)) : ℝ) : ℂ) * logarithmicGraphStep ∈
      almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N)
    (hw₁_lo : -(3 * Real.pi) ≤ (w - ((Nat.floor ((w.im + 3 * Real.pi) / (2 * Real.pi)) : ℝ) : ℂ) * logarithmicGraphStep).im)
    (hw₁_hi : (w - ((Nat.floor ((w.im + 3 * Real.pi) / (2 * Real.pi)) : ℝ) : ℂ) * logarithmicGraphStep).im < -Real.pi)
    (hdiff_le : |u_n w - u_g (w - ((Nat.floor ((w.im + 3 * Real.pi) / (2 * Real.pi)) : ℝ) : ℂ) * logarithmicGraphStep)| ≤
      (1 / (40000000 * C₁bar)) * Real.exp w.re)
    (hdw_ge : Real.exp w.re ≤ dist (coordinateToEuclidean (Y (ιV (Φ_n w)))) (coordinateToEuclidean (Y y)))
    (hdw_le : dist (coordinateToEuclidean (Y (ιV (Φ_n w)))) (coordinateToEuclidean (Y y)) ≤
      (11 / 10 : ℝ) * Real.exp w.re) :
    let δ_EP : ℝ := 1 / (32000 * C₁bar)
    ∃ (Φ_loc : ℂ → V₀) (u_loc : ℂ → ℝ),
      Φ_loc w = Φ_n w ∧
      (∀ z ∈ ball w δ_EP, T_sc (Y (ιV (Φ_loc z)) - Y y) = logarithmicGraph u_loc z) ∧
      SublinearSepMinimalGraph u_loc (ball w δ_EP) ∧
      (∀ z ∈ ball w δ_EP,
        riemannianEDistOf g_m (Φ_n w) (Φ_loc z) ≤ ENNReal.ofReal ((1 / (2000 * C₁bar)) * Real.exp w.re)) := by
  intro δ_EP
  let Ω_g := almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N
  have hpi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hC₁_pos : 0 < C₁bar := by linarith only [hC₁bar]
  have hN_ge24 : (24 : ℝ) ≤ (N : ℝ) := by linarith only [hN, utsGrowthSheets_gt_ten]
  have hδ_pos : 0 < δ_EP := by dsimp only [δ_EP]; positivity
  have hδ_le : δ_EP ≤ 1 / 32000 := by
    dsimp only [δ_EP]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hC₁bar])
  have hδ_le_q : δ_EP ≤ 1 / 4 := by linarith only [hδ_le]
  have hΩ_open : IsOpen Ω_g :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  set k_φ : ℕ := Nat.floor ((w.im + 3 * Real.pi) / (2 * Real.pi))
  set w₁ : ℂ := w - ((k_φ : ℝ) : ℂ) * logarithmicGraphStep
  have hw₁_re : w₁.re = w.re := by simp [w₁, logarithmicGraphStep]
  have hexp_eq : Complex.exp w₁ = Complex.exp w := by
    dsimp only [w₁, logarithmicGraphStep]
    rw [Complex.exp_sub, Complex.ofReal_natCast, Complex.exp_nat_mul,
      show Complex.exp (2 * Real.pi * I) = 1 from Complex.exp_two_pi_mul_I, one_pow, div_one]
  set r_w : ℝ := (1 / (2000 * C₁bar)) * Real.exp w.re
  set B_w : ℝ := 2 * C₁bar / Real.exp w.re
  have hrw_pos : 0 < r_w := by dsimp only [r_w]; positivity
  have hBw_pos : 0 < B_w := by dsimp only [B_w]; positivity
  have hsmall_w : 1000 * B_w * r_w ≤ 1 := by
    dsimp only [B_w, r_w]; field_simp [hC₁_pos.ne', (Real.exp_pos w.re).ne']; norm_num
  have hexp_100 : 100 * s ≤ Real.exp w.re := by
    rw [← Real.exp_log (by positivity : 0 < 100 * s)]; exact Real.exp_le_exp.mpr (hx0_lo.trans hw.1)
  have hexp_t4 : Real.exp w.re ≤ t / 4 := by
    rw [← Real.exp_log (by positivity : 0 < t / 4)]; exact Real.exp_le_exp.mpr (hw.2.1.trans hxR_hi)
  have hrw_le : r_w ≤ Real.exp w.re / 2000 := by
    dsimp only [r_w]
    have h1 : 1 / (2000 * C₁bar) ≤ (1 / 2000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hC₁bar])
    nlinarith only [h1, Real.exp_pos w.re]
  have hball1_Ω : ball w₁ 1 ⊆ Ω_g := by
    intro z hz
    have hre_d : |z.re - w₁.re| < 1 := (Complex.abs_re_le_norm (z - w₁)).trans_lt (mem_ball_iff_norm.mp hz)
    have him_d : |z.im - w₁.im| < 1 := (Complex.abs_im_le_norm (z - w₁)).trans_lt (mem_ball_iff_norm.mp hz)
    have hrb := hre_in_Ω z.re (by linarith only [hw.1, hw₁_re, (abs_lt.mp hre_d).1])
      (by linarith only [hw.2.1, hw₁_re, (abs_lt.mp hre_d).2])
    refine ⟨hrb.1, hrb.2, by nlinarith only [hw₁_lo, (abs_lt.mp him_d).1, hN_ge24, hpi3], ?_⟩
    have h2 : -(2 * Real.pi * (N : ℝ)) + 2 * Real.pi * (N : ℝ) = 0 := by ring
    linarith only [hw₁_hi, (abs_lt.mp him_d).2, hpi3, h2]
  have hcurv₁ : ∀ q : V₀, riemannianEDistOf g_m (Ψ_gV w₁) q ≤ ENNReal.ofReal (4 * r_w) →
      surfaceCurvatureScale (Y ∘ ιV) q ≤ B_w := by
    intro q hq
    have hq_lt : riemannianEDistOf g_m (Ψ_gV w₁) q < ENNReal.ofReal (Real.exp w₁.re / 4) := by
      refine hq.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_)
      rw [hw₁_re]; linarith only [hrw_le, Real.exp_pos w.re]
    obtain ⟨z, hz, hz_eq⟩ := pstar_surface_log_graph_intrinsic_ball g_m hEmbV hSmV hIsoV hRegV yV
      hTsc_orth hΩ_open hΨ_inj hΨ_mg.smooth (fun ζ hζ => by simp only [Function.comp_apply, hιV_y]; exact hΨ_gr ζ hζ)
      hball1_Ω hq_lt
    rw [hCurvV, ← hz_eq]
    have hz_Ω : z ∈ Ω_g := hball1_Ω (ball_subset_ball (by norm_num) hz)
    have hre_d : |z.re - w₁.re| < 1 / 2 := (Complex.abs_re_le_norm (z - w₁)).trans_lt (mem_ball_iff_norm.mp hz)
    have hexp_half : Real.exp w.re / 2 ≤ Real.exp z.re := by
      have h1 : Real.exp (-(1 / 2 : ℝ)) * Real.exp w.re ≤ Real.exp z.re := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hw₁_re, (abs_lt.mp hre_d).1])
      have h2 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith only [this]
      nlinarith only [h1, h2, Real.exp_pos w.re]
    refine (hΨ_curv z hz_Ω).trans ?_
    dsimp only [B_w]
    rw [div_le_div_iff₀ (Real.exp_pos z.re) (Real.exp_pos w.re)]
    nlinarith only [hexp_half, hε1000, hC₁bar, Real.exp_pos w.re]
  have hcurv₂ : ∀ q : V₀, riemannianEDistOf g_m (Φ_n w) q ≤ ENNReal.ofReal (4 * r_w) →
      surfaceCurvatureScale (Y ∘ ιV) q ≤ B_w := by
    intro q hq
    have hq_5 : riemannianEDistOf g_m (Φ_n w) q < ENNReal.ofReal (5 * r_w) :=
      hq.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hrw_pos]))
    have hinside : dist (coordinateToEuclidean (Y (ιV (Φ_n w)))) 0 + 5 * r_w < 2 * r := by
      have htri := dist_triangle (coordinateToEuclidean (Y (ιV (Φ_n w)))) (coordinateToEuclidean (Y y)) 0
      nlinarith only [htri, hdw_le, hrw_le, hexp_t4, hRloc_t, hC₂, hRloc_ball, ht_pos]
    have hq_M : thinSlabIntrinsicEDist d (ιV (Φ_n w)) (ιV q) < ENNReal.ofReal (5 * r_w) :=
      (hEdistV (Φ_n w) (by positivity) hinside q).mp hq_5
    have hq_dist_p2 : dist (coordinateToEuclidean (Y (ιV q))) (coordinateToEuclidean (Y (ιV (Φ_n w)))) ≤ 5 * r_w := by
      rw [dist_comm]; exact dist_le_of_thinSlabIntrinsicEDist_le d (by positivity) hq_M.le
    have hq_rad_lo : Real.exp w.re / 2 < dist (coordinateToEuclidean (Y (ιV q))) (coordinateToEuclidean (Y y)) := by
      have htri := dist_triangle (coordinateToEuclidean (Y (ιV (Φ_n w)))) (coordinateToEuclidean (Y (ιV q)))
        (coordinateToEuclidean (Y y))
      rw [dist_comm (coordinateToEuclidean (Y (ιV (Φ_n w)))) (coordinateToEuclidean (Y (ιV q)))] at htri
      linarith only [htri, hq_dist_p2, hdw_ge, hrw_le, Real.exp_pos w.re]
    have hq_rad_hi : dist (coordinateToEuclidean (Y (ιV q))) (coordinateToEuclidean (Y y)) < 2 * Real.exp w.re := by
      have htri := dist_triangle (coordinateToEuclidean (Y (ιV q))) (coordinateToEuclidean (Y (ιV (Φ_n w))))
        (coordinateToEuclidean (Y y))
      linarith only [htri, hq_dist_p2, hdw_le, hrw_le, Real.exp_pos w.re]
    have hq_in : ιV q ∈ oh.SigmaMinus ∪ oh.Ehat := by
      by_cases hneg_im : w.im < 0
      · have hw_buf : w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (-(2 * Real.pi)) 1 := by
          have h1 : 5 * s < Real.exp w.re := by linarith only [hexp_100, hs]
          have h2 : Real.exp w.re < R_loc / (6 * C₂) := by
            rw [lt_div_iff₀ (by positivity : 0 < 6 * C₂)]; nlinarith only [hexp_t4, hRloc_t, hC₂_pos, ht_pos]
          exact ⟨by rw [← Real.log_exp w.re]; exact Real.log_lt_log (by positivity) h1,
            by rw [← Real.log_exp w.re]; exact Real.log_lt_log (Real.exp_pos _) h2,
            by linarith only [hw_im, hpi], by simpa using hneg_im⟩
        have hw_Ω : w ∈ Ω_g := by
          have hrb := hre_in_Ω w.re (by linarith only [hw.1]) (by linarith only [hw.2.1])
          refine ⟨hrb.1, hrb.2, by nlinarith only [hw_im, hN_ge24, hpi3], ?_⟩
          have : -(2 * Real.pi * (N : ℝ)) + 2 * Real.pi * (N : ℝ) = 0 := by ring
          linarith only [hneg_im, this]
        have hp2_S : ιV (Φ_n w) ∈ oh.SigmaMinus := by
          rw [(hagree_n w (pstarSCT_succ_subset hN_ge24 hδ_pos hδ_le hw) hw_Ω).1]; exact hΨ_buf w hw_buf
        have hp2_hi : dist (coordinateToEuclidean (Y (ιV (Φ_n w)))) (coordinateToEuclidean (Y y)) <
            R_loc / (16 * C₂) := by
          rw [lt_div_iff₀ (by positivity : 0 < 16 * C₂)]
          nlinarith only [hdw_le, hexp_t4, hRloc_t, hC₂_pos, ht_pos]
        exact pstar_surface_ball_sub_SigmaMinus_union_Ehat d g oh hN hs hε0 hε1000 hNε hC₂ hRloc_100
          hp2_S (by linarith only [hdw_ge, hexp_100, hs]) hp2_hi (by positivity)
          (by linarith only [hrw_le, hdw_ge, Real.exp_pos w.re]) (ιV q) hq_M.le
      · push Not at hneg_im
        obtain ⟨hp2_S, hp2_nE⟩ := hpos_n w (pstarSCT_succ_subset hN_ge24 hδ_pos hδ_le hw) hneg_im
        have h32 : dist (coordinateToEuclidean (Y (ιV (Φ_n w)))) (coordinateToEuclidean (Y y)) * 3 / 2 <
            R_loc / (5 * C₂) := by
          rw [lt_div_iff₀ (by positivity : 0 < 5 * C₂)]
          nlinarith only [hdw_le, hexp_t4, hRloc_t, hC₂_pos, ht_pos]
        exact Or.inl (oh.intrinsic_ball_in_SigmaMinus _ hp2_S hp2_nE (by linarith only [hdw_ge, hexp_100, hs]) h32
          (hq_M.le.trans (ENNReal.ofReal_le_ofReal (by linarith only [hrw_le, hdw_ge, Real.exp_pos w.re]))))
    rw [hCurvV]
    refine (hcurv_amb (ιV q) hq_in (by linarith only [hq_rad_lo, hexp_100, hs])
      (by linarith only [hq_rad_hi, hexp_t4, ht_pos])).trans ?_
    dsimp only [B_w]
    rw [div_le_div_iff₀ (by linarith only [hq_rad_lo, Real.exp_pos w.re]) (Real.exp_pos w.re)]
    nlinarith only [hq_rad_lo, hC₁_pos]
  have hdp1_le : dist (coordinateToEuclidean (Y (ιV (Ψ_gV w₁)))) (coordinateToEuclidean (Y y)) ≤
      (11 / 10 : ℝ) * Real.exp w.re := by
    have hnsq := pstar_sc_norm_lg hTsc_orth (hΨ_gr w₁ hw₁_Ω)
    have hu1 : |u_g w₁| ≤ (1 / 20 : ℝ) * Real.exp w.re := by
      have h1 := hΨ_ht w₁ hw₁_Ω; rw [hw₁_re] at h1; nlinarith only [h1, hexp_100, hε1000, Real.exp_pos w.re]
    have husq : (u_g w₁) ^ 2 ≤ ((1 / 20 : ℝ) * Real.exp w.re) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu1 2
    rw [hw₁_re] at hnsq
    exact (sq_le_sq₀ dist_nonneg (by positivity)).mp (by nlinarith only [hnsq, husq, Real.exp_pos w.re])
  have hprop₁ : IsClosed (range (Y ∘ ιV) ∩ closedBall ((Y ∘ ιV) (Ψ_gV w₁)) (16 * r_w)) :=
    hPropV (Ψ_gV w₁) (by positivity) (by
      have htri := dist_triangle (coordinateToEuclidean (Y (ιV (Ψ_gV w₁)))) (coordinateToEuclidean (Y y)) 0
      nlinarith only [htri, hdp1_le, hrw_le, hexp_t4, hRloc_t, hC₂, hRloc_ball, ht_pos])
  have hprop₂ : IsClosed (range (Y ∘ ιV) ∩ closedBall ((Y ∘ ιV) (Φ_n w)) (16 * r_w)) :=
    hPropV (Φ_n w) (by positivity) (by
      have htri := dist_triangle (coordinateToEuclidean (Y (ιV (Φ_n w)))) (coordinateToEuclidean (Y y)) 0
      nlinarith only [htri, hdw_le, hrw_le, hexp_t4, hRloc_t, hC₂, hRloc_ball, ht_pos])
  obtain ⟨σ₁, hσ₁, hnear₁⟩ := pstar_surface_log_graph_normal_close_of_slope hEmbV hRegV hN_unit hN_perp
    yV hTsc_orth hΩ_open hw₁_Ω hΨ_mg.smooth (fun ζ hζ => by simp only [Function.comp_apply, hιV_y]; exact hΨ_gr ζ hζ)
    hε0.le (hΨ_sl w₁ hw₁_Ω)
  have hgr1 := hΨ_gr w₁ hw₁_Ω
  have hgr2 := hgr_n w (pstarSCT_succ_subset hN_ge24 hδ_pos hδ_le hw)
  have hgap_w : |T_sc ((Y ∘ ιV) (Φ_n w) - (Y ∘ ιV) (Ψ_gV w₁)) 2| ≤ r_w / 10000 := by
    have hsub : T_sc ((Y ∘ ιV) (Φ_n w) - (Y ∘ ιV) (Ψ_gV w₁)) =
        T_sc (Y (ιV (Φ_n w)) - Y y) - T_sc (Y (ιV (Ψ_gV w₁)) - Y y) := by rw [← map_sub]; congr 1; abel
    rw [hsub, Pi.sub_apply, hgr2, hgr1]
    change |u_n w - u_g w₁| ≤ r_w / 10000
    refine hdiff_le.trans ?_
    dsimp only [r_w]; rw [show 1 / (2000 * C₁bar) * Real.exp w.re / 10000 =
      (1 / (20000000 * C₁bar)) * Real.exp w.re by ring]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hC₁_pos]))
      (Real.exp_pos _).le
  obtain ⟨Φ_loc, u_loc, hΦ_w, -, hΦ_gr, hΦ_mg, -, hΦ_dist⟩ :=
    pstar_surface_ep_tilt_and_lift g_m hEmbV hSmV hIsoV hRegV hMinV hN_cont hN_unit hN_perp
      yV (Ψ_gV w₁) (Φ_n w) hTsc_orth hBw_pos.le hrw_pos hsmall_w hcurv₁ hcurv₂ hprop₁ hprop₂
      (by linarith only [hrw_pos]) hσ₁ (hnear₁.trans (by linarith only [hε1000]))
      (by simp only [Function.comp_apply, hιV_y]; exact (congrFun hgr1 0).trans (congrArg Complex.re hexp_eq))
      (by simp only [Function.comp_apply, hιV_y]; exact (congrFun hgr1 1).trans (congrArg Complex.im hexp_eq))
      (by simp only [Function.comp_apply, hιV_y]; exact congrFun hgr2 0)
      (by simp only [Function.comp_apply, hιV_y]; exact congrFun hgr2 1)
      hgap_w hδ_pos hδ_le_q
      (by dsimp only [δ_EP, r_w]; have : 0 < Real.exp w.re / C₁bar := by positivity
          have h1 : 4 * (1 / (32000 * C₁bar)) * Real.exp w.re = (1 / 8000) * (Real.exp w.re / C₁bar) := by ring
          have h2 : 1 / (2000 * C₁bar) * Real.exp w.re / 2 = (1 / 4000) * (Real.exp w.re / C₁bar) := by ring
          linarith only [h1, h2, this])
  exact ⟨Φ_loc, u_loc, hΦ_w, fun z hz => by have := hΦ_gr z hz; simp only [Function.comp_apply, hιV_y] at this; exact this,
    hΦ_mg, hΦ_dist⟩

end PStarSurfaceSCStep
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_sc_step_depth
#print axioms TwoAxisHelicoid.pstar_sc_step_ep_local
