import TwoAxisHelicoid.ThinSlabPropII13StepBase
import TwoAxisHelicoid.ThinSlabPropII13NestingLip

/-!
# Thin-slab CM IV Prop II.1.3 nesting auxiliary lemmas (`NestingAux`)

Reusable geometric primitives for `ThinSlabPropII13NestingEasy`, `NestingBigA`, `NestingBigA3`, and `NestingBig`:
1. `thinSlab_SigmaMinus_height_le_3s`, `thinSlab_opposite_height_ge_3s`, and `thinSlab_U_low_U_high_disj_gt3s`.
2. `thinSlab_Ψ₂_lower_g_companion`: lower `g.Ψ` companion for `ds.Ψ₂`.
3. `thinSlab_frontier_W_side_in_Core4`: every point of `frontier W_side` with `dist < 4 * s` lies in `Σ_{y, 4 * s}`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 2. Ambient height bounds & `U_low` / `U_high` disjointness outside `B̄_{3 * s}` -/

private theorem L_norm_tilt_le
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10000)
    (hC₂ : 8 ≤ C₂) (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    (hβ : β₀ * r ≤ (1 / (16000 * C₂)) * R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    (ds : ThinSlabDoubleSpiralData d g) :
    Real.sqrt ((ds.L_norm ![0, 0, 1] 0) ^ 2 + (ds.L_norm ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000 ∧
    Real.sqrt ((ds.L_norm.symm ![0, 0, 1] 0) ^ 2 + (ds.L_norm.symm ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000 ∧
    999999 / 1000000 ≤ |ds.L_norm ![0, 0, 1] 2| ∧
    ds.L_norm.symm ![0, 0, 1] 2 = ds.L_norm ![0, 0, 1] 2 := by
  have htilt_g : Real.sqrt ((g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000 :=
    thinSlab_frame_almost_vertical d hp hN hε_pos hε_le hC₂ hscale hβ g
  have ht1 : Real.sqrt ((ds.L_norm ![0, 0, 1] 0) ^ 2 + (ds.L_norm ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000 := by
    rcases ds.choice with ⟨_, hL, _⟩ | ⟨_, hL, _⟩
    · rwa [hL]
    · rw [hL]; simpa [utsMgHeightFlip] using htilt_g
  have hsymm2 : ds.L_norm.symm ![0, 0, 1] 2 = ds.L_norm ![0, 0, 1] 2 := by
    have h1 := orthogonal_symm_dot_right ds.L_orth ![0, 0, 1] ![0, 0, 1]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, mul_zero,
      mul_one, zero_add] at h1
    exact h1
  have hu1 : (ds.L_norm ![0, 0, 1] 0) ^ 2 + (ds.L_norm ![0, 0, 1] 1) ^ 2 + (ds.L_norm ![0, 0, 1] 2) ^ 2 = 1 := by
    have h1 := ds.L_orth ![0, 0, 1] ![0, 0, 1]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add] at h1
    nlinarith only [h1]
  have hu2 : (ds.L_norm.symm ![0, 0, 1] 0) ^ 2 + (ds.L_norm.symm ![0, 0, 1] 1) ^ 2 +
      (ds.L_norm.symm ![0, 0, 1] 2) ^ 2 = 1 := by
    have h1 := orthogonal_symm ds.L_orth ![0, 0, 1] ![0, 0, 1]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add] at h1
    nlinarith only [h1]
  have hsq1 : (ds.L_norm ![0, 0, 1] 0) ^ 2 + (ds.L_norm ![0, 0, 1] 1) ^ 2 ≤ (1 / 2000 : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht1 2; rwa [Real.sq_sqrt (by positivity)] at h
  have hsq2 : (ds.L_norm.symm ![0, 0, 1] 0) ^ 2 + (ds.L_norm.symm ![0, 0, 1] 1) ^ 2 ≤ (1 / 2000 : ℝ) ^ 2 := by
    rw [hsymm2] at hu2; linarith only [hu1, hu2, hsq1]
  have ht2 : Real.sqrt ((ds.L_norm.symm ![0, 0, 1] 0) ^ 2 + (ds.L_norm.symm ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000 := by
    calc Real.sqrt _ ≤ Real.sqrt ((1 / 2000 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq2
      _ = 1 / 2000 := Real.sqrt_sq (by norm_num)
  have h2_ge : 999999 / 1000000 ≤ |ds.L_norm ![0, 0, 1] 2| := by
    have hsq : (999999 / 1000000 : ℝ) ^ 2 ≤ |ds.L_norm ![0, 0, 1] 2| ^ 2 := by
      rw [sq_abs]; nlinarith only [hu1, hsq1]
    exact le_of_sq_le_sq hsq (abs_nonneg _)
  exact ⟨ht1, ht2, h2_ge, hsymm2⟩

private theorem horiz_norm_L_norm_le
    {L : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (hL_orth : ∀ a b, L a ⬝ᵥ L b = a ⬝ᵥ b)
    (htilt : Real.sqrt ((L ![0, 0, 1] 0) ^ 2 + (L ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000)
    (v : Fin 3 → ℝ) :
    ‖spatialGraphProjection 0 1 (L v)‖ ≤ ‖spatialGraphProjection 0 1 v‖ + (1 / 2000 : ℝ) * |v 2| := by
  have hv_split : v = ![v 0, v 1, 0] + v 2 • ![0, 0, 1] := by
    ext j; fin_cases j <;> simp
  have hL_split : L v = L ![v 0, v 1, 0] + v 2 • L ![0, 0, 1] := by
    conv_lhs => rw [hv_split, map_add, map_smul]
  have hp_eq : spatialGraphProjection 0 1 (L v) =
      spatialGraphProjection 0 1 (L ![v 0, v 1, 0]) + (v 2 : ℂ) * spatialGraphProjection 0 1 (L ![0, 0, 1]) := by
    rw [hL_split]; apply Complex.ext <;> simp [spatialGraphProjection]
  rw [hp_eq]
  have htri := norm_add_le (spatialGraphProjection 0 1 (L ![v 0, v 1, 0]))
    ((v 2 : ℂ) * spatialGraphProjection 0 1 (L ![0, 0, 1]))
  have h1 : ‖spatialGraphProjection 0 1 (L ![v 0, v 1, 0])‖ ≤ ‖spatialGraphProjection 0 1 v‖ := by
    have ha : ‖spatialGraphProjection 0 1 (L ![v 0, v 1, 0])‖ ^ 2 ≤
        (L ![v 0, v 1, 0] 0) ^ 2 + (L ![v 0, v 1, 0] 1) ^ 2 + (L ![v 0, v 1, 0] 2) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [spatialGraphProjection]
      nlinarith only [sq_nonneg (L ![v 0, v 1, 0] 2)]
    have hb : (L ![v 0, v 1, 0] 0) ^ 2 + (L ![v 0, v 1, 0] 1) ^ 2 + (L ![v 0, v 1, 0] 2) ^ 2 =
        ‖spatialGraphProjection 0 1 v‖ ^ 2 := by
      have ho := hL_orth ![v 0, v 1, 0] ![v 0, v 1, 0]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero] at ho
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [spatialGraphProjection]; nlinarith only [ho]
    exact le_of_sq_le_sq (ha.trans_eq hb) (norm_nonneg _)
  have h2 : ‖(v 2 : ℂ) * spatialGraphProjection 0 1 (L ![0, 0, 1])‖ ≤ (1 / 2000 : ℝ) * |v 2| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm |v 2|]
    have hnorm : ‖spatialGraphProjection 0 1 (L ![0, 0, 1])‖ =
        Real.sqrt ((L ![0, 0, 1] 0) ^ 2 + (L ![0, 0, 1] 1) ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp [spatialGraphProjection, sq]
    rw [hnorm]
    exact mul_le_mul_of_nonneg_right htilt (abs_nonneg _)
  linarith only [htri, h1, h2]

theorem thinSlab_SigmaMinus_height_le_3s
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10000)
    (hC₂ : 8 ≤ C₂) (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    (hβ : β₀ * r ≤ (1 / (16000 * C₂)) * R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    (B : ThinSlabRegionsBundle d g)
    {q : M} (hq : q ∈ B.oh.SigmaMinus)
    (hq_gt : 3 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y))) :
    Y q 2 - Y y 2 ≤ (176 / 100 : ℝ) * s +
      (2 / 1000 : ℝ) * ‖spatialGraphProjection 0 1 (Y q) - spatialGraphProjection 0 1 (Y y)‖ := by
  have hs_pos : 0 < s := hp.s_pos
  obtain ⟨ht1, ht2, h2_ge, hsymm2⟩ := L_norm_tilt_le hp hN hε_pos hε_le hC₂ hscale hβ B.ds
  set v : Fin 3 → ℝ := Y q - Y y
  have hproj_eq : spatialGraphProjection 0 1 v =
      spatialGraphProjection 0 1 (Y q) - spatialGraphProjection 0 1 (Y y) := by
    apply Complex.ext <;> simp [v, spatialGraphProjection]
  have hv_le : ‖spatialGraphProjection 0 1 (B.ds.L_norm v)‖ ≤
      ‖spatialGraphProjection 0 1 v‖ + (1 / 2000 : ℝ) * |v 2| :=
    horiz_norm_L_norm_le B.ds.L_orth ht1 v
  have hP2_eq : B.ds.L_norm v 2 =
      v 0 * B.ds.L_norm.symm ![0, 0, 1] 0 + v 1 * B.ds.L_norm.symm ![0, 0, 1] 1 +
      v 2 * B.ds.L_norm ![0, 0, 1] 2 := by
    have hdot := B.ds.L_orth v (B.ds.L_norm.symm ![0, 0, 1])
    simp only [ContinuousLinearEquiv.apply_symm_apply, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_zero, zero_add, mul_one] at hdot
    rw [hsymm2] at hdot; exact hdot
  have hcs : |v 0 * B.ds.L_norm.symm ![0, 0, 1] 0 + v 1 * B.ds.L_norm.symm ![0, 0, 1] 1| ≤
      (1 / 2000 : ℝ) * ‖spatialGraphProjection 0 1 v‖ := by
    have h1 : (v 0 * B.ds.L_norm.symm ![0, 0, 1] 0 + v 1 * B.ds.L_norm.symm ![0, 0, 1] 1) ^ 2 ≤
        (v 0 ^ 2 + v 1 ^ 2) * ((B.ds.L_norm.symm ![0, 0, 1] 0) ^ 2 + (B.ds.L_norm.symm ![0, 0, 1] 1) ^ 2) := by
      nlinarith only [sq_nonneg (v 0 * B.ds.L_norm.symm ![0, 0, 1] 1 - v 1 * B.ds.L_norm.symm ![0, 0, 1] 0)]
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity)] at h2
    have hvn : Real.sqrt (v 0 ^ 2 + v 1 ^ 2) = ‖spatialGraphProjection 0 1 v‖ := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp [spatialGraphProjection, sq]
    rw [hvn] at h2
    nlinarith only [h2, ht2, norm_nonneg (spatialGraphProjection 0 1 v)]
  rw [← hproj_eq]
  change v 2 ≤ _
  by_cases hv2_nn : 0 ≤ v 2
  · rw [abs_of_nonneg hv2_nn] at hv_le
    rw [B.SigmaMinus_eq] at hq
    by_cases hL : 0 ≤ B.ds.L_norm ![0, 0, 1] 2
    · simp only [hL, ↓reduceIte] at hq
      have hbd : B.ds.L_norm v 2 ≤ (175 / 100 : ℝ) * s + (1 / 1000 : ℝ) * ‖spatialGraphProjection 0 1 (B.ds.L_norm v)‖ :=
        B.sp.U_low_height_le q hq hq_gt
      have hL_ge : 999999 / 1000000 ≤ B.ds.L_norm ![0, 0, 1] 2 := by rwa [abs_of_nonneg hL] at h2_ge
      have hterm : (999999 / 1000000 : ℝ) * v 2 ≤ v 2 * B.ds.L_norm ![0, 0, 1] 2 := by nlinarith only [hL_ge, hv2_nn]
      linarith only [hbd, hv_le, hP2_eq, (abs_le.mp hcs).1, hterm, hs_pos, norm_nonneg (spatialGraphProjection 0 1 v)]
    · simp only [hL, ↓reduceIte] at hq
      have hbd : -((175 / 100 : ℝ) * s + (1 / 1000 : ℝ) * ‖spatialGraphProjection 0 1 (B.ds.L_norm v)‖) ≤ B.ds.L_norm v 2 :=
        B.sp.U_high_height_ge q hq hq_gt
      have hL_le : B.ds.L_norm ![0, 0, 1] 2 ≤ -(999999 / 1000000 : ℝ) := by
        rw [abs_of_neg (not_le.mp hL)] at h2_ge; linarith only [h2_ge]
      have hterm : v 2 * B.ds.L_norm ![0, 0, 1] 2 ≤ -(999999 / 1000000 : ℝ) * v 2 := by nlinarith only [hL_le, hv2_nn]
      linarith only [hbd, hv_le, hP2_eq, (abs_le.mp hcs).2, hterm, hs_pos, norm_nonneg (spatialGraphProjection 0 1 v)]
  · push Not at hv2_nn
    have : (0 : ℝ) ≤ (176 / 100 : ℝ) * s + (2 / 1000 : ℝ) * ‖spatialGraphProjection 0 1 v‖ := by positivity
    linarith only [hv2_nn, this]

theorem thinSlab_opposite_height_ge_3s
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10000)
    (hC₂ : 8 ≤ C₂) (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    (hβ : β₀ * r ≤ (1 / (16000 * C₂)) * R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    (B : ThinSlabRegionsBundle d g)
    {q : M} (hq : q ∈ if 0 ≤ B.ds.L_norm ![0, 0, 1] 2 then B.sp.U_high else B.sp.U_low)
    (hq_gt : 3 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y))) :
    -((176 / 100 : ℝ) * s +
      (2 / 1000 : ℝ) * ‖spatialGraphProjection 0 1 (Y q) - spatialGraphProjection 0 1 (Y y)‖) ≤
      Y q 2 - Y y 2 := by
  have hs_pos : 0 < s := hp.s_pos
  obtain ⟨ht1, ht2, h2_ge, hsymm2⟩ := L_norm_tilt_le hp hN hε_pos hε_le hC₂ hscale hβ B.ds
  set v : Fin 3 → ℝ := Y q - Y y
  have hproj_eq : spatialGraphProjection 0 1 v =
      spatialGraphProjection 0 1 (Y q) - spatialGraphProjection 0 1 (Y y) := by
    apply Complex.ext <;> simp [v, spatialGraphProjection]
  have hv_le : ‖spatialGraphProjection 0 1 (B.ds.L_norm v)‖ ≤
      ‖spatialGraphProjection 0 1 v‖ + (1 / 2000 : ℝ) * |v 2| :=
    horiz_norm_L_norm_le B.ds.L_orth ht1 v
  have hP2_eq : B.ds.L_norm v 2 =
      v 0 * B.ds.L_norm.symm ![0, 0, 1] 0 + v 1 * B.ds.L_norm.symm ![0, 0, 1] 1 +
      v 2 * B.ds.L_norm ![0, 0, 1] 2 := by
    have hdot := B.ds.L_orth v (B.ds.L_norm.symm ![0, 0, 1])
    simp only [ContinuousLinearEquiv.apply_symm_apply, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_zero, zero_add, mul_one] at hdot
    rw [hsymm2] at hdot; exact hdot
  have hcs : |v 0 * B.ds.L_norm.symm ![0, 0, 1] 0 + v 1 * B.ds.L_norm.symm ![0, 0, 1] 1| ≤
      (1 / 2000 : ℝ) * ‖spatialGraphProjection 0 1 v‖ := by
    have h1 : (v 0 * B.ds.L_norm.symm ![0, 0, 1] 0 + v 1 * B.ds.L_norm.symm ![0, 0, 1] 1) ^ 2 ≤
        (v 0 ^ 2 + v 1 ^ 2) * ((B.ds.L_norm.symm ![0, 0, 1] 0) ^ 2 + (B.ds.L_norm.symm ![0, 0, 1] 1) ^ 2) := by
      nlinarith only [sq_nonneg (v 0 * B.ds.L_norm.symm ![0, 0, 1] 1 - v 1 * B.ds.L_norm.symm ![0, 0, 1] 0)]
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity)] at h2
    have hvn : Real.sqrt (v 0 ^ 2 + v 1 ^ 2) = ‖spatialGraphProjection 0 1 v‖ := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp [spatialGraphProjection, sq]
    rw [hvn] at h2
    nlinarith only [h2, ht2, norm_nonneg (spatialGraphProjection 0 1 v)]
  rw [← hproj_eq]
  change _ ≤ v 2
  by_cases hv2_le : v 2 ≤ 0
  · rw [abs_of_nonpos hv2_le] at hv_le
    by_cases hL : 0 ≤ B.ds.L_norm ![0, 0, 1] 2
    · simp only [hL, ↓reduceIte] at hq
      have hbd : -((175 / 100 : ℝ) * s + (1 / 1000 : ℝ) * ‖spatialGraphProjection 0 1 (B.ds.L_norm v)‖) ≤ B.ds.L_norm v 2 :=
        B.sp.U_high_height_ge q hq hq_gt
      have hL_ge : 999999 / 1000000 ≤ B.ds.L_norm ![0, 0, 1] 2 := by rwa [abs_of_nonneg hL] at h2_ge
      have hterm : v 2 * B.ds.L_norm ![0, 0, 1] 2 ≤ (999999 / 1000000 : ℝ) * v 2 := by nlinarith only [hL_ge, hv2_le]
      linarith only [hbd, hv_le, hP2_eq, (abs_le.mp hcs).2, hterm, hs_pos, norm_nonneg (spatialGraphProjection 0 1 v)]
    · simp only [hL, ↓reduceIte] at hq
      have hbd : B.ds.L_norm v 2 ≤ (175 / 100 : ℝ) * s + (1 / 1000 : ℝ) * ‖spatialGraphProjection 0 1 (B.ds.L_norm v)‖ :=
        B.sp.U_low_height_le q hq hq_gt
      have hL_le : B.ds.L_norm ![0, 0, 1] 2 ≤ -(999999 / 1000000 : ℝ) := by
        rw [abs_of_neg (not_le.mp hL)] at h2_ge; linarith only [h2_ge]
      have hterm : -(999999 / 1000000 : ℝ) * v 2 ≤ v 2 * B.ds.L_norm ![0, 0, 1] 2 := by nlinarith only [hL_le, hv2_le]
      linarith only [hbd, hv_le, hP2_eq, (abs_le.mp hcs).1, hterm, hs_pos, norm_nonneg (spatialGraphProjection 0 1 v)]
  · push Not at hv2_le
    have : (0 : ℝ) ≤ (176 / 100 : ℝ) * s + (2 / 1000 : ℝ) * ‖spatialGraphProjection 0 1 v‖ := by positivity
    linarith only [hv2_le, this]

theorem thinSlab_U_low_U_high_disj_gt3s
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hN : 24 ≤ N) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    (B : ThinSlabRegionsBundle d g)
    {q : M} (hq_l : q ∈ B.sp.U_low) (hq_h : q ∈ B.sp.U_high) :
    dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ≤ 3 * s := by
  by_contra hgt
  push Not at hgt
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  set P : Fin 3 → ℝ := B.ds.L_norm (Y q - Y y)
  set z : ℂ := spatialGraphProjection 0 1 P
  have hdist_sq : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ^ 2 = ‖z‖ ^ 2 + P 2 ^ 2 := by
    have h1 := orthogonal_coord_norm_eq B.ds.L_orth (Y q - Y y)
    have h2 : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) =
        ‖coordinateToEuclidean (Y q - Y y)‖ := by rw [dist_eq_norm, map_sub]
    rw [h2, ← h1]
    have h3 : ‖coordinateToEuclidean P‖ ^ 2 = P 0 ^ 2 + P 1 ^ 2 + P 2 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, star_trivial]
      simp [dotProduct, Fin.sum_univ_three]; ring
    have h4 : ‖z‖ ^ 2 = P 0 ^ 2 + P 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [z, spatialGraphProjection]; ring
    linarith only [h3, h4]
  by_cases hz_le : ‖z‖ ≤ s / 4
  · have hl := B.sp.U_low_height_le q hq_l hgt
    have hh := B.sp.U_high_height_ge q hq_h hgt
    have hP2_abs : |P 2| ≤ 2 * s := abs_le.mpr ⟨by linarith only [hh, hz_le, hs_pos], by linarith only [hl, hz_le, hs_pos]⟩
    have hP2_sq : P 2 ^ 2 ≤ (2 * s) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hP2_abs 2
    have h9 : (3 * s) ^ 2 < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ^ 2 :=
      sq_lt_sq' (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y q)) (y := coordinateToEuclidean (Y y)), hs_pos]) hgt
    nlinarith only [hdist_sq, hP2_sq, hz_le, norm_nonneg z, h9, hs_pos]
  · push Not at hz_le
    have hz_pos : 0 < ‖z‖ := (by positivity : (0 : ℝ) < s / 4).trans hz_le
    have hz_lt : ‖z‖ < R_loc / (2 * C₂) := by
      have hD_lt : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < B.base.R_out :=
        mem_ball.mp (B.base.D_maps (B.sp.W_low_sub_D (B.sp.U_low_eq ▸ hq_l).1))
      have hz_le_d : ‖z‖ ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) := by
        nlinarith only [hdist_sq, sq_nonneg (P 2), norm_nonneg z,
          dist_nonneg (x := coordinateToEuclidean (Y q)) (y := coordinateToEuclidean (Y y))]
      linarith only [hz_le_d, hD_lt, B.base.R_out_mem.2, hs_out, hs_pos,
        show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
    have hN20 : (20 : ℝ) ≤ ((N - 4 : ℕ) : ℝ) := by exact_mod_cast (show 20 ≤ N - 4 by omega)
    set ez : ℂ := z / (‖z‖ : ℂ)
    have hez : ‖ez‖ = 1 := by
      dsimp only [ez]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hz_pos.le, div_self hz_pos.ne']
    obtain ⟨θ, hθ1, hθ2, hθ_exp⟩ := thin_slab_exists_angle_in_band (g.α + 5 * Real.pi) hez
    set w : ℂ := (Real.log ‖z‖ : ℂ) + (θ : ℂ) * I
    have hw_in : w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 4 * Real.pi) (N - 4) :=
      ⟨by simp [w]; exact Real.log_lt_log (by positivity) hz_le,
       by simp [w]; exact Real.log_lt_log hz_pos hz_lt,
       by simp [w]; linarith only [hθ1, Real.pi_pos],
       by simp [w]; nlinarith only [hθ2, hN20, Real.pi_pos]⟩
    have hexp_w : z = exp w := by
      dsimp only [w]; rw [exp_add, ← Complex.ofReal_exp, Real.exp_log hz_pos, hθ_exp]
      dsimp only [ez]; field_simp [Complex.ofReal_ne_zero.mpr hz_pos.ne']
    have h1 := B.sp.U_low_below_g_inner2 q hq_l hgt w hw_in hexp_w
    have h2 := B.sp.U_high_above_g_inner2 q hq_h hgt w hw_in hexp_w
    linarith only [h1, h2]

/-! ## 3. Lower `g.Ψ` companion for `ds.Ψ₂` and radial shift bounds for `g.Ψ` -/

theorem thinSlab_Ψ₂_lower_g_companion
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10000)
    (hC₂ : 8 ≤ C₂) (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    (hβ : β₀ * r ≤ (1 / (16000 * C₂)) * R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    (B : ThinSlabRegionsBundle d g)
    {ρ θ : ℝ}
    (hρ_lo : (4 / 5 : ℝ) * s ≤ ρ) (hρ_hi : ρ ≤ R_loc / (4 * C₂) - s / 4)
    (hθ_lo : B.ds.α₂ + 2 * Real.pi ≤ θ) (hθ_hi : θ ≤ B.ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)) :
    let w : ℂ := (Real.log ρ : ℂ) + (θ : ℂ) * I
    ∃ w_star : ℂ, ∃ Δu : ℝ,
      w_star.re = Real.log ρ ∧
      w_star.im ∈ Icc (g.α + 3 * Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - 3 * Real.pi) ∧
      w_star ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N ∧
      0 < Δu ∧
      Δu = |B.ds.u₂_norm w - B.ds.u_norm w_star| ∧
      (999 / 1000 : ℝ) * Δu ≤ Y (B.ds.Ψ₂ w) 2 - Y (g.Ψ w_star) 2 ∧
      ‖spatialGraphProjection 0 1 (Y (B.ds.Ψ₂ w)) - spatialGraphProjection 0 1 (Y (g.Ψ w_star))‖ ≤
        (1 / 2000 : ℝ) * Δu := by
  intro w
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hs_out4 : 50 * s < R_loc / (4 * C₂) := by
    linarith only [hs_out, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hρ_pos : 0 < ρ := by linarith only [hρ_lo, hs_pos]
  have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
  have hN2 : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 1)
  have hN3 : ((N - 3 : ℕ) : ℝ) + 1 = ((N - 2 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 2)
  have hw_ext : w ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N := by
    have h1 : R_loc / (4 * C₂) < (7 / 24 : ℝ) * R_loc / C₂ := by
      have hpos : 0 < R_loc / (4 * C₂) := by linarith only [hs_out4, hs_pos]
      linarith only [hpos, show (7 / 24 : ℝ) * R_loc / C₂ = (7 / 6 : ℝ) * (R_loc / (4 * C₂)) by ring]
    exact ⟨by simp [w]; exact Real.log_lt_log (by positivity) (by linarith only [hρ_lo, hs_pos]),
      by simp [w]; exact Real.log_lt_log hρ_pos (by linarith only [hρ_hi, h1, hs_pos]),
      by simp [w]; rw [B.ds.α₂_eq] at hθ_lo; linarith only [hθ_lo, Real.pi_pos],
      by simp [w]; rw [B.ds.α₂_eq] at hθ_hi; nlinarith only [hθ_hi, hN2, hN3, Real.pi_pos]⟩
  have hbt := B.ds.Ψ₂_between_ext w hw_ext
  obtain ⟨ht1, ht2, h2_ge, hsymm2⟩ := L_norm_tilt_le hp hN hε_pos hε_le hC₂ hscale hβ B.ds
  have hρ_lt2 : ρ < R_loc / (2 * C₂) := by
    linarith only [hρ_hi, hs_out4, hs_pos, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hdiff_eq : ∀ (w_s : ℂ), w_s ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N →
      exp w_s = exp w →
      Y (B.ds.Ψ₂ w) - Y (g.Ψ w_s) = (B.ds.u₂_norm w - B.ds.u_norm w_s) • B.ds.L_norm.symm ![0, 0, 1] := by
    intro w_s hw_s hexp
    have hL : B.ds.L_norm (Y (B.ds.Ψ₂ w) - Y (g.Ψ w_s)) =
        (B.ds.u₂_norm w - B.ds.u_norm w_s) • ![0, 0, 1] := by
      rw [show Y (B.ds.Ψ₂ w) - Y (g.Ψ w_s) = (Y (B.ds.Ψ₂ w) - Y y) - (Y (g.Ψ w_s) - Y y) by abel,
        map_sub, B.ds.Ψ₂_graph_ext w hw_ext, B.ds.mg_norm.graph w_s hw_s]
      ext j; fin_cases j <;> simp [logarithmicGraph, hexp]
    have := congrArg B.ds.L_norm.symm hL
    rwa [map_smul, ContinuousLinearEquiv.symm_apply_apply] at this
  by_cases hL : 0 ≤ B.ds.L_norm ![0, 0, 1] 2
  · set w_s : ℂ := w + logarithmicGraphStep
    have hw_s_re : w_s.re = Real.log ρ := by simp [w_s, w, logarithmicGraphStep]
    have hw_s_im : w_s.im ∈ Icc (g.α + 3 * Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - 3 * Real.pi) := by
      have him : w_s.im = θ + 2 * Real.pi := by simp [w_s, w, logarithmicGraphStep]
      rw [him]; rw [B.ds.α₂_eq] at hθ_lo hθ_hi
      exact ⟨by linarith only [hθ_lo, Real.pi_pos], by nlinarith only [hθ_hi, hN1, hN2, hN3, Real.pi_pos]⟩
    have hw_s_dom : w_s ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
      ⟨by rw [hw_s_re]; exact Real.log_lt_log (by positivity) (by linarith only [hρ_lo, hs_pos]),
       by rw [hw_s_re]; exact Real.log_lt_log hρ_pos hρ_lt2,
       by linarith only [hw_s_im.1, Real.pi_pos], by linarith only [hw_s_im.2, Real.pi_pos]⟩
    have hexp : exp w_s = exp w := by
      dsimp only [w_s]; rw [logarithmicGraphStep, exp_add, Complex.exp_two_pi_mul_I, mul_one]
    set Δu : ℝ := B.ds.u₂_norm w - B.ds.u_norm w_s
    have hΔu_pos : 0 < Δu := sub_pos.mpr hbt.1
    have hd := hdiff_eq w_s hw_s_dom hexp
    refine ⟨w_s, Δu, hw_s_re, hw_s_im, hw_s_dom, hΔu_pos, (abs_of_pos hΔu_pos).symm, ?_, ?_⟩
    · have h2 := congrFun hd 2
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hsymm2] at h2
      have hL_ge : 999999 / 1000000 ≤ B.ds.L_norm ![0, 0, 1] 2 := by rwa [abs_of_nonneg hL] at h2_ge
      rw [h2]; nlinarith only [hL_ge, hΔu_pos]
    · have hp_eq : spatialGraphProjection 0 1 (Y (B.ds.Ψ₂ w)) - spatialGraphProjection 0 1 (Y (g.Ψ w_s)) =
          (Δu : ℂ) * spatialGraphProjection 0 1 (B.ds.L_norm.symm ![0, 0, 1]) := by
        have h0 := congrFun hd 0; have h1 := congrFun hd 1
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h0 h1
        apply Complex.ext <;> simp [spatialGraphProjection, h0, h1, Δu]
      rw [hp_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hΔu_pos.le]
      have hnorm : ‖spatialGraphProjection 0 1 (B.ds.L_norm.symm ![0, 0, 1])‖ =
          Real.sqrt ((B.ds.L_norm.symm ![0, 0, 1] 0) ^ 2 + (B.ds.L_norm.symm ![0, 0, 1] 1) ^ 2) := by
        rw [Complex.norm_def, Complex.normSq_apply]; simp [spatialGraphProjection, sq]
      rw [hnorm]; nlinarith only [ht2, hΔu_pos]
  · set w_s : ℂ := w
    have hw_s_re : w_s.re = Real.log ρ := by simp [w_s, w]
    have hw_s_im : w_s.im ∈ Icc (g.α + 3 * Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - 3 * Real.pi) := by
      simp only [w_s, w, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
      rw [B.ds.α₂_eq] at hθ_lo hθ_hi
      exact ⟨by linarith only [hθ_lo, Real.pi_pos], by nlinarith only [hθ_hi, hN1, hN2, hN3, Real.pi_pos]⟩
    have hw_s_dom : w_s ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
      ⟨by rw [hw_s_re]; exact Real.log_lt_log (by positivity) (by linarith only [hρ_lo, hs_pos]),
       by rw [hw_s_re]; exact Real.log_lt_log hρ_pos hρ_lt2,
       by linarith only [hw_s_im.1, Real.pi_pos], by linarith only [hw_s_im.2, Real.pi_pos]⟩
    set Δu : ℝ := B.ds.u_norm w - B.ds.u₂_norm w
    have hΔu_pos : 0 < Δu := sub_pos.mpr hbt.2
    have hd := hdiff_eq w_s hw_s_dom rfl
    refine ⟨w_s, Δu, hw_s_re, hw_s_im, hw_s_dom, hΔu_pos, by rw [abs_sub_comm]; exact (abs_of_pos hΔu_pos).symm, ?_, ?_⟩
    · have h2 := congrFun hd 2
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hsymm2] at h2
      have hL_le : B.ds.L_norm ![0, 0, 1] 2 ≤ -(999999 / 1000000 : ℝ) := by
        rw [abs_of_neg (not_le.mp hL)] at h2_ge; linarith only [h2_ge]
      rw [h2]; dsimp only [Δu] at hΔu_pos ⊢; nlinarith only [hL_le, hΔu_pos]
    · have hp_eq : spatialGraphProjection 0 1 (Y (B.ds.Ψ₂ w)) - spatialGraphProjection 0 1 (Y (g.Ψ w_s)) =
          (-(Δu : ℂ)) * spatialGraphProjection 0 1 (B.ds.L_norm.symm ![0, 0, 1]) := by
        have h0 := congrFun hd 0; have h1 := congrFun hd 1
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h0 h1
        dsimp only [w_s] at h0 h1 ⊢
        apply Complex.ext <;> simp [spatialGraphProjection, h0, h1, Δu]
      rw [hp_eq, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hΔu_pos.le]
      have hnorm : ‖spatialGraphProjection 0 1 (B.ds.L_norm.symm ![0, 0, 1])‖ =
          Real.sqrt ((B.ds.L_norm.symm ![0, 0, 1] 0) ^ 2 + (B.ds.L_norm.symm ![0, 0, 1] 1) ^ 2) := by
        rw [Complex.norm_def, Complex.normSq_apply]; simp [spatialGraphProjection, sq]
      rw [hnorm]; nlinarith only [ht2, hΔu_pos]


/-! ## 4. Frontier of `W_side` inside `B_{4 * s}(y)` lies in `Σ_{y, 4 * s}` -/

private theorem thinSlab_radial_in_B4s
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s : ℝ} {C₁ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    {L : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ : ℂ → M} {u : ℂ → ℝ} {r_in r_out α ε : ℝ} {m : ℕ}
    (hmg : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) L Ψ u r_in r_out α m ε)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 1000)
    (hr_in_pos : 0 < r_in) (hr_in_lt : r_in < (4 / 5 : ℝ) * s) (_hr_out_gt : (4 / 5 : ℝ) * s < r_out)
    (hΨ_V : ∀ z ∈ almostFlatLogRegion r_in r_out α m, Ψ z ∈ V)
    (hdist_sq : ∀ z ∈ almostFlatLogRegion r_in r_out α m,
      dist (coordinateToEuclidean (Y (Ψ z))) (coordinateToEuclidean (Y y)) ^ 2 = Real.exp z.re ^ 2 + u z ^ 2)
    (htight_u : ∀ z ∈ almostFlatLogRegion r_in r_out α m,
      |u z| ≤ (175 / 100 : ℝ) * s + (1 / 1000 : ℝ) * |Real.exp z.re - s|)
    (hbase : ∀ θ ∈ Ioo α (α + 2 * Real.pi * (m : ℝ)),
      Ψ ((Real.log ((4 / 5 : ℝ) * s) : ℂ) + (θ : ℂ) * I) ∈ thinSlabExtrinsicBallComponent Y V y (2 * s))
    {ρ θ : ℝ} (hρ_lo : (4 / 5 : ℝ) * s ≤ ρ) (hρ_hi : ρ < r_out)
    (hθ : θ ∈ Ioo α (α + 2 * Real.pi * (m : ℝ)))
    (hdist : dist (coordinateToEuclidean (Y (Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I)))) (coordinateToEuclidean (Y y)) < 4 * s) :
    Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ thinSlabExtrinsicBallComponent Y V y (4 * s) := by
  have hs_pos : 0 < s := hp.s_pos
  have hdom : ∀ t ∈ Icc ((4 / 5 : ℝ) * s) ρ,
      (Real.log t : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion r_in r_out α m := fun t ht =>
    ⟨by simp; exact Real.log_lt_log hr_in_pos (hr_in_lt.trans_le ht.1),
     by simp; exact Real.log_lt_log (by linarith only [ht.1, hs_pos]) (ht.2.trans_lt hρ_hi),
     by simp; exact hθ.1, by simp; exact hθ.2⟩
  have hρ_lt4 : ρ < 4 * s := by
    have hsq := hdist_sq _ (hdom ρ (right_mem_Icc.mpr hρ_lo))
    have hre : ((Real.log ρ : ℂ) + (θ : ℂ) * I).re = Real.log ρ := by simp
    rw [hre, Real.exp_log (by linarith only [hρ_lo, hs_pos])] at hsq
    have h4 : dist (coordinateToEuclidean (Y (Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I)))) (coordinateToEuclidean (Y y)) ^ 2 < (4 * s) ^ 2 :=
      sq_lt_sq' (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y (Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I)))) (y := coordinateToEuclidean (Y y)), hs_pos]) hdist
    nlinarith only [hsq, h4, sq_nonneg (u ((Real.log ρ : ℂ) + (θ : ℂ) * I)), hρ_lo, hs_pos]
  have hmono := thinSlab_radial_strict_mono_sq_any hmg hε_nn hε_le (θ := θ) (r₁ := (4 / 5 : ℝ) * s) (r₂ := ρ)
    (by positivity) hdom (fun t ht => by
      have hu := htight_u _ (hdom t (Ioo_subset_Icc_self ht))
      have hre : ((Real.log t : ℂ) + (θ : ℂ) * I).re = Real.log t := by simp
      rw [hre, Real.exp_log (by linarith only [ht.1, hs_pos])] at hu
      have habs : |t - s| ≤ 4 * s := abs_le.mpr ⟨by linarith only [ht.1, hs_pos], by linarith only [ht.2, hρ_lt4, hs_pos]⟩
      linarith only [hu, habs, ht.1, hs_pos])
  let seg : ℝ → M := fun t => Ψ ((Real.log t : ℂ) + (θ : ℂ) * I)
  have hseg_cont : ContinuousOn seg (Icc ((4 / 5 : ℝ) * s) ρ) :=
    hmg.continuous.comp (fun t ht => by
      have htp : 0 < t := by linarith only [ht.1, hs_pos]
      exact ((Complex.continuous_ofReal.continuousAt.comp (f := Real.log) (Real.continuousAt_log htp.ne')).add
        continuousAt_const).continuousWithinAt) hdom
  have hseg_sub : seg '' Icc ((4 / 5 : ℝ) * s) ρ ⊆
      V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (4 * s) := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨hΨ_V _ (hdom t ht), mem_ball.mpr ?_⟩
    have hsq_t := hdist_sq _ (hdom t ht)
    have hsq_ρ := hdist_sq _ (hdom ρ (right_mem_Icc.mpr hρ_lo))
    have hre_t : ((Real.log t : ℂ) + (θ : ℂ) * I).re = Real.log t := by simp
    have hre_ρ : ((Real.log ρ : ℂ) + (θ : ℂ) * I).re = Real.log ρ := by simp
    rw [hre_t, Real.exp_log (by linarith only [ht.1, hs_pos])] at hsq_t
    rw [hre_ρ, Real.exp_log (by linarith only [hρ_lo, hs_pos])] at hsq_ρ
    have hle := hmono.monotoneOn ht (right_mem_Icc.mpr hρ_lo) ht.2
    have h4 : dist (coordinateToEuclidean (Y (seg ρ))) (coordinateToEuclidean (Y y)) ^ 2 < (4 * s) ^ 2 :=
      sq_lt_sq' (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y (seg ρ))) (y := coordinateToEuclidean (Y y)), hs_pos]) hdist
    have hlt_sq : dist (coordinateToEuclidean (Y (seg t))) (coordinateToEuclidean (Y y)) ^ 2 < (4 * s) ^ 2 := by
      dsimp only [seg] at hsq_t hsq_ρ hle h4 ⊢; linarith only [hsq_t, hsq_ρ, hle, h4]
    change dist (coordinateToEuclidean (Y (seg t))) (coordinateToEuclidean (Y y)) < 4 * s
    nlinarith only [hlt_sq, hs_pos,
      dist_nonneg (x := coordinateToEuclidean (Y (seg t))) (y := coordinateToEuclidean (Y y))]
  have hbase4 : seg ((4 / 5 : ℝ) * s) ∈ thinSlabExtrinsicBallComponent Y V y (4 * s) :=
    connectedComponentIn_mono y (inter_subset_inter_right V
      (preimage_mono (ball_subset_ball (by linarith only [hs_pos])))) (hbase θ hθ)
  have hcomp_eq : connectedComponentIn
      (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (4 * s))
      (seg ((4 / 5 : ℝ) * s)) = thinSlabExtrinsicBallComponent Y V y (4 * s) :=
    (connectedComponentIn_eq hbase4).symm
  have hsub_cc : seg '' Icc ((4 / 5 : ℝ) * s) ρ ⊆ thinSlabExtrinsicBallComponent Y V y (4 * s) := by
    rw [← hcomp_eq]
    exact (isPreconnected_Icc.image seg hseg_cont).subset_connectedComponentIn
      ⟨(4 / 5 : ℝ) * s, left_mem_Icc.mpr hρ_lo, rfl⟩ hseg_sub
  exact hsub_cc ⟨ρ, right_mem_Icc.mpr hρ_lo, rfl⟩

theorem thinSlab_frontier_W_side_in_Core4
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000)
    (hC₂ : 8 ≤ C₂) (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    (B : ThinSlabRegionsBundle d g)
    {q : M}
    (hq : q ∈ frontier (if 0 ≤ B.ds.L_norm ![0, 0, 1] 2 then B.sp.W_low else B.sp.W_high))
    (hlt4 : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < 4 * s) :
    q ∈ thinSlabExtrinsicBallComponent Y V y (4 * s) := by
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hs_out4 : 50 * s < R_loc / (4 * C₂) := by
    linarith only [hs_out, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hR_pos : 0 < R_loc := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)).mp hs_out; nlinarith only [h, hs_pos, hC₂_pos]
  have hR3_lt2 : R_loc / (3 * C₂) < R_loc / (2 * C₂) := by
    have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
    linarith only [hpos, show R_loc / (3 * C₂) = (1 / 3 : ℝ) * (R_loc / C₂) by ring,
      show R_loc / (2 * C₂) = (1 / 2 : ℝ) * (R_loc / C₂) by ring]
  have hlt_out : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < B.base.R_out := by
    linarith only [hlt4, B.base.R_out_mem.1, hs_out4, hs_pos]
  have hN24 : (24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
  have hN2 : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 1)
  have hN3 : ((N - 3 : ℕ) : ℝ) + 1 = ((N - 2 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 2)
  have hN22 : (22 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (show 22 ≤ N - 2 by omega)
  have hN21 : (21 : ℝ) ≤ ((N - 3 : ℕ) : ℝ) := by exact_mod_cast (show 21 ≤ N - 3 by omega)
  have hclCore_sub : closure (thinSlabExtrinsicBallComponent Y V y (2 * s)) ⊆
      thinSlabExtrinsicBallComponent Y V y (4 * s) := by
    have hCore_sub_D : thinSlabExtrinsicBallComponent Y V y (2 * s) ⊆ B.base.D := by
      rw [B.base.D_eq]
      exact connectedComponentIn_mono y (inter_subset_inter_right V
        (preimage_mono (ball_subset_ball (by linarith only [B.base.R_out_mem.1, hs_out4, hs_pos]))))
    have hcl_V : closure (thinSlabExtrinsicBallComponent Y V y (2 * s)) ⊆ V :=
      (closure_mono hCore_sub_D).trans B.base.D_cl_sub_V
    have hcl_le : closure (thinSlabExtrinsicBallComponent Y V y (2 * s)) ⊆
        {p : M | dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y)) ≤ 2 * s} :=
      closure_minimal (fun p hp2 => (mem_ball.mp (connectedComponentIn_subset _ _ hp2).2).le)
        (isClosed_le ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const) continuous_const)
    exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn ⟨hp.memV, mem_ball_self (by positivity)⟩))
      (fun p hpcl => ⟨hcl_V hpcl, mem_ball.mpr (lt_of_le_of_lt (hcl_le hpcl) (by linarith only [hs_pos]))⟩)
  by_cases hcl : q ∈ closure (thinSlabExtrinsicBallComponent Y V y (2 * s))
  · exact hclCore_sub hcl
  -- Since `q ∉ closure Core₂`, `q ∈ frontier (W_side \ closure Core₂) = frontier U_side`.
  have htight := thinSlab_doubleSpiral_tight_height hp hε_pos hε_milli hN hC₂ hscale B.ds
  have htight1 : ∀ z ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
      |B.ds.u_norm z| ≤ (175 / 100 : ℝ) * s + (1 / 1000 : ℝ) * |Real.exp z.re - s| := fun z hz => by
    have hρ_lo : s / 4 < Real.exp z.re := by rw [← Real.exp_log (by positivity : (0 : ℝ) < s / 4)]; exact Real.exp_lt_exp.mpr hz.1
    have hρ_hi : Real.exp z.re < R_loc / (2 * C₂) := by
      rw [← Real.exp_log (by linarith only [hs_out, hs_pos] : (0 : ℝ) < R_loc / (2 * C₂))]; exact Real.exp_lt_exp.mpr hz.2.1
    have h := htight.1 (Real.exp z.re) ⟨hρ_lo, hρ_hi⟩ z.im ⟨hz.2.2.1, hz.2.2.2⟩
    rwa [Real.log_exp, Complex.re_add_im] at h
  have hreg₂_sub_ext : ∀ z ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) B.ds.α₂ (N - 2),
      z ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N := fun z hz => by
    have h1 : R_loc / (4 * C₂) < (7 / 24 : ℝ) * R_loc / C₂ := by
      have hpos : 0 < R_loc / (4 * C₂) := by linarith only [hs_out4, hs_pos]
      linarith only [hpos, show (7 / 24 : ℝ) * R_loc / C₂ = (7 / 6 : ℝ) * (R_loc / (4 * C₂)) by ring]
    exact ⟨(Real.log_lt_log (by positivity) (by linarith only [hs_pos])).trans hz.1,
           hz.2.1.trans (Real.log_lt_log (by linarith only [hs_out4, hs_pos]) h1),
           by rw [B.ds.α₂_eq] at hz; linarith only [hz.2.2.1, Real.pi_pos],
           by rw [B.ds.α₂_eq] at hz; nlinarith only [hz.2.2.2, hN1, hN2, Real.pi_pos]⟩
  have hmg₂_norm : AlmostFlatMultigraph (fun p => Y p - Y y) (surfaceCurvatureScale Y) B.ds.L_norm
      B.ds.Ψ₂ B.ds.u₂_norm (3 * s / 4) (R_loc / (4 * C₂)) B.ds.α₂ (N - 2) (1 / 1000) := by
    rcases B.ds.choice with ⟨hff, hL, _⟩ | ⟨hft, hL, _⟩
    · rw [hL, B.ds.u₂_norm_eq.1 hff]; exact B.ds.mg₂
    · rw [hL, B.ds.u₂_norm_eq.2 hft]; exact almostFlatMultigraph_flip_sign B.ds.mg₂
  have hfr_diff : ∀ {W : Set M}, IsOpen W → q ∈ frontier W →
      q ∈ frontier (W \ closure (thinSlabExtrinsicBallComponent Y V y (2 * s))) := by
    intro W hW hqW
    refine ⟨?_, fun hint => hqW.2 (interior_mono sdiff_subset hint)⟩
    rw [_root_.mem_closure_iff]
    intro O hO hqO
    obtain ⟨p, hpO, hpW⟩ := _root_.mem_closure_iff.mp hqW.1 (O ∩ (closure (thinSlabExtrinsicBallComponent Y V y (2 * s)))ᶜ)
      (hO.inter isClosed_closure.isOpen_compl) ⟨hqO, hcl⟩
    exact ⟨p, hpO.1, hpW, hpO.2⟩
  by_cases hL : 0 ≤ B.ds.L_norm ![0, 0, 1] 2
  · simp only [hL, ↓reduceIte] at hq
    have hqU : q ∈ frontier B.sp.U_low := B.sp.U_low_eq.symm ▸ hfr_diff B.sp.W_low_open hq
    rcases B.sp.frontier_U_low_in_D q hqU hlt_out with (⟨ρ, hρ, rfl⟩ | ⟨ρ, hρ, rfl⟩) | hcl'
    · have ht₁ : g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) :=
        ⟨by nlinarith only [hN24, hN1, Real.pi_pos], by nlinarith only [hN1, Real.pi_pos]⟩
      exact thinSlab_radial_in_B4s hp B.ds.mg_norm hε_pos.le hε_milli (by positivity) (by linarith only [hs_pos])
        (by linarith only [hs_out, hs_pos]) (fun z hz => (connectedComponentIn_subset _ _ (g.mapsTo_comp z hz)).1)
        (fun z hz => thinSlab_dist_sq_g_eq B.ds hz) htight1 B.ds.g_in_B2s hρ.1
        ((hρ.2.trans_lt (B.base.rStar₁_spec _ ht₁).2.1).trans hR3_lt2)
        ⟨by nlinarith only [hN24, hN1, Real.pi_pos], by nlinarith only [hN1, Real.pi_pos]⟩ hlt4
    · have ht₂ : B.ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ) ∈
          Icc (B.ds.α₂ + Real.pi / 2) (B.ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) :=
        ⟨by nlinarith only [hN21, Real.pi_pos], by nlinarith only [hN3, Real.pi_pos]⟩
      exact thinSlab_radial_in_B4s hp hmg₂_norm (by norm_num) le_rfl (by positivity) (by linarith only [hs_pos])
        (by linarith only [hs_out4, hs_pos]) (fun z hz => (connectedComponentIn_subset _ _ (B.ds.mapsTo_comp₂ z hz)).1)
        (fun z hz => thinSlab_dist_sq_Ψ₂_eq B.ds (hreg₂_sub_ext z hz))
        (fun z hz => htight.2 z (hreg₂_sub_ext z hz)) B.ds.Ψ₂_in_B2s hρ.1
        ((hρ.2.trans_lt (B.base.rStar₂_spec _ ht₂).2.1).trans (by linarith only [hs_pos]))
        ⟨by nlinarith only [hN21, Real.pi_pos], by nlinarith only [hN3, Real.pi_pos]⟩ hlt4
    · exact absurd hcl' hcl
  · simp only [hL, ↓reduceIte] at hq
    have hqU : q ∈ frontier B.sp.U_high := B.sp.U_high_eq.symm ▸ hfr_diff B.sp.W_high_open hq
    rcases B.sp.frontier_U_high_in_D q hqU hlt_out with (⟨ρ, hρ, rfl⟩ | ⟨ρ, hρ, rfl⟩) | hcl'
    · have ht₁ : g.α + 2 * Real.pi ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) :=
        ⟨by linarith only [Real.pi_pos], by nlinarith only [hN24, Real.pi_pos]⟩
      exact thinSlab_radial_in_B4s hp B.ds.mg_norm hε_pos.le hε_milli (by positivity) (by linarith only [hs_pos])
        (by linarith only [hs_out, hs_pos]) (fun z hz => (connectedComponentIn_subset _ _ (g.mapsTo_comp z hz)).1)
        (fun z hz => thinSlab_dist_sq_g_eq B.ds hz) htight1 B.ds.g_in_B2s hρ.1
        ((hρ.2.trans_lt (B.base.rStar₁_spec _ ht₁).2.1).trans hR3_lt2)
        ⟨by linarith only [Real.pi_pos], by nlinarith only [hN24, Real.pi_pos]⟩ hlt4
    · have ht₂ : B.ds.α₂ + 2 * Real.pi ∈
          Icc (B.ds.α₂ + Real.pi / 2) (B.ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) :=
        ⟨by linarith only [Real.pi_pos], by nlinarith only [hN22, Real.pi_pos]⟩
      exact thinSlab_radial_in_B4s hp hmg₂_norm (by norm_num) le_rfl (by positivity) (by linarith only [hs_pos])
        (by linarith only [hs_out4, hs_pos]) (fun z hz => (connectedComponentIn_subset _ _ (B.ds.mapsTo_comp₂ z hz)).1)
        (fun z hz => thinSlab_dist_sq_Ψ₂_eq B.ds (hreg₂_sub_ext z hz))
        (fun z hz => htight.2 z (hreg₂_sub_ext z hz)) B.ds.Ψ₂_in_B2s hρ.1
        ((hρ.2.trans_lt (B.base.rStar₂_spec _ ht₂).2.1).trans (by linarith only [hs_pos]))
        ⟨by linarith only [Real.pi_pos], by nlinarith only [hN22, Real.pi_pos]⟩ hlt4
    · exact absurd hcl' hcl

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_SigmaMinus_height_le_3s
#print axioms TwoAxisHelicoid.thinSlab_opposite_height_ge_3s
#print axioms TwoAxisHelicoid.thinSlab_U_low_U_high_disj_gt3s
#print axioms TwoAxisHelicoid.thinSlab_Ψ₂_lower_g_companion
#print axioms TwoAxisHelicoid.thinSlab_frontier_W_side_in_Core4
