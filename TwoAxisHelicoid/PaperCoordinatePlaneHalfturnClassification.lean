import TwoAxisHelicoid.TwoAxisBranch2HalfspaceRigidity

/-! The local coordinate classification from the A2 symmetry argument, with its direct local dependencies. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper.CoordinateClassification
open TwoAxisHelicoid
open Complex Set Function Metric Filter Topology InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

private def e2_9l : E3 := coordinateToEuclidean ![0, 1, 0]

private lemma coord_ofLp_9l (v : Fin 3 → ℝ) (j : Fin 3) :
    (coordinateToEuclidean v).ofLp j = v j := rfl

private lemma inner_e1_9l (y : E3) : ⟪y, e1⟫ = y 0 := by
  rw [inner_eq_dot]; simp [e1, dotProduct, Fin.sum_univ_three]

private lemma e1_norm_9l : ‖e1‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq, inner_eq_dot]; simp [e1, dotProduct, Fin.sum_univ_three]

private lemma neg_e1_norm_9l : ‖-e1‖ = 1 := by rw [norm_neg]; exact e1_norm_9l

private lemma two_intersecting_flat_planes_collinear_9l
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) {n₁ n₂ : E3}
    (h1 : IsFlatBlowdownPlane A n₁ 0) (h2 : IsFlatBlowdownPlane A n₂ 0)
    (hiso : S ⊆ {(0 : E3)}) :
    n₁ = n₂ ∨ n₁ = -n₂ := by
  by_contra hnot
  push Not at hnot
  have hn1 : ‖n₁‖ = 1 := h1.1
  have hn2 : ‖n₂‖ = 1 := h2.1
  let α : ℝ := ⟪n₁, n₂⟫
  have hα_lt : α ^ 2 < 1 := by
    have hcs := abs_real_inner_le_norm n₁ n₂
    rw [hn1, hn2, mul_one] at hcs
    have hle : α ^ 2 ≤ 1 := by nlinarith [abs_le.mp hcs]
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have hα' : ⟪n₂, n₁⟫ = α := real_inner_comm n₁ n₂
      rcases sq_eq_one_iff.mp heq with hpos | hneg
      · have h0 : ‖n₁ - n₂‖ ^ 2 = 0 := by
          rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn1, hn2, hα']
          change 1 ^ 2 - α - (α - 1 ^ 2) = 0; linarith
        exact hnot.1 (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0)))
      · have h0 : ‖n₁ + n₂‖ ^ 2 = 0 := by
          rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn1, hn2, hα']
          change 1 ^ 2 + α + (α + 1 ^ 2) = 0; linarith
        exact hnot.2 (eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp h0)))
  -- Construct a nonzero point `z` in `{⟪z, n₁⟫ = 0} ∩ {⟪z, n₂⟫ = 0}` using the cross product `n₁ × n₂`.
  let z : E3 := coordinateToEuclidean
    ![n₁.ofLp 1 * n₂.ofLp 2 - n₁.ofLp 2 * n₂.ofLp 1,
      n₁.ofLp 2 * n₂.ofLp 0 - n₁.ofLp 0 * n₂.ofLp 2,
      n₁.ofLp 0 * n₂.ofLp 1 - n₁.ofLp 1 * n₂.ofLp 0]
  have hn1_sq : n₁.ofLp 0 * n₁.ofLp 0 + n₁.ofLp 1 * n₁.ofLp 1 + n₁.ofLp 2 * n₁.ofLp 2 = 1 := by
    have h : ⟪n₁, n₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn1, one_pow]
    rw [inner_eq_dot, dotProduct, Fin.sum_univ_three] at h; exact h
  have hn2_sq : n₂.ofLp 0 * n₂.ofLp 0 + n₂.ofLp 1 * n₂.ofLp 1 + n₂.ofLp 2 * n₂.ofLp 2 = 1 := by
    have h : ⟪n₂, n₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn2, one_pow]
    rw [inner_eq_dot, dotProduct, Fin.sum_univ_three] at h; exact h
  have hz_norm_sq : ‖z‖ ^ 2 = 1 - α ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_dot, dotProduct, Fin.sum_univ_three]
    simp only [z, coord_ofLp_9l, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hlag :
        (n₁.ofLp 1 * n₂.ofLp 2 - n₁.ofLp 2 * n₂.ofLp 1) * (n₁.ofLp 1 * n₂.ofLp 2 - n₁.ofLp 2 * n₂.ofLp 1) +
        (n₁.ofLp 2 * n₂.ofLp 0 - n₁.ofLp 0 * n₂.ofLp 2) * (n₁.ofLp 2 * n₂.ofLp 0 - n₁.ofLp 0 * n₂.ofLp 2) +
        (n₁.ofLp 0 * n₂.ofLp 1 - n₁.ofLp 1 * n₂.ofLp 0) * (n₁.ofLp 0 * n₂.ofLp 1 - n₁.ofLp 1 * n₂.ofLp 0) =
        (n₁.ofLp 0 * n₁.ofLp 0 + n₁.ofLp 1 * n₁.ofLp 1 + n₁.ofLp 2 * n₁.ofLp 2) *
          (n₂.ofLp 0 * n₂.ofLp 0 + n₂.ofLp 1 * n₂.ofLp 1 + n₂.ofLp 2 * n₂.ofLp 2) -
        (n₁.ofLp 0 * n₂.ofLp 0 + n₁.ofLp 1 * n₂.ofLp 1 + n₁.ofLp 2 * n₂.ofLp 2) ^ 2 := by ring
    have hα_def : n₁.ofLp 0 * n₂.ofLp 0 + n₁.ofLp 1 * n₂.ofLp 1 + n₁.ofLp 2 * n₂.ofLp 2 = α := by
      have h : ⟪n₁, n₂⟫ = α := rfl
      rw [inner_eq_dot, dotProduct, Fin.sum_univ_three] at h; exact h
    rw [hlag, hn1_sq, hn2_sq, hα_def]; ring
  have hz_ne0 : z ≠ 0 := fun h0 => by rw [h0, norm_zero, zero_pow two_ne_zero] at hz_norm_sq; linarith
  have hz_notS : z ∉ S := fun hzS => hz_ne0 (hiso hzS)
  have hz_n1 : ⟪z, n₁⟫ = 0 := by
    rw [inner_eq_dot, dotProduct, Fin.sum_univ_three]
    simp only [z, coord_ofLp_9l, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hz_n2 : ⟪z, n₂⟫ = 0 := by
    rw [inner_eq_dot, dotProduct, Fin.sum_univ_three]
    simp only [z, coord_ofLp_9l, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hz_reg : z ∈ L \ S := ⟨h1.2.1 hz_n1, hz_notS⟩
  have horth1 : ∀ v ∈ A.tangentPlane z, ⟪coordinateToEuclidean v, n₁⟫ = 0 :=
    h1.2.2.2 z hz_reg hz_n1 z (A.mem_leaf_self z)
  have horth2 : ∀ v ∈ A.tangentPlane z, ⟪coordinateToEuclidean v, n₂⟫ = 0 :=
    h2.2.2.2 z hz_reg hz_n2 z (A.mem_leaf_self z)
  -- `A.tangentPlane z` is 2-dimensional, so any two unit vectors orthogonal to it are collinear!
  let P := A.patches z hz_reg
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4096) := mem_ball_self (by norm_num)
  have hD_inj : Injective (fderiv ℝ P.position 0) := P.regular 0 h0b
  let u₁ : E3 := coordinateToEuclidean (fderiv ℝ P.position 0 1)
  let u₂ : E3 := coordinateToEuclidean (fderiv ℝ P.position 0 I)
  have hu₁_ne : u₁ ≠ 0 := fun h0 => one_ne_zero (hD_inj
    ((surfaceCartesianEquiv.symm.injective (h0.trans (map_zero _).symm)).trans (map_zero _).symm))
  have hu₁_pos : 0 < ‖u₁‖ := norm_pos_iff.mpr hu₁_ne
  let v₁ : E3 := ‖u₁‖⁻¹ • u₁
  have hv₁_norm : ‖v₁‖ = 1 := by
    dsimp only [v₁]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu₁_pos), inv_mul_cancel₀ hu₁_pos.ne']
  have hv₁_in1 : ⟪v₁, n₁⟫ = 0 := by
    dsimp only [v₁]; rw [real_inner_smul_left, horth1 _ (by
      rw [← A.tangentPlane_eq_of_patch hz_reg P h0b P.center]; exact ⟨1, rfl⟩), mul_zero]
  have hv₁_in2 : ⟪v₁, n₂⟫ = 0 := by
    dsimp only [v₁]; rw [real_inner_smul_left, horth2 _ (by
      rw [← A.tangentPlane_eq_of_patch hz_reg P h0b P.center]; exact ⟨1, rfl⟩), mul_zero]
  let w₂ : E3 := u₂ - ⟪u₂, v₁⟫ • v₁
  have hw₂_ne : w₂ ≠ 0 := by
    intro h0
    have heq : u₂ = (⟪u₂, v₁⟫ * ‖u₁‖⁻¹) • u₁ := by
      calc u₂ = ⟪u₂, v₁⟫ • (‖u₁‖⁻¹ • u₁) := sub_eq_zero.mp h0
        _ = (⟪u₂, v₁⟫ * ‖u₁‖⁻¹) • u₁ := smul_smul _ _ _
    let c : ℝ := ⟪u₂, v₁⟫ * ‖u₁‖⁻¹
    have hLc : fderiv ℝ P.position 0 (I - (c : ℝ) • (1 : ℂ)) = 0 := by
      rw [map_sub, map_smul]; apply surfaceCartesianEquiv.symm.injective
      rw [map_sub, map_smul, map_zero]; exact sub_eq_zero.mpr heq
    have hI0 : I - (c : ℝ) • (1 : ℂ) = 0 := hD_inj (hLc.trans (map_zero _).symm)
    have him := congrArg Complex.im hI0
    rw [Complex.sub_im, Complex.I_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_im] at him
    norm_num at him
  have hw₂_pos : 0 < ‖w₂‖ := norm_pos_iff.mpr hw₂_ne
  let v₂ : E3 := ‖w₂‖⁻¹ • w₂
  have hv₂_norm : ‖v₂‖ = 1 := by
    dsimp only [v₂]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw₂_pos), inv_mul_cancel₀ hw₂_pos.ne']
  have hv₂_v1 : ⟪v₂, v₁⟫ = 0 := by
    dsimp only [v₂, w₂]
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hv₁_norm, one_pow, mul_one, sub_self, mul_zero]
  have hv₂_in1 : ⟪v₂, n₁⟫ = 0 := by
    dsimp only [v₂, w₂]
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left,
      horth1 _ (by rw [← A.tangentPlane_eq_of_patch hz_reg P h0b P.center]; exact ⟨I, rfl⟩),
      hv₁_in1, mul_zero, sub_self, mul_zero]
  have hv₂_in2 : ⟪v₂, n₂⟫ = 0 := by
    dsimp only [v₂, w₂]
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left,
      horth2 _ (by rw [← A.tangentPlane_eq_of_patch hz_reg P h0b P.center]; exact ⟨I, rfl⟩),
      hv₁_in2, mul_zero, sub_self, mul_zero]
  -- Wait: `n₁ ⊥ v₁, v₂` and `n₂ ⊥ v₁, v₂` forces `⟪n₁, n₂⟫^2 = 1`, contradicting `hα_lt`!
  -- Using the exact 3D Cauchy-Binet identity with `cvec = v₁ × v₂`:
  let cvec : E3 := coordinateToEuclidean
    ![v₁.ofLp 1 * v₂.ofLp 2 - v₁.ofLp 2 * v₂.ofLp 1,
      v₁.ofLp 2 * v₂.ofLp 0 - v₁.ofLp 0 * v₂.ofLp 2,
      v₁.ofLp 0 * v₂.ofLp 1 - v₁.ofLp 1 * v₂.ofLp 0]
  have hv1_sq : v₁.ofLp 0 * v₁.ofLp 0 + v₁.ofLp 1 * v₁.ofLp 1 + v₁.ofLp 2 * v₁.ofLp 2 = 1 := by
    have h : ⟪v₁, v₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv₁_norm, one_pow]
    rw [inner_eq_dot, dotProduct, Fin.sum_univ_three] at h; exact h
  have hv2_sq : v₂.ofLp 0 * v₂.ofLp 0 + v₂.ofLp 1 * v₂.ofLp 1 + v₂.ofLp 2 * v₂.ofLp 2 = 1 := by
    have h : ⟪v₂, v₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv₂_norm, one_pow]
    rw [inner_eq_dot, dotProduct, Fin.sum_univ_three] at h; exact h
  have hv12_d : v₂.ofLp 0 * v₁.ofLp 0 + v₂.ofLp 1 * v₁.ofLp 1 + v₂.ofLp 2 * v₁.ofLp 2 = 0 := by
    rw [inner_eq_dot, dotProduct, Fin.sum_univ_three] at hv₂_v1; exact hv₂_v1
  have hc_norm : ‖cvec‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq, inner_eq_dot, dotProduct, Fin.sum_univ_three]
    simp only [cvec, coord_ofLp_9l, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hlag :
        (v₁.ofLp 1 * v₂.ofLp 2 - v₁.ofLp 2 * v₂.ofLp 1) * (v₁.ofLp 1 * v₂.ofLp 2 - v₁.ofLp 2 * v₂.ofLp 1) +
        (v₁.ofLp 2 * v₂.ofLp 0 - v₁.ofLp 0 * v₂.ofLp 2) * (v₁.ofLp 2 * v₂.ofLp 0 - v₁.ofLp 0 * v₂.ofLp 2) +
        (v₁.ofLp 0 * v₂.ofLp 1 - v₁.ofLp 1 * v₂.ofLp 0) * (v₁.ofLp 0 * v₂.ofLp 1 - v₁.ofLp 1 * v₂.ofLp 0) =
        (v₁.ofLp 0 * v₁.ofLp 0 + v₁.ofLp 1 * v₁.ofLp 1 + v₁.ofLp 2 * v₁.ofLp 2) *
          (v₂.ofLp 0 * v₂.ofLp 0 + v₂.ofLp 1 * v₂.ofLp 1 + v₂.ofLp 2 * v₂.ofLp 2) -
        (v₂.ofLp 0 * v₁.ofLp 0 + v₂.ofLp 1 * v₁.ofLp 1 + v₂.ofLp 2 * v₁.ofLp 2) ^ 2 := by ring
    rw [hlag, hv1_sq, hv2_sq, hv12_d]; norm_num
  have hcol_c : ∀ w : E3, ‖w‖ = 1 → ⟪v₁, w⟫ = 0 → ⟪v₂, w⟫ = 0 → w = cvec ∨ w = -cvec := by
    intro w hw hw1 hw2
    have hw_sq : w.ofLp 0 * w.ofLp 0 + w.ofLp 1 * w.ofLp 1 + w.ofLp 2 * w.ofLp 2 = 1 := by
      have h : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
      rw [inner_eq_dot, dotProduct, Fin.sum_univ_three] at h; exact h
    have hw1_d : v₁.ofLp 0 * w.ofLp 0 + v₁.ofLp 1 * w.ofLp 1 + v₁.ofLp 2 * w.ofLp 2 = 0 := by
      rw [inner_eq_dot, dotProduct, Fin.sum_univ_three] at hw1; exact hw1
    have hw2_d : v₂.ofLp 0 * w.ofLp 0 + v₂.ofLp 1 * w.ofLp 1 + v₂.ofLp 2 * w.ofLp 2 = 0 := by
      rw [inner_eq_dot, dotProduct, Fin.sum_univ_three] at hw2; exact hw2
    have hsq : ⟪w, cvec⟫ ^ 2 = 1 := by
      rw [inner_eq_dot, dotProduct, Fin.sum_univ_three]
      simp only [cvec, coord_ofLp_9l, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hcb :
          (w.ofLp 0 * (v₁.ofLp 1 * v₂.ofLp 2 - v₁.ofLp 2 * v₂.ofLp 1) +
            w.ofLp 1 * (v₁.ofLp 2 * v₂.ofLp 0 - v₁.ofLp 0 * v₂.ofLp 2) +
            w.ofLp 2 * (v₁.ofLp 0 * v₂.ofLp 1 - v₁.ofLp 1 * v₂.ofLp 0)) ^ 2 +
          (v₁.ofLp 0 * w.ofLp 0 + v₁.ofLp 1 * w.ofLp 1 + v₁.ofLp 2 * w.ofLp 2) ^ 2 *
            (v₂.ofLp 0 * v₂.ofLp 0 + v₂.ofLp 1 * v₂.ofLp 1 + v₂.ofLp 2 * v₂.ofLp 2) +
          (v₂.ofLp 0 * w.ofLp 0 + v₂.ofLp 1 * w.ofLp 1 + v₂.ofLp 2 * w.ofLp 2) ^ 2 *
            (v₁.ofLp 0 * v₁.ofLp 0 + v₁.ofLp 1 * v₁.ofLp 1 + v₁.ofLp 2 * v₁.ofLp 2) -
          2 * (v₁.ofLp 0 * w.ofLp 0 + v₁.ofLp 1 * w.ofLp 1 + v₁.ofLp 2 * w.ofLp 2) *
            (v₂.ofLp 0 * w.ofLp 0 + v₂.ofLp 1 * w.ofLp 1 + v₂.ofLp 2 * w.ofLp 2) *
            (v₂.ofLp 0 * v₁.ofLp 0 + v₂.ofLp 1 * v₁.ofLp 1 + v₂.ofLp 2 * v₁.ofLp 2) =
          (w.ofLp 0 * w.ofLp 0 + w.ofLp 1 * w.ofLp 1 + w.ofLp 2 * w.ofLp 2) *
            ((v₁.ofLp 0 * v₁.ofLp 0 + v₁.ofLp 1 * v₁.ofLp 1 + v₁.ofLp 2 * v₁.ofLp 2) *
              (v₂.ofLp 0 * v₂.ofLp 0 + v₂.ofLp 1 * v₂.ofLp 1 + v₂.ofLp 2 * v₂.ofLp 2) -
            (v₂.ofLp 0 * v₁.ofLp 0 + v₂.ofLp 1 * v₁.ofLp 1 + v₂.ofLp 2 * v₁.ofLp 2) ^ 2) := by ring
      rw [hw1_d, hw2_d, hv1_sq, hv2_sq, hv12_d, hw_sq] at hcb
      linarith
    rcases sq_eq_one_iff.mp hsq with hpos | hneg
    · left
      have hpos' : ⟪cvec, w⟫ = 1 := by rw [real_inner_comm]; exact hpos
      apply sub_eq_zero.mp; apply norm_eq_zero.mp; apply (sq_eq_sq₀ (norm_nonneg _) le_rfl).mp
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hw, hc_norm, hpos, hpos']
      norm_num
    · right
      have hneg' : ⟪cvec, w⟫ = -1 := by rw [real_inner_comm]; exact hneg
      apply eq_neg_of_add_eq_zero_left; apply norm_eq_zero.mp; apply (sq_eq_sq₀ (norm_nonneg _) le_rfl).mp
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hw, hc_norm, hneg, hneg']
      norm_num
  rcases hcol_c n₁ hn1 hv₁_in1 hv₂_in1 with h1c | h1c <;>
    rcases hcol_c n₂ hn2 hv₁_in2 hv₂_in2 with h2c | h2c
  · exact hnot.1 (h1c.trans h2c.symm)
  · exact hnot.2 (by rw [h1c, h2c, neg_neg])
  · exact hnot.2 (by rw [h1c, h2c])
  · exact hnot.1 (h1c.trans h2c.symm)

/-- **Theorem 1a**: `R₁` (`halfTurnX_E3`) transports any flat blowdown plane. -/
theorem flat_plane_halfTurnX_transport (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {n₀ : E3} {c : ℝ} (hflat : IsFlatBlowdownPlane A n₀ c) :
    IsFlatBlowdownPlane A (halfTurnX_E3 n₀) c := by
  obtain ⟨_, _, hLX, hLZ, _, hSX, hSZ, _⟩ :=
    paper_two_axis_blowdown_symmetry s horizontal vertical a A.positive blowup regular hits outside
  obtain ⟨htX, _, hlX, _⟩ :=
    two_axis_blowdown_halfTurn_equivariance s horizontal vertical A hLX hLZ hSX hSZ
  have hRX_sym (u v : E3) : ⟪halfTurnX_E3 u, v⟫ = ⟪u, halfTurnX_E3 v⟫ := by
    have := halfTurnX_E3.inner_map_map u (halfTurnX_E3 v)
    rwa [halfTurnX_E3_involutive v] at this
  refine ⟨by rw [halfTurnX_E3.norm_map]; exact hflat.1, ?_, ?_, ?_⟩
  · intro y hy
    rw [← hLX y]
    exact hflat.2.1 (by change ⟪halfTurnX_E3 y, n₀⟫ = c; rw [hRX_sym]; exact hy)
  · obtain ⟨y₀, hy₀, hy₀P⟩ := hflat.2.2.1
    exact ⟨halfTurnX_E3 y₀, ⟨(hLX y₀).mpr hy₀.1, mt (hSX y₀).mp hy₀.2⟩,
      by rw [halfTurnX_E3.inner_map_map]; exact hy₀P⟩
  · intro y hy hyP z hz v hv
    have hRy : halfTurnX_E3 y ∈ L \ S := ⟨(hLX y).mpr hy.1, mt (hSX y).mp hy.2⟩
    have hRyP : ⟪halfTurnX_E3 y, n₀⟫ = c := by rw [hRX_sym]; exact hyP
    have hRz : halfTurnX_E3 z ∈ A.leaf (halfTurnX_E3 y) := by rw [← hlX y]; exact ⟨z, hz, rfl⟩
    have hz_reg : z ∈ L \ S := A.leaf_subset_regular hy hz
    have hRv : halfTurnX_linEquiv v ∈ A.tangentPlane (halfTurnX_E3 z) := by
      rw [htX z hz_reg]; exact ⟨v, hv, rfl⟩
    have h0 := hflat.2.2.2 _ hRy hRyP _ hRz _ hRv
    change ⟪coordinateToEuclidean (halfTurnX v), n₀⟫ = 0 at h0
    rwa [← halfTurnX_E3_coord, hRX_sym] at h0

/-- **Theorem 1b**: `R₃` (`halfTurnZ_E3`) transports any flat blowdown plane. -/
theorem flat_plane_halfTurnZ_transport (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {n₀ : E3} {c : ℝ} (hflat : IsFlatBlowdownPlane A n₀ c) :
    IsFlatBlowdownPlane A (halfTurnZ_E3 n₀) c := by
  obtain ⟨_, _, hLX, hLZ, _, hSX, hSZ, _⟩ :=
    paper_two_axis_blowdown_symmetry s horizontal vertical a A.positive blowup regular hits outside
  obtain ⟨_, htZ, _, hlZ⟩ :=
    two_axis_blowdown_halfTurn_equivariance s horizontal vertical A hLX hLZ hSX hSZ
  have hRZ_sym (u v : E3) : ⟪halfTurnZ_E3 u, v⟫ = ⟪u, halfTurnZ_E3 v⟫ := by
    have := halfTurnZ_E3.inner_map_map u (halfTurnZ_E3 v)
    rwa [halfTurnZ_E3_involutive v] at this
  refine ⟨by rw [halfTurnZ_E3.norm_map]; exact hflat.1, ?_, ?_, ?_⟩
  · intro y hy
    rw [← hLZ y]
    exact hflat.2.1 (by change ⟪halfTurnZ_E3 y, n₀⟫ = c; rw [hRZ_sym]; exact hy)
  · obtain ⟨y₀, hy₀, hy₀P⟩ := hflat.2.2.1
    exact ⟨halfTurnZ_E3 y₀, ⟨(hLZ y₀).mpr hy₀.1, mt (hSZ y₀).mp hy₀.2⟩,
      by rw [halfTurnZ_E3.inner_map_map]; exact hy₀P⟩
  · intro y hy hyP z hz v hv
    have hRy : halfTurnZ_E3 y ∈ L \ S := ⟨(hLZ y).mpr hy.1, mt (hSZ y).mp hy.2⟩
    have hRyP : ⟪halfTurnZ_E3 y, n₀⟫ = c := by rw [hRZ_sym]; exact hyP
    have hRz : halfTurnZ_E3 z ∈ A.leaf (halfTurnZ_E3 y) := by rw [← hlZ y]; exact ⟨z, hz, rfl⟩
    have hz_reg : z ∈ L \ S := A.leaf_subset_regular hy hz
    have hRv : halfTurnZ_linEquiv v ∈ A.tangentPlane (halfTurnZ_E3 z) := by
      rw [htZ z hz_reg]; exact ⟨v, hv, rfl⟩
    have h0 := hflat.2.2.2 _ hRy hRyP _ hRz _ hRv
    change ⟪coordinateToEuclidean (halfTurnZ v), n₀⟫ = 0 at h0
    rwa [← halfTurnZ_E3_coord, hRZ_sym] at h0

/-- **Theorem 2**: In an isolated-origin blowdown (`S ⊆ {0}`), ANY flat blowdown plane through `0`
must be one of the three coordinate planes `{x₁ = 0}`, `{x₂ = 0}`, or `{x₃ = 0}`! -/
theorem isolated_origin_flat_plane_is_coordinate_plane (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (hiso : S ⊆ {(0 : E3)})
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {n₀ : E3} (hflat0 : IsFlatBlowdownPlane A n₀ 0) :
    IsFlatBlowdownPlane A e1 0 ∨ IsFlatBlowdownPlane A e2_9l 0 ∨ IsFlatBlowdownPlane A e3 0 := by
  have hflatX := flat_plane_halfTurnX_transport s horizontal vertical A blowup regular hits outside hflat0
  have hflatZ := flat_plane_halfTurnZ_transport s horizontal vertical A blowup regular hits outside hflat0
  have hcolX := two_intersecting_flat_planes_collinear_9l A hflatX hflat0 hiso
  have hcolZ := two_intersecting_flat_planes_collinear_9l A hflatZ hflat0 hiso
  have hsq : n₀ 0 ^ 2 + n₀ 1 ^ 2 + n₀ 2 ^ 2 = 1 := by
    have h : ⟪n₀, n₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hflat0.1, one_pow]
    rw [inner_eq_dot, dotProduct, Fin.sum_univ_three] at h
    nlinarith
  have hX_coords : (n₀ 1 = 0 ∧ n₀ 2 = 0) ∨ n₀ 0 = 0 := by
    rcases hcolX with hpos | hneg
    · left
      have h1 := congrArg (fun v : E3 => v 1) hpos
      have h2 := congrArg (fun v : E3 => v 2) hpos
      change -n₀ 1 = n₀ 1 at h1; change -n₀ 2 = n₀ 2 at h2
      exact ⟨by linarith, by linarith⟩
    · right
      have h0 := congrArg (fun v : E3 => v 0) hneg
      change n₀ 0 = -n₀ 0 at h0; linarith
  have hZ_coords : (n₀ 0 = 0 ∧ n₀ 1 = 0) ∨ n₀ 2 = 0 := by
    rcases hcolZ with hpos | hneg
    · left
      have h0 := congrArg (fun v : E3 => v 0) hpos
      have h1 := congrArg (fun v : E3 => v 1) hpos
      change -n₀ 0 = n₀ 0 at h0; change -n₀ 1 = n₀ 1 at h1
      exact ⟨by linarith, by linarith⟩
    · right
      have h2 := congrArg (fun v : E3 => v 2) hneg
      change n₀ 2 = -n₀ 2 at h2; linarith
  rcases hX_coords with ⟨h1, h2⟩ | h0
  · left
    have h0sq : n₀ 0 ^ 2 = 1 := by nlinarith
    rcases sq_eq_one_iff.mp h0sq with h0p | h0m
    · have heq : n₀ = e1 := by apply PiLp.ext; intro j; fin_cases j <;> simp [e1, h0p, h1, h2]
      rwa [heq] at hflat0
    · have heq : n₀ = -e1 := by apply PiLp.ext; intro j; fin_cases j <;> simp [e1, h0m, h1, h2]
      rw [heq] at hflat0
      have hfn := flat_plane_neg_normal A hflat0
      rwa [neg_neg, neg_zero] at hfn
  · rcases hZ_coords with ⟨_, h1⟩ | h2
    · right; right
      have h2sq : n₀ 2 ^ 2 = 1 := by nlinarith
      rcases sq_eq_one_iff.mp h2sq with h2p | h2m
      · have heq : n₀ = e3 := by apply PiLp.ext; intro j; fin_cases j <;> simp [e3, h0, h1, h2p]
        rwa [heq] at hflat0
      · have heq : n₀ = -e3 := by apply PiLp.ext; intro j; fin_cases j <;> simp [e3, h0, h1, h2m]
        rw [heq] at hflat0
        have hfn := flat_plane_neg_normal A hflat0
        rwa [neg_neg, neg_zero] at hfn
    · right; left
      have h1sq : n₀ 1 ^ 2 = 1 := by nlinarith
      rcases sq_eq_one_iff.mp h1sq with h1p | h1m
      · have heq : n₀ = e2_9l := by apply PiLp.ext; intro j; fin_cases j <;> simp [e2_9l, h0, h1p, h2]
        rwa [heq] at hflat0
      · have heq : n₀ = -e2_9l := by apply PiLp.ext; intro j; fin_cases j <;> simp [e2_9l, h0, h1m, h2]
        rw [heq] at hflat0
        have hfn := flat_plane_neg_normal A hflat0
        rwa [neg_neg, neg_zero] at hfn

end TwoAxisHelicoid.Paper.CoordinateClassification
#print axioms TwoAxisHelicoid.Paper.CoordinateClassification.isolated_origin_flat_plane_is_coordinate_plane
