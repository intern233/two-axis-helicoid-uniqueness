import TwoAxisHelicoid.TwoAxisHalfspaceLamination
import TwoAxisHelicoid.TwoAxisSlabExteriorAndFlatClosure
import TwoAxisHelicoid.PaperSingleSheetIsolatedRegularPlaque
import TwoAxisHelicoid.PaperSingleLeafNoCompactHeightComponent
import TwoAxisHelicoid.PaperAffineHalfspaceDoubleLeafPlane

/-!
# Track A2-9g: Strip-Regular Hoffman–Meeks, Single-Sheet Closedness, and Flipped-Catenoid Barrier

Pure-axiom, zero-`TraceData` halfspace exclusion toolkit for Branch 2 of unconditional `Theorem12`:
1. **`closed_strip_regular_halfspace_contains_plane`** &
   **`closed_strip_regular_upper_halfspace_contains_plane`**:
   strengthening of Module 9b (`TwoAxisHalfspaceLamination`) requiring `F ⊆ L \ S` ONLY inside a
   thin strip `{y | ⟪y, n₀⟫ < c₀ + δ}` (resp. `{y | c₀ - δ < ⟪y, n₀⟫}`) near the extremal height,
   allowing arbitrary singular points on the far boundary!
2. **`single_sheet_leaf_closed_in_regular_open_set`**:
   if an open set `U ⊆ E3` avoids `S` and every `y ∈ L ∩ U` is single-sheeted
   (`¬HasDoubleNormalSheets`), then every blowdown leaf `A.leaf x` (`x ∈ L ∩ U`) is closed in `U`
   (`closure (A.leaf x) ∩ U = A.leaf x ∩ U`).
3. **`flipped_half_catenoid_excludes_exterior_slab`**:
   if a regular leaf `Λ = A.leaf x` lies in `{y | c₁ < y 2}`, is closed in `{y | c₁ < y 2}`,
   avoids `{y | y 2 = c₁ ∧ R₀ ≤ √(y 0 ^ 2 + y 1 ^ 2)}` in its closure, and avoids the compact
   cylinder `{y | y 0 ^ 2 + y 1 ^ 2 = R₀ ^ 2 ∧ c₁ ≤ y 2 ≤ c₁ + δ}` in its closure, then
   `Λ ∩ {y | c₁ < y 2 < c₁ + δ / 2} ⊆ {y | y 0 ^ 2 + y 1 ^ 2 < R₀ ^ 2}`!
4. **`upper_halfspace_axis_leaf_accumulates_on_boundary_plane`**:
   in a halfspace `{y | c₁ < y 2}` (`c₁ ≥ 0`) above a horizontal flat blowdown plane
   `IsFlatBlowdownPlane A e₃ c₁` with `S ∩ {y | c₁ < y 2} = ∅` and no horizontal flat blowdown
   planes above `c₁`, every point in `L ∩ {y | c₁ < y 2}` is single-sheeted and the vertical-axis
   leaf `Λ_axis := A.leaf ![0, 0, c₁ + 1]` MUST accumulate on `{y | y 2 = c₁} \ {![0, 0, c₁]}`!
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper
open TwoAxisHelicoid
open Complex Set Function Metric Filter Topology Module InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "E3" => SurfaceEuclideanSpace

private lemma inner_eq_dot_9g (x y : E3) : ⟪x, y⟫ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma norm_sq_eq_dot_9g (x : E3) : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_dot_9g]

private lemma e3_norm_9g : ‖e3‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [e3, norm_coord_sq]; norm_num

private lemma inner_e3_9g (y : E3) : ⟪y, e3⟫ = y 2 := by
  rw [inner_eq_dot_9g]; simp [e3, dotProduct, Fin.sum_univ_three]

private lemma cosh_gt_quarter_sq_9g {u : ℝ} (hu : 0 ≤ u) : u ^ 2 / 4 < Real.cosh u := by
  have h1 : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
    have hsum := Real.sum_le_exp_of_nonneg hu 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have h2 : 0 < Real.exp (-u) := Real.exp_pos (-u)
  rw [Real.cosh_eq]
  linarith

private lemma exists_angle_in_Icc_two_pi_9g (a b : ℝ) (_hpos : 0 < a ^ 2 + b ^ 2) :
    ∃ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      Real.sqrt (a ^ 2 + b ^ 2) * Real.cos θ = a ∧
      Real.sqrt (a ^ 2 + b ^ 2) * Real.sin θ = b := by
  let z : ℂ := ⟨a, b⟩
  have hnorm : ‖z‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [z, sq]
  let θ₀ : ℝ := Complex.arg z
  let θ : ℝ := if 0 ≤ θ₀ then θ₀ else θ₀ + 2 * Real.pi
  have hθ_mem : θ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
    dsimp only [θ]
    split_ifs with h
    · exact ⟨h, (Complex.arg_le_pi z).trans (by linarith [Real.pi_pos])⟩
    · have hgt := Complex.neg_pi_lt_arg z
      have hlt : θ₀ < 0 := not_le.mp h
      exact ⟨by linarith, by linarith⟩
  have hcos : Real.cos θ = Real.cos θ₀ := by
    dsimp only [θ]; split_ifs
    · rfl
    · exact Real.cos_add_two_pi θ₀
  have hsin : Real.sin θ = Real.sin θ₀ := by
    dsimp only [θ]; split_ifs
    · rfl
    · exact Real.sin_add_two_pi θ₀
  refine ⟨θ, hθ_mem, ?_, ?_⟩
  · rw [hcos, ← hnorm]; exact Complex.norm_mul_cos_arg z
  · rw [hsin, ← hnorm]; exact Complex.norm_mul_sin_arg z

private lemma standardCatenoid_periodic_im_9g (z : ℂ) (k : ℤ) :
    standardCatenoid (z + ((k : ℝ) * (2 * Real.pi) : ℂ) * I) = standardCatenoid z := by
  rw [standardCatenoid_coordinates, standardCatenoid_coordinates]
  have hre : (z + ((k : ℝ) * (2 * Real.pi) : ℂ) * I).re = z.re := by simp
  have him : (z + ((k : ℝ) * (2 * Real.pi) : ℂ) * I).im = z.im + (k : ℝ) * (2 * Real.pi) := by simp
  rw [hre, him, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-! ### Part 1: Strip-Regular Hoffman–Meeks Halfspace Theorem -/

set_option maxHeartbeats 1200000 in
/-- **Strip-Regular Hoffman–Meeks Halfspace Theorem**:
if `F ⊆ L` is nonempty, closed, contained in `{y | c₀ ≤ ⟪y, n₀⟫}`, leaf-saturated at its regular
points (`∀ y ∈ F ∩ (L \ S), A.leaf y ⊆ F`), and completely avoids `S` inside a strip
`{y | ⟪y, n₀⟫ < h₀ + δ}` around `h₀ := sInf {⟪y, n₀⟫ | y ∈ F}` (`δ > 0`), then `F` contains the
entire flat blowdown plane `{y | ⟪y, n₀⟫ = h₀}` and `IsFlatBlowdownPlane A n₀ h₀`! -/
theorem closed_strip_regular_halfspace_contains_plane
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L)
    {F : Set E3} (hF_ne : F.Nonempty) (hF_sub_L : F ⊆ L) (hF_closed : IsClosed F)
    (hF_sat : ∀ y ∈ F, y ∉ S → A.leaf y ⊆ F)
    {n₀ : E3} (hn₀ : ‖n₀‖ = 1) {c₀ : ℝ} (hF_half : ∀ y ∈ F, c₀ ≤ ⟪y, n₀⟫)
    {δ : ℝ} (hδ : 0 < δ)
    (hstrip_reg : ∀ y ∈ F, ⟪y, n₀⟫ < sInf ((fun w => ⟪w, n₀⟫) '' F) + δ → y ∉ S) :
    let h₀ := sInf ((fun w => ⟪w, n₀⟫) '' F)
    c₀ ≤ h₀ ∧ IsFlatBlowdownPlane A n₀ h₀ ∧ {y : E3 | ⟪y, n₀⟫ = h₀} ⊆ F := by
  classical
  let H : Set ℝ := (fun y => ⟪y, n₀⟫) '' F
  have hH_ne : H.Nonempty := hF_ne.image _
  have hH_bdd : BddBelow H := ⟨c₀, by rintro _ ⟨y, hy, rfl⟩; exact hF_half y hy⟩
  let h₀ : ℝ := sInf H
  have hc₀_le : c₀ ≤ h₀ := le_csInf hH_ne (by rintro _ ⟨y, hy, rfl⟩; exact hF_half y hy)
  have hF_ge : ∀ y ∈ F, h₀ ≤ ⟪y, n₀⟫ := fun y hy => csInf_le hH_bdd ⟨y, hy, rfl⟩
  dsimp only
  by_cases hatt : ∃ p₀ ∈ F, ⟪p₀, n₀⟫ = h₀
  · -- Case 1: Infimum height `h₀` is attained at `p₀ ∈ F`, hence `p₀ ∉ S`, and `{⟪y, n₀⟫ = h₀} ⊆ F`!
    obtain ⟨p₀, hp₀_F, hp₀_h⟩ := hatt
    have hp₀_notS : p₀ ∉ S := hstrip_reg p₀ hp₀_F (by linarith [hp₀_h])
    have hp₀_reg : p₀ ∈ L \ S := ⟨hF_sub_L hp₀_F, hp₀_notS⟩
    let P_plane : Set E3 := {y : E3 | ⟪y, n₀⟫ = h₀}
    let U₁ : Set E3 := P_plane ∩ F
    let U₂ : Set E3 := P_plane \ F
    have hP_conn : IsPreconnected P_plane := by
      apply Convex.isPreconnected
      intro x hx y hy u v hu hv huv
      change ⟪u • x + v • y, n₀⟫ = h₀
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hx, hy]
      linear_combination h₀ * huv
    have hU₂_open : IsOpen (Fᶜ) := hF_closed.isOpen_compl
    have hU₁_open_in_P : ∀ q ∈ U₁, ∃ V : Set E3, IsOpen V ∧ q ∈ V ∧ V ∩ P_plane ⊆ U₁ := by
      intro q ⟨hq_P, hq_F⟩
      have hq_notS : q ∉ S := hstrip_reg q hq_F (by change ⟪q, n₀⟫ < h₀ + δ; rw [show ⟪q, n₀⟫ = h₀ from hq_P]; linarith)
      have hq_reg : q ∈ L \ S := ⟨hF_sub_L hq_F, hq_notS⟩
      have hq_leaf_ge : ∀ y ∈ A.leaf q, h₀ ≤ ⟪y, n₀⟫ := fun y hy => hF_ge y (hF_sat q hq_F hq_notS hy)
      have hq_const := leaf_height_const_of_ge_and_attained A hq_reg hq_leaf_ge hq_P
      let P := A.patches q hq_reg
      obtain ⟨r_l, hr_l_pos, hr_l_le, _, hP_leaf⟩ := A.leaf_contains_patch_nbhd hq_reg (A.mem_leaf_self q) P
      -- The harmonic patch `P` maps `ball 0 r_l` smoothly and regularly into `P_plane ∩ A.leaf q ⊆ U₁`!
      obtain ⟨T, hT_orth, _, hT_proj⟩ := exists_orthogonal_frame_sending_normal_to_e3 hn₀
      let π_T : (Fin 3 → ℝ) →L[ℝ] ℂ := (spatialGraphProjection 0 1).comp T.toContinuousLinearMap
      let φ : ℂ → ℂ := fun w => π_T (P.position w - q.ofLp)
      have hφ_sm : ContDiffAt ℝ ∞ φ 0 :=
        π_T.contDiff.contDiffAt.comp 0
          ((P.analytic 0 (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4096))).contDiffAt.sub contDiffAt_const)
      have hφ_inj : Injective (fderiv ℝ φ 0) := by
        have hfd : fderiv ℝ φ 0 = π_T.comp (fderiv ℝ P.position 0) :=
          (π_T.hasFDerivAt.comp 0
            ((P.analytic 0 (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4096))).differentiableAt.hasFDerivAt.sub_const _)).fderiv
        rw [hfd]
        intro v₁ v₂ hv
        have hsub : π_T (fderiv ℝ P.position 0 (v₁ - v₂)) = 0 := by
          simpa [map_sub] using sub_eq_zero.mpr hv
        have htan_mem : fderiv ℝ P.position 0 (v₁ - v₂) ∈ A.tangentPlane q := by
          rw [← A.tangentPlane_eq_of_patch hq_reg P (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4096)) P.center]
          exact ⟨v₁ - v₂, rfl⟩
        have h2 : T (fderiv ℝ P.position 0 (v₁ - v₂)) 2 = 0 := by
          change T (coordinateToEuclidean (fderiv ℝ P.position 0 (v₁ - v₂))).ofLp 2 = 0
          rw [hT_proj]
          exact hq_const.2 q (A.mem_leaf_self q) _ htan_mem
        have hT0 : T (fderiv ℝ P.position 0 (v₁ - v₂)) = 0 := by
          ext j; fin_cases j
          · exact congrArg Complex.re hsub
          · exact congrArg Complex.im hsub
          · exact h2
        exact sub_eq_zero.mp (P.regular 0 (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4096))
          ((T.injective (hT0.trans (map_zero T).symm)).trans (map_zero _).symm))
      have hφ_bij : Bijective (fderiv ℝ φ 0) :=
        ⟨hφ_inj, LinearMap.surjective_of_injective (f := (fderiv ℝ φ 0).toLinearMap) hφ_inj⟩
      let eL : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (fderiv ℝ φ 0).toLinearMap hφ_bij).toContinuousLinearEquiv
      have hStrict : HasStrictFDerivAt φ eL.toContinuousLinearMap 0 := hφ_sm.hasStrictFDerivAt (by simp)
      have hφ0 : φ 0 = 0 := by
        have hP0 : P.position 0 = q.ofLp := surfaceCartesianEquiv.symm.injective P.center
        simp [φ, hP0]
      have hnhds : φ '' ball (0 : ℂ) r_l ∈ 𝓝 (0 : ℂ) := by
        have h1 : φ '' ball (0 : ℂ) r_l ∈ Filter.map φ (𝓝 (0 : ℂ)) :=
          Filter.image_mem_map (isOpen_ball.mem_nhds (mem_ball_self hr_l_pos))
        rwa [hStrict.map_nhds_eq_of_equiv, hφ0] at h1
      obtain ⟨r_c, hr_c_pos, hr_c_sub⟩ := Metric.mem_nhds_iff.mp hnhds
      let V : Set E3 := {y : E3 | π_T (y.ofLp - q.ofLp) ∈ ball (0 : ℂ) r_c}
      refine ⟨V, isOpen_ball.preimage (π_T.continuous.comp
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous.sub continuous_const)),
        by change π_T (q.ofLp - q.ofLp) ∈ ball (0 : ℂ) r_c; simp [hr_c_pos], ?_⟩
      rintro y ⟨hy_V, hy_P⟩
      obtain ⟨w, hw_ball, hw_eq⟩ := hr_c_sub hy_V
      have hy_eq : y = coordinateToEuclidean (P.position w) := by
        have hw_leaf : coordinateToEuclidean (P.position w) ∈ A.leaf q := (hP_leaf w hw_ball).1
        have hw_h : ⟪coordinateToEuclidean (P.position w), n₀⟫ = h₀ := hq_const.1 _ hw_leaf
        have hT_eq : T (P.position w - q.ofLp) = T (y.ofLp - q.ofLp) := by
          ext j; fin_cases j
          · exact congrArg Complex.re hw_eq
          · exact congrArg Complex.im hw_eq
          · change T (coordinateToEuclidean (P.position w) - q).ofLp 2 = T (y - q).ofLp 2
            rw [hT_proj, hT_proj, inner_sub_left, inner_sub_left, hw_h, show ⟪y, n₀⟫ = h₀ from hy_P]
        have hsub_eq : P.position w - q.ofLp = y.ofLp - q.ofLp := T.injective hT_eq
        have hpos_eq : P.position w = y.ofLp := sub_left_inj.mp hsub_eq
        exact (congrArg coordinateToEuclidean hpos_eq).symm
      rw [hy_eq]
      exact ⟨hq_const.1 _ (hP_leaf w hw_ball).1, hF_sat q hq_F hq_notS (hP_leaf w hw_ball).1⟩
    have hP_sub_F : P_plane ⊆ F := by
      let OpenU₁ : Set E3 := ⋃ (q : U₁), (hU₁_open_in_P q.1 q.2).choose
      have hOpenU₁_open : IsOpen OpenU₁ := isOpen_iUnion fun q => (hU₁_open_in_P q.1 q.2).choose_spec.1
      have hcov : P_plane ⊆ OpenU₁ ∪ Fᶜ := fun y hy => by
        by_cases hyF : y ∈ F
        · exact Or.inl (mem_iUnion.mpr ⟨⟨y, hy, hyF⟩, (hU₁_open_in_P y ⟨hy, hyF⟩).choose_spec.2.1⟩)
        · exact Or.inr hyF
      intro y hyP
      by_contra hy_notF
      obtain ⟨z, hz_P, hz₁, hz₂⟩ := hP_conn OpenU₁ Fᶜ hOpenU₁_open hU₂_open hcov
        ⟨p₀, hp₀_h, mem_iUnion.mpr ⟨⟨p₀, hp₀_h, hp₀_F⟩, (hU₁_open_in_P p₀ ⟨hp₀_h, hp₀_F⟩).choose_spec.2.1⟩⟩
        ⟨y, hyP, hy_notF⟩
      obtain ⟨q, hzq⟩ := mem_iUnion.mp hz₁
      have hzF : z ∈ F := ((hU₁_open_in_P q.1 q.2).choose_spec.2.2 ⟨hzq, hz_P⟩).2
      exact hz₂ hzF
    refine ⟨hc₀_le, ⟨hn₀, hP_sub_F.trans hF_sub_L, ⟨p₀, hp₀_reg, hp₀_h⟩, ?_⟩, hP_sub_F⟩
    intro y hy_reg hy_P z hz_leaf v hv_tan
    have hy_F : y ∈ F := hP_sub_F hy_P
    have hleaf_ge : ∀ w ∈ A.leaf y, h₀ ≤ ⟪w, n₀⟫ := fun w hw => hF_ge w (hF_sat y hy_F hy_reg.2 hw)
    exact (leaf_height_const_of_ge_and_attained A hy_reg hleaf_ge hy_P).2 z hz_leaf v hv_tan
  · -- Case 2: Infimum height `h₀` is strictly unattained on `F` → catenoid barrier inside `{⟪y, n₀⟫ < h₀ + δ}`!
    exfalso
    push Not at hatt
    have hF_gt : ∀ y ∈ F, h₀ < ⟪y, n₀⟫ := fun y hy => lt_of_le_of_ne (hF_ge y hy) (Ne.symm (hatt y hy))
    obtain ⟨T, hT_orth, _, hT_proj⟩ := exists_orthogonal_frame_sending_normal_to_e3 hn₀
    have hT_symm_orth (u v : Fin 3 → ℝ) : T.symm u ⬝ᵥ T.symm v = u ⬝ᵥ v := by
      have h := hT_orth (T.symm u) (T.symm v)
      rw [T.apply_symm_apply, T.apply_symm_apply] at h
      exact h.symm
    have hT_symm_norm_sq (v : Fin 3 → ℝ) : ‖coordinateToEuclidean (T.symm v)‖ ^ 2 = v ⬝ᵥ v := by
      rw [norm_sq_eq_dot_9g]; exact hT_symm_orth v v
    let O₀ : E3 := h₀ • n₀
    have hO₀_h : ⟪O₀, n₀⟫ = h₀ := by
      dsimp only [O₀]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hn₀, one_pow, mul_one]
    have hO₀_notF : O₀ ∉ F := fun h => (hF_gt O₀ h).ne' hO₀_h
    obtain ⟨r_free, hr_free_pos, hr_free_disj⟩ :=
      Metric.mem_nhds_iff.mp (hF_closed.isOpen_compl.mem_nhds hO₀_notF)
    -- KEY STRIP CHOICE: `ε₀ := min (r_free / 2) (δ / 2)` so EVERY point of the catenoid family has
    -- height `⟪G_E (h, z), n₀⟫ ≤ h₀ + ε₀ < h₀ + δ`, hence automatically avoids `S`!
    let ε₀ : ℝ := min (r_free / 2) (δ / 2)
    have hε₀_pos : 0 < ε₀ := lt_min (half_pos hr_free_pos) (half_pos hδ)
    have hε₀_lt_δ : ε₀ < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
    have hball_disj : ∀ y ∈ ball O₀ (2 * ε₀), y ∉ F := fun y hy =>
      hr_free_disj (by rw [mem_ball] at hy ⊢; linarith [min_le_left (r_free / 2) (δ / 2)])
    have hlt_inf : h₀ < h₀ + ε₀ / 4 := by linarith
    obtain ⟨_, ⟨p₁, hp₁_F, rfl⟩, hp₁_lt⟩ := exists_lt_of_csInf_lt hH_ne hlt_inf
    have hp₁_gt : h₀ < ⟪p₁, n₀⟫ := hF_gt p₁ hp₁_F
    let v₁ : Fin 3 → ℝ := T (p₁.ofLp - O₀.ofLp)
    have hv₁_2 : v₁ 2 = ⟪p₁, n₀⟫ - h₀ := by
      change T (p₁ - O₀).ofLp 2 = ⟪p₁, n₀⟫ - h₀
      rw [hT_proj, inner_sub_left, hO₀_h]
    have hv₁_2_pos : 0 < v₁ 2 := by linarith
    have hv₁_2_lt : v₁ 2 < ε₀ / 4 := by linarith
    have hv₁_norm_ge : 2 * ε₀ ≤ ‖p₁ - O₀‖ := by
      by_contra hlt; push Not at hlt
      exact hball_disj p₁ (by rwa [mem_ball, dist_eq_norm]) hp₁_F
    have hv₁_dot : (v₁ 0) ^ 2 + (v₁ 1) ^ 2 + (v₁ 2) ^ 2 = ‖p₁ - O₀‖ ^ 2 := by
      have h1 : v₁ ⬝ᵥ v₁ = (p₁.ofLp - O₀.ofLp) ⬝ᵥ (p₁.ofLp - O₀.ofLp) := hT_orth _ _
      rw [norm_sq_eq_dot_9g]
      simpa [dotProduct, Fin.sum_univ_three, sq] using h1
    let R₁ : ℝ := Real.sqrt ((v₁ 0) ^ 2 + (v₁ 1) ^ 2)
    have hR₁_sq_gt : ε₀ ^ 2 < (v₁ 0) ^ 2 + (v₁ 1) ^ 2 := by
      have hsq : (2 * ε₀) ^ 2 ≤ ‖p₁ - O₀‖ ^ 2 := pow_le_pow_left₀ (by positivity) hv₁_norm_ge 2
      have h2sq : (v₁ 2) ^ 2 < (ε₀ / 4) ^ 2 := pow_lt_pow_left₀ hv₁_2_lt hv₁_2_pos.le two_ne_zero
      nlinarith
    have hR₁_pos : 0 < R₁ := Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos hε₀_pos])
    let u₁ : ℝ := max 2 (8 * R₁ / ε₀) + 1
    have hu₁_ge2 : 2 < u₁ := by dsimp [u₁]; linarith [le_max_left (2 : ℝ) (8 * R₁ / ε₀)]
    have hu₁_pos : 0 < u₁ := by linarith
    have hu₁_big : 8 * R₁ / ε₀ < u₁ := by dsimp [u₁]; linarith [le_max_right (2 : ℝ) (8 * R₁ / ε₀)]
    let t₀ : ℝ := R₁ / Real.cosh u₁
    have hcosh_pos : 0 < Real.cosh u₁ := Real.cosh_pos u₁
    have ht₀_pos : 0 < t₀ := div_pos hR₁_pos hcosh_pos
    have ht₀_cosh : t₀ * Real.cosh u₁ = R₁ := div_mul_cancel₀ R₁ hcosh_pos.ne'
    have ht₀_u₁_lt : t₀ * u₁ < ε₀ / 2 := by
      have hcs : u₁ ^ 2 / 4 < Real.cosh u₁ := cosh_gt_quarter_sq_9g hu₁_pos.le
      have hmul1 : t₀ * u₁ = R₁ * u₁ / Real.cosh u₁ := by dsimp [t₀]; ring
      rw [hmul1, div_lt_iff₀ hcosh_pos]
      have hR1 : 8 * R₁ < u₁ * ε₀ := (div_lt_iff₀ hε₀_pos).mp hu₁_big
      nlinarith [mul_lt_mul_of_pos_right hR1 hu₁_pos]
    have ht₀_lt : t₀ < ε₀ / 2 := by nlinarith [ht₀_pos, hu₁_ge2, ht₀_u₁_lt]
    let U₀ : ℝ := ε₀ / t₀
    have hU₀_pos : 0 < U₀ := div_pos hε₀_pos ht₀_pos
    have hu₁_lt_U₀ : u₁ < U₀ := by dsimp [U₀]; rw [lt_div_iff₀ ht₀_pos]; linarith
    let G : ℝ × ℂ → Fin 3 → ℝ := fun p => O₀.ofLp + T.symm (![0, 0, p.1] + t₀ • standardCatenoid p.2)
    let G_E : ℝ × ℂ → E3 := fun p => coordinateToEuclidean (G p)
    have hG_height (h : ℝ) (z : ℂ) : ⟪G_E (h, z), n₀⟫ = h₀ + h + t₀ * z.re := by
      have h1 : ⟪G_E (h, z), n₀⟫ = T (G (h, z)) 2 := (hT_proj (G_E (h, z))).symm
      rw [h1]
      have hTG : T (G (h, z)) = T O₀.ofLp + (![0, 0, h] + t₀ • standardCatenoid z) := by
        dsimp only [G]; rw [map_add, T.apply_symm_apply]
      rw [hTG]
      have hTO : T O₀.ofLp 2 = h₀ := (hT_proj O₀).trans hO₀_h
      have hcat2 : standardCatenoid z 2 = z.re := (standardCatenoid_radius_height z).2
      change T O₀.ofLp 2 + (h + t₀ * standardCatenoid z 2) = h₀ + h + t₀ * z.re
      rw [hTO, hcat2]; ring
    have hG_dist_neck (h : ℝ) (z : ℂ) (hz : z.re = 0) : ‖G_E (h, z) - O₀‖ ^ 2 = t₀ ^ 2 + h ^ 2 := by
      have hsub : G_E (h, z) - O₀ = coordinateToEuclidean (T.symm (![0, 0, h] + t₀ • standardCatenoid z)) := by
        ext i; simp [G_E, G]
      rw [hsub, hT_symm_norm_sq]
      obtain ⟨hr_sq, hh_eq⟩ := standardCatenoid_radius_height z
      rw [hz, Real.cosh_zero, one_pow] at hr_sq
      rw [hz] at hh_eq
      rw [dotProduct, Fin.sum_univ_three]
      change (0 + t₀ * standardCatenoid z 0) * (0 + t₀ * standardCatenoid z 0) +
        (0 + t₀ * standardCatenoid z 1) * (0 + t₀ * standardCatenoid z 1) +
        (h + t₀ * standardCatenoid z 2) * (h + t₀ * standardCatenoid z 2) = t₀ ^ 2 + h ^ 2
      rw [hh_eq]; nlinarith
    have hG_periodic (h : ℝ) (z : ℂ) (k : ℤ) :
        G_E (h, z + ((k : ℝ) * (2 * Real.pi) : ℂ) * I) = G_E (h, z) := by
      dsimp only [G_E, G]; rw [standardCatenoid_periodic_im_9g]
    let K : Set ℂ := {z : ℂ | z.re ∈ Icc (-U₀) 0 ∧ z.im ∈ Icc 0 (2 * Real.pi)}
    have hK_comp : IsCompact K := by
      have heq : K = Complex.equivRealProdCLM.symm '' (Icc (-U₀) 0 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
        ext z; constructor
        · intro hz; exact ⟨(z.re, z.im), hz, by apply Complex.ext <;> simp⟩
        · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact ⟨by simpa using ha, by simpa using hb⟩
      rw [heq]; exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
    have hdisj_h0 : ∀ z ∈ K, G_E (0, z) ∉ F := fun z hz hmem => by
      have hgt := hF_gt _ hmem; rw [hG_height] at hgt; nlinarith [hz.1.2]
    have hdisj_outer : ∀ h ∈ Icc (0 : ℝ) ε₀, ∀ z : ℂ, z.re = -U₀ → G_E (h, z) ∉ F := by
      intro h hh z hz hmem
      have hgt := hF_gt _ hmem; rw [hG_height, hz] at hgt
      have htU : t₀ * (-U₀) = -ε₀ := by dsimp [U₀]; field_simp [ht₀_pos.ne']
      linarith [hh.2]
    have hdisj_inner : ∀ h ∈ Icc (0 : ℝ) ε₀, ∀ z : ℂ, z.re = 0 → G_E (h, z) ∉ F := by
      intro h hh z hz hmem
      apply hball_disj (G_E (h, z)) _ hmem
      rw [mem_ball, dist_eq_norm]
      have hsq : ‖G_E (h, z) - O₀‖ ^ 2 < (2 * ε₀) ^ 2 := by
        rw [hG_dist_neck h z hz]
        have h1 : t₀ ^ 2 < (ε₀ / 2) ^ 2 := pow_lt_pow_left₀ ht₀_lt ht₀_pos.le two_ne_zero
        have h2 : h ^ 2 ≤ ε₀ ^ 2 := pow_le_pow_left₀ hh.1 hh.2 2
        nlinarith
      nlinarith [norm_nonneg (G_E (h, z) - O₀)]
    obtain ⟨θ₁, hθ₁_mem, hθ₁_cos, hθ₁_sin⟩ :=
      exists_angle_in_Icc_two_pi_9g (v₁ 0) (v₁ 1) (by nlinarith [sq_pos_of_pos hε₀_pos])
    let z_star : ℂ := ⟨-u₁, θ₁⟩
    let h_star : ℝ := v₁ 2 + t₀ * u₁
    have hz_star_K : z_star ∈ K := ⟨⟨by linarith, by linarith⟩, hθ₁_mem⟩
    have hh_star_mem : h_star ∈ Icc (0 : ℝ) ε₀ := ⟨by positivity, by linarith⟩
    have hG_star : G_E (h_star, z_star) = p₁ := by
      have hvec : ![0, 0, h_star] + t₀ • standardCatenoid z_star = v₁ := by
        rw [standardCatenoid_coordinates]; ext idx; fin_cases idx
        · change 0 + t₀ * (Real.cosh (-u₁) * Real.cos θ₁) = v₁ 0
          rw [zero_add, Real.cosh_neg, ← mul_assoc, ht₀_cosh]; exact hθ₁_cos
        · change 0 + t₀ * (Real.cosh (-u₁) * Real.sin θ₁) = v₁ 1
          rw [zero_add, Real.cosh_neg, ← mul_assoc, ht₀_cosh]; exact hθ₁_sin
        · change h_star + t₀ * (-u₁) = v₁ 2; dsimp [h_star]; ring
      ext i
      change (O₀.ofLp + T.symm (![0, 0, h_star] + t₀ • standardCatenoid z_star)) i = p₁.ofLp i
      rw [hvec]; change (O₀.ofLp + T.symm (T (p₁.ofLp - O₀.ofLp))) i = p₁.ofLp i
      rw [T.symm_apply_apply]; simp
    have hG_E_cont : Continuous G_E := by
      have hcat_cont : Continuous standardCatenoid :=
        continuous_iff_continuousAt.mpr fun z => (standardCatenoid_regular_minimal.1 z (mem_univ _)).continuousAt
      have hvec_cont : Continuous (fun p : ℝ × ℂ => ![0, 0, p.1] + t₀ • standardCatenoid p.2) := by
        refine Continuous.add ?_ ((hcat_cont.comp continuous_snd).const_smul t₀)
        refine continuous_pi fun j => ?_; fin_cases j <;> simp [continuous_const, continuous_fst]
      exact coordinateToEuclidean.continuous.comp (continuous_const.add (T.symm.continuous.comp hvec_cont))
    let S_pair : Set (ℝ × ℂ) := (Icc (0 : ℝ) ε₀ ×ˢ K) ∩ G_E ⁻¹' F
    have hS_pair_comp : IsCompact S_pair := (isCompact_Icc.prod hK_comp).inter_right (hF_closed.preimage hG_E_cont)
    let H_hit : Set ℝ := Prod.fst '' S_pair
    have hH_hit_comp : IsCompact H_hit := hS_pair_comp.image continuous_fst
    have hH_hit_ne : H_hit.Nonempty := ⟨h_star, ⟨(h_star, z_star), ⟨⟨hh_star_mem, hz_star_K⟩, by change G_E (h_star, z_star) ∈ F; rwa [hG_star]⟩, rfl⟩⟩
    let h_min : ℝ := sInf H_hit
    have hh_min_mem : h_min ∈ H_hit := hH_hit_comp.isClosed.csInf_mem hH_hit_ne hH_hit_comp.bddBelow
    obtain ⟨⟨h_m, z_min⟩, ⟨⟨hh_m_Icc, hz_min_K⟩, hz_min_F⟩, hh_m_eq⟩ := hh_min_mem
    dsimp only at hh_m_eq
    have hh_min_pos : 0 < h_m := lt_of_le_of_ne hh_m_Icc.1 fun h0 => hdisj_h0 z_min hz_min_K (by simpa [← h0] using hz_min_F)
    have hz_min_re_gt : -U₀ < z_min.re := lt_of_le_of_ne hz_min_K.1.1 fun heq => hdisj_outer h_m hh_m_Icc z_min heq.symm hz_min_F
    have hz_min_re_lt : z_min.re < 0 := lt_of_le_of_ne hz_min_K.1.2 fun heq => hdisj_inner h_m hh_m_Icc z_min heq hz_min_F
    let Ω : Set ℂ := {w : ℂ | -U₀ < w.re ∧ w.re < 0}
    have hΩ_open : IsOpen Ω :=
      (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
    have hΩ_conn : IsPreconnected Ω := by
      apply Convex.isPreconnected
      intro x hx y hy u v hu hv huv
      change -U₀ < (u • x + v • y).re ∧ (u • x + v • y).re < 0
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      constructor
      · rcases eq_or_lt_of_le hu with rfl | hu_pos
        · have hv1 : v = 1 := by linarith
          subst hv1; linarith [hy.1]
        · nlinarith [hx.1, hy.1]
      · rcases eq_or_lt_of_le hu with rfl | hu_pos
        · have hv1 : v = 1 := by linarith
          subst hv1; linarith [hy.2]
        · nlinarith [hx.2, hy.2]
    have hstrip_disj : ∀ s : ℝ, 0 ≤ s → s < h_m → ∀ w ∈ Ω, G_E (s, w) ∉ F := by
      intro s hs0 hs_lt w hw hmem
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      let k : ℤ := ⌊w.im / (2 * Real.pi)⌋
      let w' : ℂ := w + ((-(k : ℝ)) * (2 * Real.pi) : ℂ) * I
      have hw'_re : w'.re = w.re := by simp [w']
      have hw'_im : w'.im = w.im - (k : ℝ) * (2 * Real.pi) := by simp [w']; ring
      have hw'_K : w' ∈ K := by
        refine ⟨⟨by linarith [hw'_re, hw.1], by linarith [hw'_re, hw.2]⟩, ?_⟩
        rw [hw'_im]
        have h1 := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (w.im / (2 * Real.pi)))
        have h2 := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (w.im / (2 * Real.pi)))
        exact ⟨by linarith, by linarith⟩
      have hG_eq : G_E (s, w') = G_E (s, w) := by simpa [w'] using hG_periodic s w (-k)
      have hs_Icc : s ∈ Icc (0 : ℝ) ε₀ := ⟨hs0, le_trans hs_lt.le hh_m_Icc.2⟩
      have hs_hit : s ∈ H_hit := ⟨(s, w'), ⟨⟨hs_Icc, hw'_K⟩, by change G_E (s, w') ∈ F; rwa [hG_eq]⟩, rfl⟩
      have hle : h_m ≤ s := hh_m_eq.symm ▸ csInf_le hH_hit_comp.bddBelow hs_hit
      exact hle.not_gt hs_lt
    have hG_analytic (s : ℝ) (w : ℂ) : AnalyticAt ℝ G (s, w) := by
      let L_s : (ℝ × ℂ) →L[ℝ] (Fin 3 → ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (![0, 0, 1] : Fin 3 → ℝ)
      have hL_eq : (fun p : ℝ × ℂ => ![0, 0, p.1]) = fun p => L_s p := by
        funext p; ext j; fin_cases j <;> simp [L_s]
      have hcat_an : AnalyticAt ℝ (fun p : ℝ × ℂ => t₀ • standardCatenoid p.2) (s, w) := by
        have h1 : AnalyticAt ℝ (standardCatenoid ∘ fun p : ℝ × ℂ => p.2) (s, w) :=
          (standardCatenoid_regular_minimal.1 w (mem_univ _)).comp
            (x := (s, w)) (g := standardCatenoid) (f := fun p : ℝ × ℂ => p.2)
            ((ContinuousLinearMap.snd ℝ ℝ ℂ).analyticAt (s, w))
        let M_smul : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := t₀ • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)
        exact (M_smul.analyticAt _).comp h1
      have hsum_an : AnalyticAt ℝ (fun p : ℝ × ℂ => ![0, 0, p.1] + t₀ • standardCatenoid p.2) (s, w) := by
        have hsum_eq : (fun p : ℝ × ℂ => ![0, 0, p.1] + t₀ • standardCatenoid p.2) =
            fun p => L_s p + t₀ • standardCatenoid p.2 :=
          funext fun p => congrArg (· + t₀ • standardCatenoid p.2) (congrFun hL_eq p)
        rw [hsum_eq]; exact (L_s.analyticAt (s, w)).add hcat_an
      exact analyticAt_const.add ((T.symm.toContinuousLinearMap.analyticAt _).comp hsum_an)
    have hG_slice_data (s : ℝ) (w : ℂ) :
        (∀ j, HarmonicAt (fun u => G (s, u) j) w) ∧
        ConformalCoordinateDerivatives (fun u => G (s, u)) w ∧
        Injective (fderiv ℝ (fun u => G (s, u)) w) := by
      obtain ⟨hcat_h, hcat_c, hcat_i⟩ := scaled_catenoid_minimal_data ht₀_pos.ne' w
      have hslice_eq : (fun u : ℂ => G (s, u)) =
          fun u => (O₀.ofLp + T.symm ![0, 0, s]) + T.symm (t₀ • standardCatenoid u) := by
        funext u; dsimp only [G]; rw [map_add, add_assoc]
      have hcat_diff : DifferentiableAt ℝ (fun u : ℂ => t₀ • standardCatenoid u) w :=
        ((standardCatenoid_regular_minimal.1 w (mem_univ _)).differentiableAt).const_smul t₀
      have hfd_eq : fderiv ℝ (fun u => G (s, u)) w =
          T.symm.toContinuousLinearMap.comp (fderiv ℝ (fun u => t₀ • standardCatenoid u) w) := by
        rw [hslice_eq]
        exact ((T.symm.toContinuousLinearMap.hasFDerivAt.comp w hcat_diff.hasFDerivAt).const_add _).fderiv
      refine ⟨fun j => ?_, ?_, ?_⟩
      · have hslice_j : (fun u : ℂ => G (s, u) j) =
            fun u => (O₀.ofLp + T.symm ![0, 0, s]) j + (T.symm (t₀ • standardCatenoid u)) j :=
          funext fun u => congrFun (congrFun hslice_eq u) j
        rw [hslice_j]
        let L_j : (Fin 3 → ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp T.symm.toContinuousLinearMap
        have hcomp : HarmonicAt (fun u => L_j (t₀ • standardCatenoid u)) w := hcat_h.comp_CLM L_j
        convert (harmonicAt_const (c := (O₀.ofLp + T.symm ![0, 0, s]) j)).add hcomp using 1
        funext u; rfl
      · have hdiff_G : DifferentiableAt ℝ (fun u => G (s, u)) w := by
          rw [hslice_eq]; exact (T.symm.toContinuousLinearMap.differentiableAt.comp w hcat_diff).const_add _
        have horig := (conformalCoordinateDerivatives_iff_dot hcat_diff).mp hcat_c
        apply (conformalCoordinateDerivatives_iff_dot hdiff_G).mpr
        rw [hfd_eq]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hT_symm_orth]
        exact horig
      · rw [hfd_eq]; exact T.symm.injective.comp hcat_i
    let Z : Set ℂ := {w ∈ Ω | G_E (h_m, w) ∈ F}
    have hZ_open : IsOpen Z := by
      rw [isOpen_iff_mem_nhds]
      intro w ⟨hw_Ω, hw_F⟩
      let q : E3 := G_E (h_m, w)
      -- KEY STRIP REGULARITY CHECK: `⟪q, n₀⟫ = h₀ + h_m + t₀ * w.re < h₀ + ε₀ < h₀ + δ`!
      have hq_notS : q ∉ S := hstrip_reg q hw_F (by
        change ⟪G_E (h_m, w), n₀⟫ < h₀ + δ
        rw [hG_height]
        nlinarith [hh_m_Icc.2, hw_Ω.2, ht₀_pos, hε₀_lt_δ])
      have hq_reg : q ∈ L \ S := ⟨hF_sub_L hw_F, hq_notS⟩
      let P := A.patches q hq_reg
      obtain ⟨r_p, hr_p_pos, _, _, hP_leaf⟩ := A.leaf_contains_patch_nbhd hq_reg (A.mem_leaf_self q) P
      have hP_in_F : ∀ u ∈ ball (0 : ℂ) r_p, coordinateToEuclidean (P.position u) ∈ F :=
        fun u hu => hF_sat q hw_F hq_notS (hP_leaf u hu).1
      have hmeet : G (h_m, w) = P.position 0 := by
        have h1 := congrArg surfaceCartesianEquiv P.center.symm
        simpa only [q, G_E, surfaceCartesian_toEuclidean] using h1
      have hGb_an : AnalyticAt ℝ (fun p : ℝ × ℂ => P.position p.2) (h_m, 0) :=
        (P.analytic 0 (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4096))).comp
          (x := (h_m, 0)) (g := P.position) (f := fun p : ℝ × ℂ => p.2)
          ((ContinuousLinearMap.snd ℝ ℝ ℂ).analyticAt (h_m, 0))
      have hP_hc : ∀ᶠ u in 𝓝 (0 : ℂ),
          (∀ j, HarmonicAt (fun v => P.position v j) u) ∧ ConformalCoordinateDerivatives P.position u := by
        filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4096)] with u hu
        exact ⟨fun j => (P.harmonic u hu).comp_CLM (ContinuousLinearMap.proj j), P.conformal u hu⟩
      have hsep : ∃ᶠ s in 𝓝 h_m, ∀ w' ∈ Ω, ∀ u ∈ ball (0 : ℂ) r_p, G (s, w') ≠ P.position u := by
        have hfreq : ∃ᶠ s in 𝓝 h_m, s < h_m ∧ 0 < s :=
          (frequently_lt_nhds h_m).and_eventually (isOpen_Ioi.mem_nhds hh_min_pos)
        refine hfreq.mono ?_
        rintro s ⟨hs_lt, hs_pos⟩ w' hw' u hu heq
        have hE : G_E (s, w') = coordinateToEuclidean (P.position u) := congrArg coordinateToEuclidean heq
        exact hstrip_disj s hs_pos.le hs_lt w' hw' (hE.symm ▸ hP_in_F u hu)
      have hcoinc := two_minimal_families_first_contact
        (F := G) (G := fun p : ℝ × ℂ => P.position p.2) (t := h_m) (a := w) (b := 0)
        hmeet (hG_analytic h_m w) hGb_an
        (Eventually.of_forall fun u => ⟨(hG_slice_data h_m u).1, (hG_slice_data h_m u).2.1⟩)
        hP_hc (hG_slice_data h_m w).2.2 (P.regular 0 (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4096)))
        (hΩ_open.mem_nhds hw_Ω) (ball_mem_nhds 0 hr_p_pos) hsep
      filter_upwards [hΩ_open.mem_nhds hw_Ω, hcoinc] with w' hw'_Ω ⟨u, hu, heq⟩
      refine ⟨hw'_Ω, ?_⟩
      have hE : G_E (h_m, w') = coordinateToEuclidean (P.position u) := congrArg coordinateToEuclidean heq.symm
      rw [hE]; exact hP_in_F u hu
    have hZ_compl_open : IsOpen {w ∈ Ω | G_E (h_m, w) ∉ F} :=
      hΩ_open.inter ((hF_closed.isOpen_compl).preimage (hG_E_cont.comp (continuous_const.prodMk continuous_id)))
    have hΩ_sub_Z : Ω ⊆ Z := by
      intro w hw_Ω; by_contra hnot
      have hsub : Ω ⊆ Z ∪ {u ∈ Ω | G_E (h_m, u) ∉ F} := fun u hu => by
        by_cases h : G_E (h_m, u) ∈ F
        · exact Or.inl ⟨hu, h⟩
        · exact Or.inr ⟨hu, h⟩
      obtain ⟨u, _, hu₁, hu₂⟩ := hΩ_conn Z {u ∈ Ω | G_E (h_m, u) ∉ F} hZ_open hZ_compl_open hsub
        ⟨z_min, ⟨hz_min_re_gt, hz_min_re_lt⟩, ⟨hz_min_re_gt, hz_min_re_lt⟩, hz_min_F⟩
        ⟨w, hw_Ω, hw_Ω, fun hmem => hnot ⟨hw_Ω, hmem⟩⟩
      exact hu₂.2 hu₁.2
    let seq : ℕ → ℂ := fun k => ((-(U₀ / ((k : ℝ) + 2)) : ℝ) : ℂ)
    have hseq_mem : ∀ k : ℕ, G_E (h_m, seq k) ∈ F := fun k => by
      have hre : (seq k).re = -(U₀ / ((k : ℝ) + 2)) := Complex.ofReal_re _
      have hlt : U₀ / ((k : ℝ) + 2) < U₀ := by
        rw [div_lt_iff₀ (by positivity)]
        have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        nlinarith
      have hpos : 0 < U₀ / ((k : ℝ) + 2) := by positivity
      exact (hΩ_sub_Z ⟨by linarith [hre, hlt], by linarith [hre, hpos]⟩).2
    have hseq_tendsto : Tendsto seq atTop (𝓝 (0 : ℂ)) := by
      have hr : Tendsto (fun k : ℕ => -(U₀ / ((k : ℝ) + 2))) atTop (𝓝 (0 : ℝ)) := by
        have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simpa [neg_zero] using (tendsto_const_nhds.div_atTop h1).neg
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp hr
    have h0_in_F : G_E (h_m, 0) ∈ F :=
      hF_closed.mem_of_tendsto ((hG_E_cont.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp hseq_tendsto)
        (Eventually.of_forall hseq_mem)
    exact hdisj_inner h_m hh_m_Icc 0 rfl h0_in_F

/-- Symmetric upper-halfspace version of `closed_strip_regular_halfspace_contains_plane`:
if `F ⊆ L` is nonempty, closed, contained in `{y | ⟪y, n₀⟫ ≤ c₀}`, leaf-saturated at its regular
points, and avoids `S` inside the top strip `{y | sSup {⟪w, n₀⟫ | w ∈ F} - δ < ⟪y, n₀⟫}`, then
`F` contains the top flat blowdown plane `{y | ⟪y, n₀⟫ = sSup ...}`! -/
theorem closed_strip_regular_upper_halfspace_contains_plane
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L)
    {F : Set E3} (hF_ne : F.Nonempty) (hF_sub_L : F ⊆ L) (hF_closed : IsClosed F)
    (hF_sat : ∀ y ∈ F, y ∉ S → A.leaf y ⊆ F)
    {n₀ : E3} (hn₀ : ‖n₀‖ = 1) {c₀ : ℝ} (hF_half : ∀ y ∈ F, ⟪y, n₀⟫ ≤ c₀)
    {δ : ℝ} (hδ : 0 < δ)
    (hstrip_reg : ∀ y ∈ F, sSup ((fun w => ⟪w, n₀⟫) '' F) - δ < ⟪y, n₀⟫ → y ∉ S) :
    let h₀ := sSup ((fun w => ⟪w, n₀⟫) '' F)
    h₀ ≤ c₀ ∧ IsFlatBlowdownPlane A n₀ h₀ ∧ {y : E3 | ⟪y, n₀⟫ = h₀} ⊆ F := by
  have hneg_eq : sInf ((fun w => ⟪w, -n₀⟫) '' F) = -sSup ((fun w => ⟪w, n₀⟫) '' F) := by
    have himg : (fun w => ⟪w, -n₀⟫) '' F = -((fun w => ⟪w, n₀⟫) '' F) := by
      ext t; simp only [Set.mem_image, Set.mem_neg, inner_neg_right]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, (neg_neg _).symm⟩
      · rintro ⟨y, hy, hy'⟩; exact ⟨y, hy, by linarith⟩
    rw [himg, Real.sInf_neg]
  have hres := closed_strip_regular_halfspace_contains_plane A hF_ne hF_sub_L hF_closed hF_sat
    (n₀ := -n₀) (by rw [norm_neg]; exact hn₀) (c₀ := -c₀)
    (fun y hy => by rw [inner_neg_right]; exact neg_le_neg (hF_half y hy)) hδ
    (fun y hy hlt => by
      rw [hneg_eq, inner_neg_right] at hlt
      exact hstrip_reg y hy (by linarith))
  dsimp only at hres ⊢
  rw [hneg_eq] at hres
  refine ⟨by linarith [hres.1], ?_, ?_⟩
  · simpa only [neg_neg] using flat_plane_neg_normal A hres.2.1
  · intro y hy
    apply hres.2.2
    change ⟪y, -n₀⟫ = -sSup ((fun w => ⟪w, n₀⟫) '' F)
    rw [inner_neg_right, show ⟪y, n₀⟫ = sSup ((fun w => ⟪w, n₀⟫) '' F) from hy]

/-! ### Part 2: Single-Sheeted Regular Leaves Are Closed in Open Regular Single-Sheet Regions -/

/-- If an open set `U ⊆ E3` avoids `S` and every `y ∈ L ∩ U` is single-sheeted
(`¬HasDoubleNormalSheets`), then every regular blowdown leaf `A.leaf x` (`x ∈ L ∩ U`) is closed
inside `U`: `closure (A.leaf x) ∩ U = A.leaf x ∩ U`. -/
theorem single_sheet_leaf_closed_in_regular_open_set
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {N : s.carrier → E3} (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {U : Set E3} (hU_open : IsOpen U) (hU_notS : ∀ y ∈ U, y ∉ S)
    (hU_single : ∀ y ∈ L ∩ U, ¬HasDoubleNormalSheets s N a l S L y)
    {x : E3} (hx : x ∈ L ∩ U) :
    closure (A.leaf x) ∩ U = A.leaf x ∩ U := by
  have _ := hU_open
  refine Subset.antisymm ?_ (inter_subset_inter_left U subset_closure)
  rintro y ⟨hy_cl, hy_U⟩
  have hx_reg : x ∈ L \ S := ⟨hx.1, hU_notS x hx.2⟩
  have hy_L : y ∈ L := closure_minimal (fun z hz => (A.leaf_subset_regular hx_reg hz).1) A.closedL hy_cl
  have hy_reg : y ∈ L \ S := ⟨hy_L, hU_notS y hy_U⟩
  obtain ⟨Q, d, ρ, _, _, hρ_pos, hcover, hQ_leaf, _⟩ :=
    raw_no_double_sheets_isolates_one_compact_regular_plaque hfiner A hy_reg
      (regular y hy_reg.2) hits outside N hN_cont hN_unit hN_perp (hU_single y ⟨hy_L, hy_U⟩)
  obtain ⟨w, hw_leaf, hw_dist⟩ := Metric.mem_closure_iff.mp hy_cl ρ hρ_pos
  have hw_L : w ∈ L := (A.leaf_subset_regular hx_reg hw_leaf).1
  have hw_in_y : w ∈ A.leaf y := hQ_leaf (hcover ⟨hw_L, by rw [mem_ball, dist_comm]; exact hw_dist⟩)
  have hsame : A.leaf x = A.leaf y :=
    (A.leaf_eq_or_disjoint x y).resolve_right (Set.not_disjoint_iff.mpr ⟨w, hw_leaf, hw_in_y⟩)
  exact ⟨hsame ▸ A.mem_leaf_self y, hy_U⟩

/-! ### Part 3: Compact Flipped Half-Catenoid Barrier Excluding Exterior Slab Regions -/

set_option maxHeartbeats 1200000 in
/-- **Compact Flipped Half-Catenoid Barrier**:
if a regular leaf `Λ = A.leaf x` (`x ∈ L \ S`) lies in `{y | c₁ < y 2}`, is closed in
`{y | c₁ < y 2}`, avoids `{y | y 2 = c₁ ∧ R₀ ≤ √(y 0 ^ 2 + y 1 ^ 2)}` in its closure, and avoids
the compact cylinder `{y | y 0 ^ 2 + y 1 ^ 2 = R₀ ^ 2 ∧ c₁ ≤ y 2 ≤ c₁ + δ}` in its closure, then
`Λ` cannot enter `{y | c₁ < y 2 < c₁ + δ / 2 ∧ R₀ ≤ √(y 0 ^ 2 + y 1 ^ 2)}`! -/
theorem flipped_half_catenoid_excludes_exterior_slab
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L)
    {x : E3} (hx : x ∈ L \ S) {c₁ R₀ δ : ℝ} (hR₀ : 0 < R₀) (_hδ : 0 < δ)
    (habove : ∀ y ∈ A.leaf x, c₁ < y 2)
    (hclosed_above : closure (A.leaf x) ∩ {y : E3 | c₁ < y 2} = A.leaf x)
    (houter_plane : ∀ y ∈ closure (A.leaf x), y 2 = c₁ → Real.sqrt (y 0 ^ 2 + y 1 ^ 2) < R₀)
    (hcyl : ∀ y ∈ closure (A.leaf x), y 0 ^ 2 + y 1 ^ 2 = R₀ ^ 2 → c₁ ≤ y 2 → y 2 ≤ c₁ + δ → False) :
    ∀ y ∈ A.leaf x, y 2 < c₁ + δ / 2 → Real.sqrt (y 0 ^ 2 + y 1 ^ 2) < R₀ := by
  classical
  intro p₁ hp₁_leaf hp₁_lt
  by_contra hge
  push Not at hge
  let F : Set E3 := closure (A.leaf x)
  have hF_closed : IsClosed F := isClosed_closure
  have hF_ge : ∀ y ∈ F, c₁ ≤ y 2 :=
    closure_minimal (fun y hy => (habove y hy).le) (isClosed_le continuous_const ((continuous_apply 2).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous))
  have hp₁_F : p₁ ∈ F := subset_closure hp₁_leaf
  have hp₁_gt : c₁ < p₁ 2 := habove p₁ hp₁_leaf
  let r₁ : ℝ := Real.sqrt (p₁ 0 ^ 2 + p₁ 1 ^ 2)
  have hr₁_ne : r₁ ≠ R₀ := fun heq => by
    have hsq : p₁ 0 ^ 2 + p₁ 1 ^ 2 = R₀ ^ 2 := by
      have h1 := congrArg (fun t => t ^ 2) heq
      dsimp only [r₁] at h1
      rwa [Real.sq_sqrt (by positivity)] at h1
    exact hcyl p₁ hp₁_F hsq hp₁_gt.le (by linarith)
  have hr₁_gt : R₀ < r₁ := lt_of_le_of_ne hge hr₁_ne.symm
  have hr₁_pos : 0 < r₁ := lt_trans hR₀ hr₁_gt
  let v : ℝ := p₁ 2 - c₁
  have hv_pos : 0 < v := sub_pos.mpr hp₁_gt
  have hv_lt : v < δ / 2 := by dsimp [v]; linarith
  let gap : ℝ := δ / 2 - v
  have hgap_pos : 0 < gap := sub_pos.mpr hv_lt
  -- Choose `Δ > 0` so `Real.cosh (u_in + Δ) > (r₁ / R₀) * Real.cosh u_in` for ANY `u_in > 0`!
  let Δ : ℝ := Real.log (4 * r₁ / R₀) + 1
  have h4r_gt1 : 1 < 4 * r₁ / R₀ := by rw [one_lt_div hR₀]; linarith
  have hΔ_pos : 0 < Δ := by
    have hlog_pos : 0 < Real.log (4 * r₁ / R₀) := Real.log_pos h4r_gt1
    dsimp [Δ]; linarith
  -- Choose `u_in > 0` large so `R₀ * Δ / Real.cosh u_in < gap`!
  let u_in : ℝ := max 2 (4 * R₀ * Δ / gap + 1)
  have hu_in_ge2 : 2 ≤ u_in := le_max_left _ _
  have hu_in_pos : 0 < u_in := by linarith
  have hu_in_big : 4 * R₀ * Δ / gap < u_in := by
    have h1 := le_max_right (2 : ℝ) (4 * R₀ * Δ / gap + 1)
    linarith
  -- By IVT on `[u_in, u_in + Δ]`, find `u₁ ∈ (u_in, u_in + Δ)` with `Real.cosh u₁ = (r₁ / R₀) * Real.cosh u_in`!
  have hcosh_in_pos : 0 < Real.cosh u_in := Real.cosh_pos u_in
  have hcosh_hi : (r₁ / R₀) * Real.cosh u_in < Real.cosh (u_in + Δ) := by
    have hexp_Δ : 4 * r₁ / R₀ < Real.exp Δ := by
      dsimp [Δ]
      rw [Real.exp_add, Real.exp_log (by positivity)]
      have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
      nlinarith [show 0 < 4 * r₁ / R₀ by positivity]
    have hcosh_le_exp : Real.cosh u_in ≤ Real.exp u_in := by
      rw [Real.cosh_eq]
      have h1 : Real.exp (-u_in) ≤ Real.exp u_in := Real.exp_le_exp.mpr (by linarith)
      linarith
    have hcosh_ge_half : Real.exp (u_in + Δ) / 2 < Real.cosh (u_in + Δ) := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-(u_in + Δ))]
    rw [Real.exp_add] at hcosh_ge_half
    have h1 : (r₁ / R₀) * Real.cosh u_in ≤ (r₁ / R₀) * Real.exp u_in :=
      mul_le_mul_of_nonneg_left hcosh_le_exp (by positivity)
    have h2 : (r₁ / R₀) * Real.exp u_in < Real.exp u_in * Real.exp Δ / 2 := by
      have hmul := mul_lt_mul_of_pos_left hexp_Δ (half_pos (Real.exp_pos u_in))
      have hsimp1 : Real.exp u_in / 2 * (4 * r₁ / R₀) = 2 * ((r₁ / R₀) * Real.exp u_in) := by ring
      have hsimp2 : Real.exp u_in / 2 * Real.exp Δ = Real.exp u_in * Real.exp Δ / 2 := by ring
      linarith [hmul, hsimp1, hsimp2, mul_pos (Real.exp_pos u_in) (show 0 < r₁ / R₀ by positivity)]
    linarith
  have hcosh_lo : Real.cosh u_in < (r₁ / R₀) * Real.cosh u_in := by
    have hgt1 : 1 < r₁ / R₀ := (one_lt_div hR₀).mpr hr₁_gt
    nlinarith
  obtain ⟨u₁, hu₁_Icc, hu₁_eq⟩ := intermediate_value_Icc (show u_in ≤ u_in + Δ by linarith)
    Real.continuous_cosh.continuousOn ⟨hcosh_lo.le, hcosh_hi.le⟩
  have hu₁_gt : u_in < u₁ := lt_of_le_of_ne hu₁_Icc.1 fun heq => by rw [← heq] at hu₁_eq; linarith
  have hu₁_lt : u₁ < u_in + Δ := lt_of_le_of_ne hu₁_Icc.2 fun heq => by rw [heq] at hu₁_eq; linarith
  -- Set `t₀ := R₀ / Real.cosh u_in > 0` and `U₀ := u_in + (δ / 2) / t₀`!
  let t₀ : ℝ := R₀ / Real.cosh u_in
  have ht₀_pos : 0 < t₀ := div_pos hR₀ hcosh_in_pos
  have ht₀_cosh_in : t₀ * Real.cosh u_in = R₀ := div_mul_cancel₀ R₀ hcosh_in_pos.ne'
  have ht₀_cosh_u1 : t₀ * Real.cosh u₁ = r₁ := by
    rw [hu₁_eq]; dsimp [t₀]; field_simp [hR₀.ne', hcosh_in_pos.ne']
  have ht₀_drop_lt : t₀ * (u₁ - u_in) < gap := by
    have hcs : u_in ^ 2 / 4 < Real.cosh u_in := cosh_gt_quarter_sq_9g hu_in_pos.le
    have hmul : t₀ * (u₁ - u_in) < R₀ * Δ / Real.cosh u_in := by
      have h1 : u₁ - u_in < Δ := by linarith
      have h2 := mul_lt_mul_of_pos_left h1 ht₀_pos
      have heq : t₀ * Δ = R₀ * Δ / Real.cosh u_in := by dsimp [t₀]; ring
      linarith
    have h3 : R₀ * Δ / Real.cosh u_in < gap := by
      rw [div_lt_iff₀ hcosh_in_pos]
      have h4 : 4 * R₀ * Δ < u_in * gap := (div_lt_iff₀ hgap_pos).mp hu_in_big
      have hu2 : 1 ≤ u_in := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hu2 (show 0 ≤ u_in * gap by positivity)]
    linarith
  let U₀ : ℝ := u_in + (δ / 2) / t₀
  have hU₀_gt : u₁ < U₀ := by
    dsimp [U₀]
    have h1 : u₁ - u_in < (δ / 2) / t₀ := by
      rw [lt_div_iff₀ ht₀_pos]
      have hdrop : t₀ * (u₁ - u_in) < gap := ht₀_drop_lt
      dsimp [gap] at hdrop
      linarith
    linarith
  -- Define the vertically translated downward catenoid family `G(h, z)` on `z.re ∈ [-U₀, -u_in]`!
  let G : ℝ × ℂ → Fin 3 → ℝ := fun p =>
    ![0, 0, c₁ + p.1 + t₀ * u_in] + t₀ • standardCatenoid p.2
  let G_E : ℝ × ℂ → E3 := fun p => coordinateToEuclidean (G p)
  have hG_height (h : ℝ) (z : ℂ) : (G_E (h, z)) 2 = c₁ + h + t₀ * (z.re + u_in) := by
    have hcat2 : standardCatenoid z 2 = z.re := (standardCatenoid_radius_height z).2
    change (c₁ + h + t₀ * u_in) + t₀ * standardCatenoid z 2 = c₁ + h + t₀ * (z.re + u_in)
    rw [hcat2]; ring
  have hG_rad_sq (h : ℝ) (z : ℂ) : (G_E (h, z)) 0 ^ 2 + (G_E (h, z)) 1 ^ 2 = (t₀ * Real.cosh z.re) ^ 2 := by
    have hcat_r := (standardCatenoid_radius_height z).1
    have h0 : (G_E (h, z)) 0 = t₀ * standardCatenoid z 0 := by
      change (0 : ℝ) + t₀ * standardCatenoid z 0 = _; ring
    have h1 : (G_E (h, z)) 1 = t₀ * standardCatenoid z 1 := by
      change (0 : ℝ) + t₀ * standardCatenoid z 1 = _; ring
    rw [h0, h1]
    calc (t₀ * standardCatenoid z 0) ^ 2 + (t₀ * standardCatenoid z 1) ^ 2
        = t₀ ^ 2 * (standardCatenoid z 0 ^ 2 + standardCatenoid z 1 ^ 2) := by ring
      _ = t₀ ^ 2 * Real.cosh z.re ^ 2 := by rw [hcat_r]
      _ = (t₀ * Real.cosh z.re) ^ 2 := by ring
  have hG_rad (h : ℝ) (z : ℂ) : Real.sqrt ((G_E (h, z)) 0 ^ 2 + (G_E (h, z)) 1 ^ 2) = t₀ * Real.cosh z.re := by
    rw [hG_rad_sq, Real.sqrt_sq (mul_nonneg ht₀_pos.le (Real.cosh_pos _).le)]
  have hG_periodic (h : ℝ) (z : ℂ) (k : ℤ) :
      G_E (h, z + ((k : ℝ) * (2 * Real.pi) : ℂ) * I) = G_E (h, z) := by
    dsimp only [G_E, G]; rw [standardCatenoid_periodic_im_9g]
  let K : Set ℂ := {z : ℂ | z.re ∈ Icc (-U₀) (-u_in) ∧ z.im ∈ Icc 0 (2 * Real.pi)}
  have hK_comp : IsCompact K := by
    have heq : K = Complex.equivRealProdCLM.symm '' (Icc (-U₀) (-u_in) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
      ext z; constructor
      · intro hz; exact ⟨(z.re, z.im), hz, by apply Complex.ext <;> simp⟩
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact ⟨by simpa using ha, by simpa using hb⟩
    rw [heq]; exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  -- Boundary disjointness (1): `h = 0` avoids `F` on `K`!
  have hdisj_h0 : ∀ z ∈ K, G_E (0, z) ∉ F := by
    intro z hz hmem
    have hge_c1 := hF_ge _ hmem
    rw [hG_height] at hge_c1
    have hre_le : z.re ≤ -u_in := hz.1.2
    rcases eq_or_lt_of_le hre_le with heq | hlt
    · have hrad : (G_E (0, z)) 0 ^ 2 + (G_E (0, z)) 1 ^ 2 = R₀ ^ 2 := by
        rw [hG_rad_sq, heq, Real.cosh_neg, ht₀_cosh_in]
      have hht : (G_E (0, z)) 2 = c₁ := by rw [hG_height, heq]; ring
      exact hcyl _ hmem hrad (by linarith) (by linarith)
    · nlinarith [ht₀_pos]
  -- Boundary disjointness (2): inner boundary `z.re = -u_in` avoids `F` for all `h ∈ [0, δ / 2]`!
  have hdisj_inner : ∀ h ∈ Icc (0 : ℝ) (δ / 2), ∀ z : ℂ, z.re = -u_in → G_E (h, z) ∉ F := by
    intro h hh z hz hmem
    have hrad : (G_E (h, z)) 0 ^ 2 + (G_E (h, z)) 1 ^ 2 = R₀ ^ 2 := by
      rw [hG_rad_sq, hz, Real.cosh_neg, ht₀_cosh_in]
    have hht : (G_E (h, z)) 2 = c₁ + h := by rw [hG_height, hz]; ring
    exact hcyl _ hmem hrad (by linarith [hh.1]) (by linarith [hh.2])
  -- Boundary disjointness (3): outer boundary `z.re = -U₀` avoids `F` for all `h ∈ [0, δ / 2]`!
  have hdisj_outer : ∀ h ∈ Icc (0 : ℝ) (δ / 2), ∀ z : ℂ, z.re = -U₀ → G_E (h, z) ∉ F := by
    intro h hh z hz hmem
    have hge_c1 := hF_ge _ hmem
    have hht : (G_E (h, z)) 2 = c₁ + h - δ / 2 := by
      rw [hG_height, hz]
      have h1 : t₀ * (-U₀ + u_in) = -(δ / 2) := by
        dsimp [U₀]; field_simp [ht₀_pos.ne']; ring
      linarith
    rcases eq_or_lt_of_le hh.2 with rfl | hlt
    · have hht_eq : (G_E (δ / 2, z)) 2 = c₁ := by linarith
      have hrad_lt := houter_plane _ hmem hht_eq
      rw [hG_rad, hz, Real.cosh_neg] at hrad_lt
      have hcosh_gt : Real.cosh u_in < Real.cosh U₀ :=
        Real.cosh_strictMonoOn (by simp [hu_in_pos.le]) (by simp; linarith) (by linarith)
      have : R₀ < t₀ * Real.cosh U₀ := by rw [← ht₀_cosh_in]; exact mul_lt_mul_of_pos_left hcosh_gt ht₀_pos
      linarith
    · linarith
  -- Hit `p₁ ∈ F` at `(h_star, z_star)` with `h_star ∈ (0, δ / 2)` and `z_star ∈ K`!
  obtain ⟨θ₁, hθ₁_mem, hθ₁_cos, hθ₁_sin⟩ :=
    exists_angle_in_Icc_two_pi_9g (p₁ 0) (p₁ 1) (by nlinarith [sq_pos_of_pos hr₁_pos, Real.sq_sqrt (show 0 ≤ p₁ 0 ^ 2 + p₁ 1 ^ 2 by positivity)])
  let z_star : ℂ := ⟨-u₁, θ₁⟩
  let h_star : ℝ := v + t₀ * (u₁ - u_in)
  have hz_star_K : z_star ∈ K := ⟨⟨by linarith, by linarith⟩, hθ₁_mem⟩
  have hh_star_mem : h_star ∈ Icc (0 : ℝ) (δ / 2) := ⟨by nlinarith [hv_pos, ht₀_pos, hu₁_gt], by dsimp [h_star, gap] at *; linarith⟩
  have hG_star : G_E (h_star, z_star) = p₁ := by
    apply PiLp.ext; intro idx
    change (![0, 0, c₁ + h_star + t₀ * u_in] + t₀ • standardCatenoid z_star) idx = p₁.ofLp idx
    rw [standardCatenoid_coordinates]
    fin_cases idx
    · change 0 + t₀ * (Real.cosh (-u₁) * Real.cos θ₁) = p₁ 0
      rw [zero_add, Real.cosh_neg, ← mul_assoc, ht₀_cosh_u1]; exact hθ₁_cos
    · change 0 + t₀ * (Real.cosh (-u₁) * Real.sin θ₁) = p₁ 1
      rw [zero_add, Real.cosh_neg, ← mul_assoc, ht₀_cosh_u1]; exact hθ₁_sin
    · change (c₁ + h_star + t₀ * u_in) + t₀ * (-u₁) = p₁ 2
      dsimp [h_star, v]; ring
  -- Take minimal hitting height `h_m ∈ (0, δ / 2]` and run `two_minimal_families_first_contact` on `Ω = (-U₀, -u_in) × ℝ`!
  have hG_E_cont : Continuous G_E := by
    have hcat_cont : Continuous standardCatenoid :=
      continuous_iff_continuousAt.mpr fun z => (standardCatenoid_regular_minimal.1 z (mem_univ _)).continuousAt
    have hvec_cont : Continuous (fun p : ℝ × ℂ => ![0, 0, c₁ + p.1 + t₀ * u_in] + t₀ • standardCatenoid p.2) := by
      refine Continuous.add ?_ ((hcat_cont.comp continuous_snd).const_smul t₀)
      refine continuous_pi fun j => ?_
      fin_cases j
      · exact continuous_const
      · exact continuous_const
      · exact (continuous_const.add continuous_fst).add continuous_const
    exact coordinateToEuclidean.continuous.comp hvec_cont
  let S_pair : Set (ℝ × ℂ) := (Icc (0 : ℝ) (δ / 2) ×ˢ K) ∩ G_E ⁻¹' F
  have hS_pair_comp : IsCompact S_pair := (isCompact_Icc.prod hK_comp).inter_right (hF_closed.preimage hG_E_cont)
  let H_hit : Set ℝ := Prod.fst '' S_pair
  have hH_hit_comp : IsCompact H_hit := hS_pair_comp.image continuous_fst
  have hH_hit_ne : H_hit.Nonempty :=
    ⟨h_star, ⟨(h_star, z_star), ⟨⟨hh_star_mem, hz_star_K⟩, by change G_E (h_star, z_star) ∈ F; rwa [hG_star]⟩, rfl⟩⟩
  let h_min : ℝ := sInf H_hit
  have hh_min_mem : h_min ∈ H_hit := hH_hit_comp.isClosed.csInf_mem hH_hit_ne hH_hit_comp.bddBelow
  obtain ⟨⟨h_m, z_min⟩, ⟨⟨hh_m_Icc, hz_min_K⟩, hz_min_F⟩, hh_m_eq⟩ := hh_min_mem
  dsimp only at hh_m_eq
  have hh_min_pos : 0 < h_m := lt_of_le_of_ne hh_m_Icc.1 fun h0 => hdisj_h0 z_min hz_min_K (by simpa [← h0] using hz_min_F)
  have hz_min_re_gt : -U₀ < z_min.re := lt_of_le_of_ne hz_min_K.1.1 fun heq => hdisj_outer h_m hh_m_Icc z_min heq.symm hz_min_F
  have hz_min_re_lt : z_min.re < -u_in := lt_of_le_of_ne hz_min_K.1.2 fun heq => hdisj_inner h_m hh_m_Icc z_min heq hz_min_F
  let Ω : Set ℂ := {w : ℂ | -U₀ < w.re ∧ w.re < -u_in}
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  have hΩ_conn : IsPreconnected Ω := by
    apply Convex.isPreconnected
    intro a₁ ha₁ a₂ ha₂ u₁' u₂' hu₁' hu₂' hsum
    change -U₀ < (u₁' • a₁ + u₂' • a₂).re ∧ (u₁' • a₁ + u₂' • a₂).re < -u_in
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    constructor
    · rcases eq_or_lt_of_le hu₁' with rfl | hpos
      · have h1 : u₂' = 1 := by linarith
        subst h1; linarith [ha₂.1]
      · nlinarith [ha₁.1, ha₂.1]
    · rcases eq_or_lt_of_le hu₁' with rfl | hpos
      · have h1 : u₂' = 1 := by linarith
        subst h1; linarith [ha₂.2]
      · nlinarith [ha₁.2, ha₂.2]
  have hstrip_disj : ∀ s : ℝ, 0 ≤ s → s < h_m → ∀ w ∈ Ω, G_E (s, w) ∉ F := by
    intro s hs0 hs_lt w hw hmem
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    let k : ℤ := ⌊w.im / (2 * Real.pi)⌋
    let w' : ℂ := w + ((-(k : ℝ)) * (2 * Real.pi) : ℂ) * I
    have hw'_re : w'.re = w.re := by simp [w']
    have hw'_im : w'.im = w.im - (k : ℝ) * (2 * Real.pi) := by simp [w']; ring
    have hw'_K : w' ∈ K := by
      refine ⟨⟨by linarith [hw'_re, hw.1], by linarith [hw'_re, hw.2]⟩, ?_⟩
      rw [hw'_im]
      have h1 := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (w.im / (2 * Real.pi)))
      have h2 := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (w.im / (2 * Real.pi)))
      exact ⟨by linarith, by linarith⟩
    have hG_eq : G_E (s, w') = G_E (s, w) := by simpa [w'] using hG_periodic s w (-k)
    have hs_Icc : s ∈ Icc (0 : ℝ) (δ / 2) := ⟨hs0, le_trans hs_lt.le hh_m_Icc.2⟩
    have hs_hit : s ∈ H_hit := ⟨(s, w'), ⟨⟨hs_Icc, hw'_K⟩, by change G_E (s, w') ∈ F; rwa [hG_eq]⟩, rfl⟩
    have hle : h_m ≤ s := hh_m_eq.symm ▸ csInf_le hH_hit_comp.bddBelow hs_hit
    exact hle.not_gt hs_lt
  have hG_analytic (s : ℝ) (w : ℂ) : AnalyticAt ℝ G (s, w) := by
    let L_s : (ℝ × ℂ) →L[ℝ] (Fin 3 → ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (![0, 0, 1] : Fin 3 → ℝ)
    have hG_eq : G = fun p : ℝ × ℂ => ![0, 0, c₁ + t₀ * u_in] + (L_s p + t₀ • standardCatenoid p.2) := by
      funext p; ext j; fin_cases j <;> simp [G, L_s]; ring
    rw [hG_eq]
    have hcat_an : AnalyticAt ℝ (fun p : ℝ × ℂ => t₀ • standardCatenoid p.2) (s, w) := by
      have h1 : AnalyticAt ℝ (standardCatenoid ∘ fun p : ℝ × ℂ => p.2) (s, w) :=
        (standardCatenoid_regular_minimal.1 w (mem_univ _)).comp
          (x := (s, w)) (g := standardCatenoid) (f := fun p : ℝ × ℂ => p.2)
          ((ContinuousLinearMap.snd ℝ ℝ ℂ).analyticAt (s, w))
      let M_smul : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := t₀ • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)
      exact (M_smul.analyticAt _).comp h1
    exact analyticAt_const.add ((L_s.analyticAt (s, w)).add hcat_an)
  have hG_slice_data (s : ℝ) (w : ℂ) :
      (∀ j, HarmonicAt (fun u => G (s, u) j) w) ∧
      ConformalCoordinateDerivatives (fun u => G (s, u)) w ∧
      Injective (fderiv ℝ (fun u => G (s, u)) w) := by
    obtain ⟨hcat_h, hcat_c, hcat_i⟩ := scaled_catenoid_minimal_data ht₀_pos.ne' w
    have hcat_diff : DifferentiableAt ℝ (fun u : ℂ => t₀ • standardCatenoid u) w :=
      ((standardCatenoid_regular_minimal.1 w (mem_univ _)).differentiableAt).const_smul t₀
    have hfd_eq : fderiv ℝ (fun u => G (s, u)) w = fderiv ℝ (fun u => t₀ • standardCatenoid u) w :=
      (hcat_diff.hasFDerivAt.const_add (![0, 0, c₁ + s + t₀ * u_in] : Fin 3 → ℝ)).fderiv
    refine ⟨fun j => ?_, ?_, ?_⟩
    · have hslice_j : (fun u : ℂ => G (s, u) j) =
          fun u => (![0, 0, c₁ + s + t₀ * u_in] : Fin 3 → ℝ) j + (t₀ • standardCatenoid u) j := rfl
      rw [hslice_j]
      exact (harmonicAt_const (c := (![0, 0, c₁ + s + t₀ * u_in] : Fin 3 → ℝ) j)).add
        (hcat_h.comp_CLM (ContinuousLinearMap.proj j))
    · have hdiff_G : DifferentiableAt ℝ (fun u => G (s, u)) w :=
        hcat_diff.const_add (![0, 0, c₁ + s + t₀ * u_in] : Fin 3 → ℝ)
      have horig := (conformalCoordinateDerivatives_iff_dot hcat_diff).mp hcat_c
      apply (conformalCoordinateDerivatives_iff_dot hdiff_G).mpr
      rw [hfd_eq]; exact horig
    · rw [hfd_eq]; exact hcat_i
  -- Every point `G_E (h_m, w) ∈ F` with `w ∈ Ω` has `r > R₀`, hence `y 2 > c₁`, hence lies in `A.leaf x ⊆ L \ S`!
  let Z : Set ℂ := {w ∈ Ω | G_E (h_m, w) ∈ F}
  have hZ_open : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]
    intro w ⟨hw_Ω, hw_F⟩
    let q : E3 := G_E (h_m, w)
    have hq_rad_gt : R₀ < Real.sqrt (q 0 ^ 2 + q 1 ^ 2) := by
      dsimp only [q]; rw [hG_rad]
      have h1 : u_in < -w.re := by linarith [hw_Ω.2]
      have hcosh_gt : Real.cosh u_in < Real.cosh (-w.re) :=
        Real.cosh_strictMonoOn (by simp [hu_in_pos.le]) (by simp; linarith) h1
      rw [Real.cosh_neg] at hcosh_gt
      rw [← ht₀_cosh_in]; exact mul_lt_mul_of_pos_left hcosh_gt ht₀_pos
    have hq_gt : c₁ < q 2 := lt_of_le_of_ne (hF_ge q hw_F) fun heq =>
      (houter_plane q hw_F heq.symm).not_gt hq_rad_gt
    have hq_leaf : q ∈ A.leaf x := hclosed_above ▸ ⟨hw_F, hq_gt⟩
    have hq_reg : q ∈ L \ S := A.leaf_subset_regular hx hq_leaf
    let P := A.patches q hq_reg
    obtain ⟨r_p, hr_p_pos, _, _, hP_leaf⟩ := A.leaf_contains_patch_nbhd hq_reg (A.mem_leaf_self q) P
    have hsame_leaf : A.leaf q = A.leaf x :=
      (A.leaf_eq_or_disjoint q x).resolve_right (Set.not_disjoint_iff.mpr ⟨q, A.mem_leaf_self q, hq_leaf⟩)
    have hP_in_F : ∀ u ∈ ball (0 : ℂ) r_p, coordinateToEuclidean (P.position u) ∈ F :=
      fun u hu => subset_closure (hsame_leaf ▸ (hP_leaf u hu).1)
    have hmeet : G (h_m, w) = P.position 0 := by
      have h1 := congrArg surfaceCartesianEquiv P.center.symm
      simpa only [q, G_E, surfaceCartesian_toEuclidean] using h1
    have hGb_an : AnalyticAt ℝ (fun p : ℝ × ℂ => P.position p.2) (h_m, 0) :=
      (P.analytic 0 (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4096))).comp
        (x := (h_m, 0)) (g := P.position) (f := fun p : ℝ × ℂ => p.2)
        ((ContinuousLinearMap.snd ℝ ℝ ℂ).analyticAt (h_m, 0))
    have hP_hc : ∀ᶠ u in 𝓝 (0 : ℂ),
        (∀ j, HarmonicAt (fun v => P.position v j) u) ∧ ConformalCoordinateDerivatives P.position u := by
      filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4096)] with u hu
      exact ⟨fun j => (P.harmonic u hu).comp_CLM (ContinuousLinearMap.proj j), P.conformal u hu⟩
    have hsep : ∃ᶠ s in 𝓝 h_m, ∀ w' ∈ Ω, ∀ u ∈ ball (0 : ℂ) r_p, G (s, w') ≠ P.position u := by
      have hfreq : ∃ᶠ s in 𝓝 h_m, s < h_m ∧ 0 < s :=
        (frequently_lt_nhds h_m).and_eventually (isOpen_Ioi.mem_nhds hh_min_pos)
      refine hfreq.mono ?_
      rintro s ⟨hs_lt, hs_pos⟩ w' hw' u hu heq
      have hE : G_E (s, w') = coordinateToEuclidean (P.position u) := congrArg coordinateToEuclidean heq
      exact hstrip_disj s hs_pos.le hs_lt w' hw' (hE.symm ▸ hP_in_F u hu)
    have hcoinc := two_minimal_families_first_contact
      (F := G) (G := fun p : ℝ × ℂ => P.position p.2) (t := h_m) (a := w) (b := 0)
      hmeet (hG_analytic h_m w) hGb_an
      (Eventually.of_forall fun u => ⟨(hG_slice_data h_m u).1, (hG_slice_data h_m u).2.1⟩)
      hP_hc (hG_slice_data h_m w).2.2 (P.regular 0 (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4096)))
      (hΩ_open.mem_nhds hw_Ω) (ball_mem_nhds 0 hr_p_pos) hsep
    filter_upwards [hΩ_open.mem_nhds hw_Ω, hcoinc] with w' hw'_Ω ⟨u, hu, heq⟩
    refine ⟨hw'_Ω, ?_⟩
    have hE : G_E (h_m, w') = coordinateToEuclidean (P.position u) := congrArg coordinateToEuclidean heq.symm
    rw [hE]; exact hP_in_F u hu
  have hZ_compl_open : IsOpen {w ∈ Ω | G_E (h_m, w) ∉ F} :=
    hΩ_open.inter ((hF_closed.isOpen_compl).preimage (hG_E_cont.comp (continuous_const.prodMk continuous_id)))
  have hΩ_sub_Z : Ω ⊆ Z := by
    intro w hw_Ω; by_contra hnot
    have hsub : Ω ⊆ Z ∪ {u ∈ Ω | G_E (h_m, u) ∉ F} := fun u hu => by
      by_cases h : G_E (h_m, u) ∈ F
      · exact Or.inl ⟨hu, h⟩
      · exact Or.inr ⟨hu, h⟩
    obtain ⟨u, _, hu₁, hu₂⟩ := hΩ_conn Z {u ∈ Ω | G_E (h_m, u) ∉ F} hZ_open hZ_compl_open hsub
      ⟨z_min, ⟨hz_min_re_gt, hz_min_re_lt⟩, ⟨hz_min_re_gt, hz_min_re_lt⟩, hz_min_F⟩
      ⟨w, hw_Ω, hw_Ω, fun hmem => hnot ⟨hw_Ω, hmem⟩⟩
    exact hu₂.2 hu₁.2
  -- Limit along `(-u_in - (U₀ - u_in)/(k + 2) : ℂ) → -u_in` hits the inner boundary `{z.re = -u_in}` inside `F`!
  let seq : ℕ → ℂ := fun k => (((-u_in) - (U₀ - u_in) / ((k : ℝ) + 2) : ℝ) : ℂ)
  have hU_diff_pos : 0 < U₀ - u_in := by linarith
  have hseq_mem : ∀ k : ℕ, G_E (h_m, seq k) ∈ F := fun k => by
    have hre : (seq k).re = -u_in - (U₀ - u_in) / ((k : ℝ) + 2) := Complex.ofReal_re _
    have hlt : (U₀ - u_in) / ((k : ℝ) + 2) < U₀ - u_in := by
      rw [div_lt_iff₀ (by positivity)]
      have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith
    have hpos : 0 < (U₀ - u_in) / ((k : ℝ) + 2) := by positivity
    exact (hΩ_sub_Z ⟨by linarith [hre, hlt], by linarith [hre, hpos]⟩).2
  have hseq_tendsto : Tendsto seq atTop (𝓝 ((-u_in : ℝ) : ℂ)) := by
    have hr : Tendsto (fun k : ℕ => -u_in - (U₀ - u_in) / ((k : ℝ) + 2)) atTop (𝓝 (-u_in - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [sub_zero] at hr
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hr
  have hin_F : G_E (h_m, ((-u_in : ℝ) : ℂ)) ∈ F :=
    hF_closed.mem_of_tendsto ((hG_E_cont.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp hseq_tendsto)
      (Eventually.of_forall hseq_mem)
  exact hdisj_inner h_m hh_m_Icc ((-u_in : ℝ) : ℂ) (Complex.ofReal_re _) hin_F

/-! ### Part 4: Upper-Halfspace Exclusion of Subcase (a) (Forced Boundary Plane Accumulation) -/

/-- **Upper-Halfspace Single-Sheet Exclusion of Subcase (a)**:
suppose `c₁ ≥ 0`, `IsFlatBlowdownPlane A e₃ c₁`, `S ∩ {y | c₁ < y 2} = ∅`,
`S ∩ {y | y 2 = c₁} ⊆ {![0, 0, c₁]}`, and **no** point in `L ∩ {y | c₁ < y 2}` is double-sheeted
(which follows immediately from `PaperAffineHalfspaceDoubleLeafPlane` whenever no horizontal flat
plane exists above `c₁`). Then the vertical-axis leaf `Λ_axis := A.leaf ![0, 0, c₁ + 1]`
**must** accumulate on `{y | y 2 = c₁} \ {![0, 0, c₁]}`! -/
theorem upper_halfspace_axis_leaf_accumulates_on_boundary_plane
    {s : PaperSurface}
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {a : ℕ → ℝ} (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {N : s.carrier → E3} (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hflat : IsFlatBlowdownPlane A e3 c₁)
    (hS_above : ∀ y ∈ S, y 2 ≤ c₁)
    (hsingle_above : ∀ y ∈ L, c₁ < y 2 → ¬HasDoubleNormalSheets s N a l S L y) :
    (closure (A.leaf (coordinateToEuclidean ![0, 0, c₁ + 1])) ∩
      ({y : E3 | y 2 = c₁} \ {coordinateToEuclidean ![0, 0, c₁]})).Nonempty := by
  classical
  -- Step 1: Every point `![0, 0, t]` (`t > c₁`) belongs to `L \ S`, and the whole vertical ray lies in `Λ_axis`!
  have haxis_in_L (t : ℝ) : coordinateToEuclidean ![0, 0, t] ∈ L := by
    by_contra hnotL
    obtain ⟨V, hV, hout⟩ := outside _ hnotL
    obtain ⟨n, hno⟩ := hout.exists
    obtain ⟨q, hq⟩ := vertical (t / a n)
    apply hno q
    have heq : a n • coordinateToEuclidean (s.position q) = coordinateToEuclidean ![0, 0, t] := by
      rw [hq]; apply PiLp.ext; intro i; fin_cases i
      · change a n * 0 = 0; ring
      · change a n * 0 = 0; ring
      · change a n * (t / a n) = t; field_simp [(A.positive n).ne']
    rw [heq]; exact mem_of_mem_nhds hV
  let x_seed : E3 := coordinateToEuclidean ![0, 0, c₁ + 1]
  have hx_seed_reg : x_seed ∈ L \ S :=
    ⟨haxis_in_L (c₁ + 1), fun hS => by have := hS_above _ hS; change c₁ + 1 ≤ c₁ at this; linarith⟩
  have hU_open : IsOpen {y : E3 | c₁ < y 2} :=
    isOpen_lt continuous_const ((continuous_apply 2).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous)
  have habove : ∀ y ∈ A.leaf x_seed, c₁ < y 2 := fun y hy => by
    have h1 := regular_leaf_strictly_above_flat_plane A hflat hx_seed_reg
      (by rw [inner_e3_9g]; change c₁ < c₁ + 1; linarith) y hy
    rwa [inner_e3_9g] at h1
  have hclosed_above : closure (A.leaf x_seed) ∩ {y : E3 | c₁ < y 2} = A.leaf x_seed := by
    have h1 := single_sheet_leaf_closed_in_regular_open_set hfiner A regular hits outside
      hN_cont hN_unit hN_perp hU_open (fun y hy hS => (hS_above y hS).not_gt hy)
      (fun y hy => hsingle_above y hy.1 hy.2) ⟨hx_seed_reg.1, by change c₁ < c₁ + 1; linarith⟩
    rw [h1]
    exact inter_eq_left.mpr habove
  have hray_in_leaf : ∀ t : ℝ, c₁ < t → coordinateToEuclidean ![0, 0, t] ∈ A.leaf x_seed := by
    let γ : ℝ → E3 := fun t => coordinateToEuclidean ![0, 0, t]
    have hγ_cont : Continuous γ :=
      coordinateToEuclidean.continuous.comp (continuous_pi fun j => by
        fin_cases j
        · exact continuous_const
        · exact continuous_const
        · exact continuous_id)
    let J₁ : Set ℝ := {t ∈ Ioi c₁ | γ t ∈ A.leaf x_seed}
    let J₂ : Set ℝ := {t ∈ Ioi c₁ | γ t ∉ A.leaf x_seed}
    have hJ₁_open : IsOpen J₁ := by
      rw [isOpen_iff_mem_nhds]
      intro t ⟨ht_gt, ht_leaf⟩
      have ht_reg : γ t ∈ L \ S := A.leaf_subset_regular hx_seed_reg ht_leaf
      obtain ⟨Q, d, ρ, _, _, hρ_pos, hcover, hQ_leaf, _⟩ :=
        raw_no_double_sheets_isolates_one_compact_regular_plaque hfiner A ht_reg
          (regular (γ t) ht_reg.2) hits outside N hN_cont hN_unit hN_perp
          (hsingle_above (γ t) ht_reg.1 ht_gt)
      have hsame : A.leaf (γ t) = A.leaf x_seed :=
        (A.leaf_eq_or_disjoint _ _).resolve_right (Set.not_disjoint_iff.mpr ⟨γ t, A.mem_leaf_self _, ht_leaf⟩)
      filter_upwards [isOpen_Ioi.mem_nhds ht_gt, hγ_cont.continuousAt.preimage_mem_nhds (ball_mem_nhds (γ t) hρ_pos)] with t' ht' hball
      exact ⟨ht', hsame ▸ hQ_leaf (hcover ⟨haxis_in_L t', hball⟩)⟩
    have hJ₂_open : IsOpen J₂ := by
      have heq : J₂ = Ioi c₁ ∩ γ ⁻¹' (closure (A.leaf x_seed))ᶜ := by
        ext t; constructor
        · rintro ⟨ht_gt, ht_not⟩
          exact ⟨ht_gt, fun hcl => ht_not (hclosed_above ▸ ⟨hcl, ht_gt⟩)⟩
        · rintro ⟨ht_gt, ht_notcl⟩
          exact ⟨ht_gt, fun hleaf => ht_notcl (subset_closure hleaf)⟩
      rw [heq]; exact isOpen_Ioi.inter (isClosed_closure.isOpen_compl.preimage hγ_cont)
    intro t ht
    by_contra hnot
    obtain ⟨t', _, ht'1, ht'2⟩ := isPreconnected_Ioi J₁ J₂ hJ₁_open hJ₂_open
      (fun s hs => by by_cases h : γ s ∈ A.leaf x_seed; exact Or.inl ⟨hs, h⟩; exact Or.inr ⟨hs, h⟩)
      ⟨c₁ + 1, by change c₁ < c₁ + 1; linarith, by change c₁ < c₁ + 1; linarith, A.mem_leaf_self x_seed⟩ ⟨t, ht, ht, hnot⟩
    exact ht'2.2 ht'1.2
  -- Step 2: Assume for contradiction `closure Λ_axis ∩ ({y 2 = c₁} \ {![0, 0, c₁]}) = ∅`!
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have houter_plane : ∀ y ∈ closure (A.leaf x_seed), y 2 = c₁ → Real.sqrt (y 0 ^ 2 + y 1 ^ 2) < 1 := by
    intro y hy_cl hy2
    have hy_eq : y = coordinateToEuclidean ![0, 0, c₁] := by
      by_contra hne
      have hmem : y ∈ closure (A.leaf x_seed) ∩ ({w : E3 | w 2 = c₁} \ {coordinateToEuclidean ![0, 0, c₁]}) :=
        ⟨hy_cl, hy2, hne⟩
      rw [hempty] at hmem; exact hmem
    rw [hy_eq]; change Real.sqrt (0 ^ 2 + 0 ^ 2) < 1; norm_num
  -- Compact circle `C₁ := {y | y 0 ^ 2 + y 1 ^ 2 = 1 ∧ y 2 = c₁}` avoids `closure Λ_axis` → find `δ ∈ (0, 1)`!
  let C₁ : Set E3 := {y : E3 | y 0 ^ 2 + y 1 ^ 2 = 1 ∧ y 2 = c₁}
  have hC₁_comp : IsCompact C₁ := by
    have heq : C₁ = (fun θ : ℝ => coordinateToEuclidean ![Real.cos θ, Real.sin θ, c₁]) '' Icc 0 (2 * Real.pi) := by
      ext y; constructor
      · rintro ⟨hr, hz⟩
        obtain ⟨θ, hθ, hcos, hsin⟩ := exists_angle_in_Icc_two_pi_9g (y 0) (y 1) (by linarith)
        rw [hr, Real.sqrt_one, one_mul] at hcos hsin
        refine ⟨θ, hθ, ?_⟩
        apply PiLp.ext; intro j; fin_cases j <;> simp [hcos, hsin, hz]
      · rintro ⟨θ, _, rfl⟩
        refine ⟨?_, rfl⟩
        change Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1
        exact Real.cos_sq_add_sin_sq θ
    rw [heq]
    exact isCompact_Icc.image (coordinateToEuclidean.continuous.comp (continuous_pi fun j => by
      fin_cases j
      · exact Real.continuous_cos
      · exact Real.continuous_sin
      · exact continuous_const))
  have hC₁_disj : ∀ y ∈ C₁, y ∉ closure (A.leaf x_seed) := fun y hy hcl => by
    have hlt := houter_plane y hcl hy.2
    rw [hy.1, Real.sqrt_one] at hlt; linarith
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ closure (A.leaf x_seed), y 0 ^ 2 + y 1 ^ 2 = 1 ^ 2 → c₁ ≤ y 2 → y 2 ≤ c₁ + δ → False := by
    by_contra hnone; push Not at hnone
    choose seq hseq_cl hseq_r hseq_lo hseq_hi using fun k : ℕ => hnone (1 / ((k : ℝ) + 1)) (by positivity)
    have hseq_bdd : ∀ k, seq k ∈ closedBall (0 : E3) (|c₁| + 3) := fun k => by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖seq k‖ ^ 2 ≤ (|c₁| + 3) ^ 2 := by
        rw [norm_sq_eq_dot_9g, dotProduct, Fin.sum_univ_three]
        have h1 : (seq k) 0 ^ 2 + (seq k) 1 ^ 2 = 1 := by simpa using hseq_r k
        have h2 : |(seq k) 2| ≤ |c₁| + 1 := by
          have hk : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
          rw [abs_le]; constructor <;> linarith [hseq_lo k, hseq_hi k, neg_abs_le c₁, le_abs_self c₁]
        have h3 : ((seq k) 2) ^ 2 ≤ (|c₁| + 1) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        change (seq k) 0 * (seq k) 0 + (seq k) 1 * (seq k) 1 + (seq k) 2 * (seq k) 2 ≤ (|c₁| + 3) ^ 2
        nlinarith [abs_nonneg c₁]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    obtain ⟨y_lim, _, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : E3) (|c₁| + 3)).tendsto_subseq hseq_bdd
    have hy_cl : y_lim ∈ closure (A.leaf x_seed) :=
      isClosed_closure.mem_of_tendsto hφ_lim (Eventually.of_forall fun k => hseq_cl (φ k))
    have hy_r : y_lim 0 ^ 2 + y_lim 1 ^ 2 = 1 := by
      have hcont : Continuous (fun y : E3 => y 0 ^ 2 + y 1 ^ 2) :=
        (((continuous_apply 0).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous).pow 2).add
          (((continuous_apply 1).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous).pow 2)
      exact tendsto_nhds_unique (hcont.continuousAt.tendsto.comp hφ_lim)
        (tendsto_const_nhds.congr fun k => by simpa using (hseq_r (φ k)).symm)
    have hy_2 : y_lim 2 = c₁ := by
      have hcont : Continuous (fun y : E3 => y 2) :=
        (continuous_apply 2).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous
      have hlim2 : Tendsto (fun k => (seq (φ k)) 2) atTop (𝓝 (y_lim 2)) := hcont.continuousAt.tendsto.comp hφ_lim
      have hhi_lim : Tendsto (fun k => c₁ + 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 (c₁ + 0)) :=
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
      rw [add_zero] at hhi_lim
      exact le_antisymm (le_of_tendsto_of_tendsto hlim2 hhi_lim (Eventually.of_forall fun k => (hseq_hi (φ k)).1))
        (ge_of_tendsto hlim2 (Eventually.of_forall fun k => hseq_lo (φ k)))
    exact hC₁_disj y_lim ⟨hy_r, hy_2⟩ hy_cl
  obtain ⟨δ, hδ_pos, hcyl⟩ := hδ_ex
  -- Step 3: Apply our Flipped Half-Catenoid Barrier to bound `Λ_axis ∩ {y 2 = c₁ + δ / 4}` inside `{r < 1}`!
  have hbound_slice := flipped_half_catenoid_excludes_exterior_slab A hx_seed_reg zero_lt_one hδ_pos
    habove hclosed_above houter_plane hcyl
  -- Step 4: Contradict `raw_single_sheet_leaf_has_no_compact_isolated_transverse_level` at `q* = ![0, 0, c₁ + δ / 4]`!
  let z₀ : ℝ := c₁ + δ / 4
  let q_star : E3 := coordinateToEuclidean ![0, 0, z₀]
  have hq_star_leaf : q_star ∈ A.leaf x_seed := hray_in_leaf z₀ (by dsimp [z₀]; linarith)
  have hq_star_reg : q_star ∈ L \ S := A.leaf_subset_regular hx_seed_reg hq_star_leaf
  let K_lvl : Set E3 := A.leaf x_seed ∩ {y : E3 | y 2 = z₀}
  have hK_closed : IsClosed K_lvl := by
    have heq : K_lvl = closure (A.leaf x_seed) ∩ {y : E3 | y 2 = z₀} := by
      ext y; constructor
      · rintro ⟨hy, hz⟩; exact ⟨subset_closure hy, hz⟩
      · rintro ⟨hcl, hz⟩
        exact ⟨hclosed_above ▸ ⟨hcl, by change c₁ < y 2; rw [hz]; dsimp [z₀]; linarith⟩, hz⟩
    rw [heq]
    exact isClosed_closure.inter (isClosed_eq ((continuous_apply 2).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous) continuous_const)
  have hK_bdd : K_lvl ⊆ closedBall (0 : E3) (|z₀| + 2) := by
    rintro y ⟨hy_leaf, hy_z⟩
    rw [mem_closedBall_zero_iff]
    have hr_lt : Real.sqrt (y 0 ^ 2 + y 1 ^ 2) < 1 :=
      hbound_slice y hy_leaf (by rw [hy_z]; dsimp [z₀]; linarith)
    have hr_sq : y 0 ^ 2 + y 1 ^ 2 < 1 := by
      have h1 := pow_lt_pow_left₀ hr_lt (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity), one_pow] at h1
    have hsq : ‖y‖ ^ 2 ≤ (|z₀| + 2) ^ 2 := by
      rw [norm_sq_eq_dot_9g, dotProduct, Fin.sum_univ_three]
      have hz2 : y 2 = z₀ := hy_z
      change y 0 * y 0 + y 1 * y 1 + y 2 * y 2 ≤ (|z₀| + 2) ^ 2
      rw [hz2]; nlinarith [abs_nonneg z₀, sq_abs z₀]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hK_comp : IsCompact K_lvl := (isCompact_closedBall (0 : E3) (|z₀| + 2)).of_isClosed_subset hK_closed hK_bdd
  have hK_reg : K_lvl ⊆ L \ S := fun y hy => A.leaf_subset_regular hx_seed_reg hy.1
  have hK_away0 : (0 : E3) ∉ K_lvl := fun h0 => by
    have hz : (0 : E3) 2 = z₀ := h0.2
    change (0 : ℝ) = c₁ + δ / 4 at hz
    linarith
  have hK_single : ∀ y ∈ K_lvl, ¬HasDoubleNormalSheets s N a l S L y := fun y hy =>
    hsingle_above y (hK_reg hy).1 (habove y hy.1)
  -- Use standard frame `F_std` with height `y ↦ y 2`, transverse at `q_star` because `e₃ ∈ T_{q_star} Λ_axis`!
  let F_std : HelicoidSpatialFrame :=
    ⟨ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ), fun _ _ => rfl, 0⟩
  have hF_ht (y : E3) : blowdownFrameLinearHeight F_std y = y 2 := rfl
  -- Show `Q := A.patches q_star hq_star_reg` is transverse to `y ↦ y 2` at `0`!
  let Q := A.patches q_star hq_star_reg
  have htrans : fderiv ℝ (blowdownFrameLinearHeight F_std ∘ coordinateToEuclidean ∘ Q.position) 0 ≠ 0 := by
    intro hfd0
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4096) := mem_ball_self (by norm_num)
    have hQ_fd2 : fderiv ℝ (fun w => Q.position w 2) 0 = 0 := by
      have heq : (blowdownFrameLinearHeight F_std ∘ coordinateToEuclidean ∘ Q.position) = fun w => Q.position w 2 := by
        funext w; exact hF_ht (coordinateToEuclidean (Q.position w))
      rw [heq] at hfd0
      exact hfd0
    -- By differentiability of `Q.position` at `0` + `Q.regular 0 h0`, there exists `c₀ > 0` with
    -- `(c₀ / 2) * ‖w‖ ≤ ‖Q.position w - Q.position 0‖` near `0`, while `|Q.position w 2 - z₀| = o(‖w‖)`!
    have hQ_an := Q.analytic 0 h0
    have hQ_diff : DifferentiableAt ℝ Q.position 0 := hQ_an.differentiableAt
    have hQ2_o : (fun w : ℂ => Q.position w 2 - z₀) =o[𝓝 0] (fun w : ℂ => w) := by
      have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (2 : Fin 3)).hasFDerivAt.comp 0
        hQ_diff.hasFDerivAt).isLittleO
      have hval0 : Q.position 0 2 = z₀ := congrArg (fun v : E3 => v 2) Q.center
      have hfd_eq : ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (2 : Fin 3)).comp
          (fderiv ℝ Q.position 0)) = 0 := by
        have h2 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (2 : Fin 3)).hasFDerivAt.comp 0
          hQ_diff.hasFDerivAt).fderiv
        exact h2.symm.trans hQ_fd2
      simpa [hval0, hfd_eq] using h1
    have hlin_low : ∃ c₀ > 0, ∀ w : ℂ, c₀ * ‖w‖ ≤ ‖coordinateToEuclidean (fderiv ℝ Q.position 0 w)‖ := by
      let f_n : ℂ → ℝ := fun w => ‖coordinateToEuclidean (fderiv ℝ Q.position 0 w)‖
      have hcont_f : Continuous f_n := coordinateToEuclidean.continuous.norm.comp (fderiv ℝ Q.position 0).continuous
      have hsph_comp : IsCompact (sphere (0 : ℂ) 1) := isCompact_sphere 0 1
      have hsph_ne : (sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
      obtain ⟨w₀, hw₀_s, hw₀_min⟩ := hsph_comp.exists_isMinOn hsph_ne hcont_f.continuousOn
      have hw₀_ne : w₀ ≠ 0 := by intro h; rw [h, mem_sphere_zero_iff_norm, norm_zero] at hw₀_s; norm_num at hw₀_s
      have hc₀_pos : 0 < f_n w₀ := by
        refine norm_pos_iff.mpr fun h0' => hw₀_ne ?_
        have h1 : fderiv ℝ Q.position 0 w₀ = 0 :=
          surfaceCartesianEquiv.symm.injective (h0'.trans (map_zero coordinateToEuclidean).symm)
        exact Q.regular 0 h0 (h1.trans (map_zero _).symm)
      refine ⟨f_n w₀, hc₀_pos, fun w => ?_⟩
      by_cases hw : w = 0
      · subst hw; simp [f_n]
      · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
        have hunit : (‖w‖⁻¹ : ℝ) • w ∈ sphere (0 : ℂ) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn),
            inv_mul_cancel₀ hwn.ne']
        have hmin := hw₀_min hunit
        change ‖coordinateToEuclidean (fderiv ℝ Q.position 0 w₀)‖ ≤
          ‖coordinateToEuclidean (fderiv ℝ Q.position 0 ((‖w‖⁻¹ : ℝ) • w))‖ at hmin
        rw [map_smul, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn)] at hmin
        have hmul := mul_le_mul_of_nonneg_right hmin hwn.le
        rw [inv_mul_eq_div, div_mul_cancel₀ _ hwn.ne'] at hmul
        exact hmul
    obtain ⟨c₀, hc₀_pos, hlin_low⟩ := hlin_low
    have hQ_o := (coordinateToEuclidean.hasFDerivAt.comp 0 hQ_diff.hasFDerivAt).isLittleO
    have hev_lin : ∀ᶠ w in 𝓝 (0 : ℂ), (c₀ / 2) * ‖w‖ ≤ ‖coordinateToEuclidean (Q.position w) - q_star‖ := by
      filter_upwards [hQ_o.bound (show 0 < c₀ / 2 by positivity)] with w hw
      have h1 : ‖(coordinateToEuclidean (Q.position w) - q_star) - coordinateToEuclidean (fderiv ℝ Q.position 0 w)‖ ≤
          (c₀ / 2) * ‖w‖ := by simpa [Q.center] using hw
      have h2 : ‖coordinateToEuclidean (fderiv ℝ Q.position 0 w)‖ -
          ‖coordinateToEuclidean (Q.position w) - q_star‖ ≤
          ‖(coordinateToEuclidean (Q.position w) - q_star) - coordinateToEuclidean (fderiv ℝ Q.position 0 w)‖ := by
        rw [norm_sub_rev (coordinateToEuclidean (Q.position w) - q_star)]
        exact norm_sub_norm_le _ _
      linarith [h1, h2, hlin_low w]
    have hev_z : ∀ᶠ w in 𝓝 (0 : ℂ), |Q.position w 2 - z₀| ≤ (c₀ / 4) * ‖w‖ := by
      filter_upwards [hQ2_o.bound (show 0 < c₀ / 4 by positivity)] with w hw
      simpa [Real.norm_eq_abs] using hw
    obtain ⟨Q₂, d₂, ρ₂, hd₂_pos, _, hρ₂_pos, hcover₂, _, _, c₂, hc₂_pos, hchord₂⟩ :=
      raw_no_double_sheets_isolates_one_compact_regular_plaque_with_chord_bound hfiner A hq_star_reg
        (regular q_star hq_star_reg.2) hits outside N hN_cont hN_unit hN_perp
        (hsingle_above q_star hq_star_reg.1 (by change c₁ < z₀; dsimp [z₀]; linarith))
    have hsame_pos₂ : Q₂.position 0 = Q.position 0 :=
      surfaceCartesianEquiv.symm.injective (Q₂.center.trans Q.center.symm)
    obtain ⟨r_b, hr_b_pos, hr_b_sub⟩ := Metric.mem_nhds_iff.mp (hev_lin.and hev_z)
    obtain ⟨U₁, U₂, hU₁_open, _, h0_U₁, _, _, hU₂_sub, _, _, hEqImg₂⟩ :=
      Q₂.compatible A.positive Q h0 h0 hsame_pos₂
        (ball_mem_nhds 0 hd₂_pos) (ball_mem_nhds 0 hr_b_pos)
    obtain ⟨r_q₂, hr_q₂_pos, hr_q₂_sub⟩ := Metric.mem_nhds_iff.mp (hU₁_open.mem_nhds h0_U₁)
    -- Pick `t_small := min (ρ₂ / 2) (c₂ * min r_q₂ d₂ / 2) > 0`, and test `y_t := ![0, 0, z₀ + t_small] ∈ L`!
    let t_sm : ℝ := min (ρ₂ / 2) (c₂ * min r_q₂ d₂ / 2)
    have ht_sm_pos : 0 < t_sm := lt_min (half_pos hρ₂_pos) (by positivity)
    let y_t : E3 := coordinateToEuclidean ![0, 0, z₀ + t_sm]
    have hdist_yt : dist y_t q_star = t_sm := by
      rw [dist_eq_norm]
      apply (sq_eq_sq₀ (norm_nonneg _) ht_sm_pos.le).mp
      rw [norm_sq_eq_dot_9g, dotProduct, Fin.sum_univ_three]
      change (0 - 0) * (0 - 0) + (0 - 0) * (0 - 0) + ((z₀ + t_sm) - z₀) * ((z₀ + t_sm) - z₀) = t_sm ^ 2
      ring
    have hyt_in_ball : y_t ∈ ball q_star ρ₂ := by
      rw [mem_ball, hdist_yt]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ₂_pos)
    obtain ⟨τ, hτ_cl, hτ_eq⟩ := hcover₂ ⟨haxis_in_L (z₀ + t_sm), hyt_in_ball⟩
    have hτ_norm : ‖τ‖ < r_q₂ := by
      have hch := hchord₂ τ hτ_cl 0 (mem_closedBall_self hd₂_pos.le)
      rw [Q₂.center, dist_zero_right] at hch
      change c₂ * ‖τ‖ ≤ dist ((coordinateToEuclidean ∘ Q₂.position) τ) q_star at hch
      rw [hτ_eq, hdist_yt] at hch
      have hle : t_sm ≤ c₂ * min r_q₂ d₂ / 2 := min_le_right _ _
      have hmin_pos : 0 < min r_q₂ d₂ := lt_min hr_q₂_pos hd₂_pos
      have hlt : ‖τ‖ < min r_q₂ d₂ := by nlinarith [hc₂_pos, hmin_pos, hch, hle]
      exact lt_of_lt_of_le hlt (min_le_left _ _)
    have hτ_U₁ : τ ∈ U₁ := hr_q₂_sub (mem_ball_zero_iff.mpr hτ_norm)
    obtain ⟨w, hw_U₂, hw_eq⟩ := show Q₂.position τ ∈ Q.position '' U₂ from hEqImg₂ ▸ ⟨τ, hτ_U₁, rfl⟩
    obtain ⟨hlow, hup⟩ := hr_b_sub (hU₂_sub hw_U₂)
    have hQw_eq : coordinateToEuclidean (Q.position w) = y_t := by
      rw [hw_eq]; exact hτ_eq
    have hnorm_eq : ‖coordinateToEuclidean (Q.position w) - q_star‖ = t_sm := by
      rw [hQw_eq, ← dist_eq_norm]; exact hdist_yt
    have hz_eq : Q.position w 2 - z₀ = t_sm := by
      have := congrArg (fun v : E3 => v 2) hQw_eq
      change Q.position w 2 = z₀ + t_sm at this
      linarith
    rw [hz_eq, abs_of_pos ht_sm_pos] at hup
    rw [hnorm_eq] at hlow
    linarith
  -- Apply AUX's sealed `raw_single_sheet_leaf_has_no_compact_isolated_transverse_level`!
  exact raw_single_sheet_leaf_has_no_compact_isolated_transverse_level hfiner shrinks A.closedL A
    regular hits outside N hN_cont hN_unit hN_perp hK_comp hK_reg hK_away0 hK_single
    ⟨hq_star_leaf, rfl⟩ Q F_std htrans fun y hy => ⟨univ, univ_mem, fun z _ hz_leaf hz_ht => by
      have hsame : A.leaf y = A.leaf x_seed :=
        (A.leaf_eq_or_disjoint y x_seed).resolve_right (Set.not_disjoint_iff.mpr ⟨y, A.mem_leaf_self y, hy.1⟩)
      refine ⟨hsame ▸ hz_leaf, ?_⟩
      rw [hF_ht, hF_ht] at hz_ht
      exact hz_ht⟩

end TwoAxisHelicoid.Paper
