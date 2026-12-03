import TwoAxisHelicoid.TwoAxisPlanarLeafDiscreteSlice
import TwoAxisHelicoid.PaperSingleSheetIsolatedRegularPlaque

/-!
# Track A2-9j: Half-Turn Normal Antisymmetry, Automatic Double-Sheetedness of Coordinate Flat Planes, and Single-Sheeted Closed Nonvertical Loop Exclusion

Lightweight, zero-`DifferentialGeometry` module establishing:
1. **`paper_two_axis_halfTurn_normal_anti`**:
   On any two-axis `PaperSurface` `s` containing both the `x₁`- and `x₃`-axes with continuous unit
   normal `N : s.carrier → E3`, the `R₁` (`halfTurnX`) and `R₃` (`halfTurnZ`) homeomorphisms
   `f, g : s.carrier ≃ₜ s.carrier` satisfy globally on `s.carrier`:
   - `∀ q, N (f q) = - halfTurnX_E3 (N q)` (hence `(N (f q)) 0 = - (N q) 0`),
   - `∀ q, N (g q) = - halfTurnZ_E3 (N q)` (hence `(N (g q)) 2 = - (N q) 2`).
2. **`single_sheet_unique_limit_normal_local`**:
   At any single-sheeted regular blowdown point `x ∈ L \ S`, `N (p n)` converges along `l` to a
   unique unit vector `n_loc y` (orthogonal to `A.tangentPlane y`) for EVERY approaching sequence
   `p n → y`, varying continuously on `L ∩ ball x ρ₁`.
3. **`horizontal_flat_plane_everywhere_double` & `x1_flat_plane_everywhere_double`**:
   Every flat horizontal blowdown plane `IsFlatBlowdownPlane A e3 c` (and symmetrically
   `IsFlatBlowdownPlane A e1 c`) is automatically **everywhere double-sheeted**!
4. **`single_sheet_R3_invariant_no_closed_nonvertical_loop`**:
   On any single-sheeted regular blowdown leaf `Λ = A.leaf x`, no `2π`-periodic
   continuous curve `γ(θ) = ![r cos θ, r sin θ, u θ]` in `Λ` can stay non-vertical
   (`![0, 0, 1] ∉ A.tangentPlane (γ θ)`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper
open TwoAxisHelicoid
open Complex Set Function Metric Filter Topology InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

private lemma coord_ofLp_9j (v : Fin 3 → ℝ) (j : Fin 3) :
    (coordinateToEuclidean v).ofLp j = v j := rfl

private lemma norm_coord_le_two_norm_9j (v : Fin 3 → ℝ) :
    ‖coordinateToEuclidean v‖ ≤ 2 * ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← real_inner_self_eq_norm_sq, inner_eq_dot, dotProduct, Fin.sum_univ_three]
  have h0 : |v 0| ≤ ‖v‖ := norm_le_pi_norm v 0
  have h1 : |v 1| ≤ ‖v‖ := norm_le_pi_norm v 1
  have h2 : |v 2| ≤ ‖v‖ := norm_le_pi_norm v 2
  have hs0 : v 0 * v 0 ≤ ‖v‖ ^ 2 := by rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
  have hs1 : v 1 * v 1 ≤ ‖v‖ ^ 2 := by rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hs2 : v 2 * v 2 ≤ ‖v‖ ^ 2 := by rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  simp only [coord_ofLp_9j]
  nlinarith [sq_nonneg ‖v‖]

private lemma unit_eq_or_neg_of_inner_pm_one_9j {u v : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : ⟪u, v⟫ = 1 ∨ ⟪u, v⟫ = -1) : u = v ∨ u = -v := by
  rcases h with h1 | hm1
  · left
    have h1' : ⟪v, u⟫ = 1 := by rw [real_inner_comm]; exact h1
    apply sub_eq_zero.mp; apply norm_eq_zero.mp; apply (sq_eq_sq₀ (norm_nonneg _) le_rfl).mp
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv, h1, h1']
    norm_num
  · right
    have hm1' : ⟪v, u⟫ = -1 := by rw [real_inner_comm]; exact hm1
    apply eq_neg_of_add_eq_zero_left; apply norm_eq_zero.mp; apply (sq_eq_sq₀ (norm_nonneg _) le_rfl).mp
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv, hm1, hm1']
    norm_num

/-- Helper: propagate `HasDoubleNormalSheets` along an entire regular blowdown leaf. -/
theorem double_normal_sheets_iff_of_leaf
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x y : E3} (hy : y ∈ A.leaf x) :
    HasDoubleNormalSheets s N a l S L x ↔ HasDoubleNormalSheets s N a l S L y := by
  induction hy with
  | rel u v hstep =>
      exact double_normal_sheets_iff_of_directStep hN_cont hN_unit hN_perp A hfiner
        regular hits outside hstep
  | refl u => exact Iff.rfl
  | symm u v _ ih => exact ih.symm
  | trans u v w _ _ ih1 ih2 => exact ih1.trans ih2

/-- Any two unit vectors in `E3` orthogonal to the range of an injective linear map `ℂ →L[ℝ] (Fin 3 → ℝ)`
satisfy `n₁ = n₂ ∨ n₁ = -n₂`. -/
private lemma two_unit_orth_2d_eq_or_neg_9j
    (L : ℂ →L[ℝ] (Fin 3 → ℝ)) (hL_inj : Injective L)
    {n₁ n₂ : E3} (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1)
    (h1 : ∀ ζ : ℂ, ⟪coordinateToEuclidean (L ζ), n₁⟫ = 0)
    (h2 : ∀ ζ : ℂ, ⟪coordinateToEuclidean (L ζ), n₂⟫ = 0) :
    n₁ = n₂ ∨ n₁ = -n₂ := by
  let u₁ : E3 := coordinateToEuclidean (L 1)
  let u₂ : E3 := coordinateToEuclidean (L I)
  have hu₁_ne : u₁ ≠ 0 := by
    intro h0
    have hL1 : L 1 = 0 := surfaceCartesianEquiv.symm.injective (h0.trans (map_zero _).symm)
    exact one_ne_zero (hL_inj (hL1.trans (map_zero L).symm))
  have hu₁_pos : 0 < ‖u₁‖ := norm_pos_iff.mpr hu₁_ne
  let v₁ : E3 := ‖u₁‖⁻¹ • u₁
  have hv₁_norm : ‖v₁‖ = 1 := by
    dsimp only [v₁]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu₁_pos),
      inv_mul_cancel₀ hu₁_pos.ne']
  have hv₁_n1 : ⟪v₁, n₁⟫ = 0 := by
    dsimp only [v₁]; rw [real_inner_smul_left, h1 1, mul_zero]
  have hv₁_n2 : ⟪v₁, n₂⟫ = 0 := by
    dsimp only [v₁]; rw [real_inner_smul_left, h2 1, mul_zero]
  let w₂ : E3 := u₂ - ⟪u₂, v₁⟫ • v₁
  have hw₂_ne : w₂ ≠ 0 := by
    intro h0
    have heq : u₂ = (⟪u₂, v₁⟫ * ‖u₁‖⁻¹) • u₁ := by
      calc u₂ = ⟪u₂, v₁⟫ • (‖u₁‖⁻¹ • u₁) := sub_eq_zero.mp h0
        _ = (⟪u₂, v₁⟫ * ‖u₁‖⁻¹) • u₁ := smul_smul _ _ _
    let c : ℝ := ⟪u₂, v₁⟫ * ‖u₁‖⁻¹
    have hLc : L (I - (c : ℝ) • (1 : ℂ)) = 0 := by
      rw [map_sub, map_smul]
      apply surfaceCartesianEquiv.symm.injective
      rw [map_sub, map_smul, map_zero]
      exact sub_eq_zero.mpr heq
    have hI0 : I - (c : ℝ) • (1 : ℂ) = 0 := hL_inj (hLc.trans (map_zero L).symm)
    have him := congrArg Complex.im hI0
    rw [Complex.sub_im, Complex.I_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_im] at him
    norm_num at him
  have hw₂_pos : 0 < ‖w₂‖ := norm_pos_iff.mpr hw₂_ne
  let v₂ : E3 := ‖w₂‖⁻¹ • w₂
  have hv₂_norm : ‖v₂‖ = 1 := by
    dsimp only [v₂]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw₂_pos),
      inv_mul_cancel₀ hw₂_pos.ne']
  have hv₂_v1 : ⟪v₂, v₁⟫ = 0 := by
    dsimp only [v₂, w₂]
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hv₁_norm, one_pow, mul_one, sub_self, mul_zero]
  have hv₂_n1 : ⟪v₂, n₁⟫ = 0 := by
    dsimp only [v₂, w₂]
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, h1 I, hv₁_n1, mul_zero, sub_self, mul_zero]
  have hv₂_n2 : ⟪v₂, n₂⟫ = 0 := by
    dsimp only [v₂, w₂]
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, h2 I, hv₁_n2, mul_zero, sub_self, mul_zero]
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
  have hv12_dot : v₂.ofLp 0 * v₁.ofLp 0 + v₂.ofLp 1 * v₁.ofLp 1 + v₂.ofLp 2 * v₁.ofLp 2 = 0 := by
    rw [inner_eq_dot, dotProduct, Fin.sum_univ_three] at hv₂_v1; exact hv₂_v1
  have hc_norm : ‖cvec‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq, inner_eq_dot, dotProduct, Fin.sum_univ_three]
    simp only [cvec, coord_ofLp_9j, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hlag :
        (v₁.ofLp 1 * v₂.ofLp 2 - v₁.ofLp 2 * v₂.ofLp 1) * (v₁.ofLp 1 * v₂.ofLp 2 - v₁.ofLp 2 * v₂.ofLp 1) +
        (v₁.ofLp 2 * v₂.ofLp 0 - v₁.ofLp 0 * v₂.ofLp 2) * (v₁.ofLp 2 * v₂.ofLp 0 - v₁.ofLp 0 * v₂.ofLp 2) +
        (v₁.ofLp 0 * v₂.ofLp 1 - v₁.ofLp 1 * v₂.ofLp 0) * (v₁.ofLp 0 * v₂.ofLp 1 - v₁.ofLp 1 * v₂.ofLp 0) =
        (v₁.ofLp 0 * v₁.ofLp 0 + v₁.ofLp 1 * v₁.ofLp 1 + v₁.ofLp 2 * v₁.ofLp 2) *
          (v₂.ofLp 0 * v₂.ofLp 0 + v₂.ofLp 1 * v₂.ofLp 1 + v₂.ofLp 2 * v₂.ofLp 2) -
        (v₂.ofLp 0 * v₁.ofLp 0 + v₂.ofLp 1 * v₁.ofLp 1 + v₂.ofLp 2 * v₁.ofLp 2) ^ 2 := by ring
    rw [hlag, hv1_sq, hv2_sq, hv12_dot]; norm_num
  have hcol_c : ∀ a : E3, ‖a‖ = 1 → ⟪v₁, a⟫ = 0 → ⟪v₂, a⟫ = 0 → a = cvec ∨ a = -cvec := by
    intro a ha ha1 ha2
    have ha_sq : a.ofLp 0 * a.ofLp 0 + a.ofLp 1 * a.ofLp 1 + a.ofLp 2 * a.ofLp 2 = 1 := by
      have h : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
      rw [inner_eq_dot, dotProduct, Fin.sum_univ_three] at h; exact h
    have ha1_d : v₁.ofLp 0 * a.ofLp 0 + v₁.ofLp 1 * a.ofLp 1 + v₁.ofLp 2 * a.ofLp 2 = 0 := by
      rw [inner_eq_dot, dotProduct, Fin.sum_univ_three] at ha1; exact ha1
    have ha2_d : v₂.ofLp 0 * a.ofLp 0 + v₂.ofLp 1 * a.ofLp 1 + v₂.ofLp 2 * a.ofLp 2 = 0 := by
      rw [inner_eq_dot, dotProduct, Fin.sum_univ_three] at ha2; exact ha2
    have hsq : ⟪a, cvec⟫ ^ 2 = 1 := by
      rw [inner_eq_dot, dotProduct, Fin.sum_univ_three]
      simp only [cvec, coord_ofLp_9j, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
      have hcb :
          (a.ofLp 0 * (v₁.ofLp 1 * v₂.ofLp 2 - v₁.ofLp 2 * v₂.ofLp 1) +
            a.ofLp 1 * (v₁.ofLp 2 * v₂.ofLp 0 - v₁.ofLp 0 * v₂.ofLp 2) +
            a.ofLp 2 * (v₁.ofLp 0 * v₂.ofLp 1 - v₁.ofLp 1 * v₂.ofLp 0)) ^ 2 +
          (v₁.ofLp 0 * a.ofLp 0 + v₁.ofLp 1 * a.ofLp 1 + v₁.ofLp 2 * a.ofLp 2) ^ 2 *
            (v₂.ofLp 0 * v₂.ofLp 0 + v₂.ofLp 1 * v₂.ofLp 1 + v₂.ofLp 2 * v₂.ofLp 2) +
          (v₂.ofLp 0 * a.ofLp 0 + v₂.ofLp 1 * a.ofLp 1 + v₂.ofLp 2 * a.ofLp 2) ^ 2 *
            (v₁.ofLp 0 * v₁.ofLp 0 + v₁.ofLp 1 * v₁.ofLp 1 + v₁.ofLp 2 * v₁.ofLp 2) -
          2 * (v₁.ofLp 0 * a.ofLp 0 + v₁.ofLp 1 * a.ofLp 1 + v₁.ofLp 2 * a.ofLp 2) *
            (v₂.ofLp 0 * a.ofLp 0 + v₂.ofLp 1 * a.ofLp 1 + v₂.ofLp 2 * a.ofLp 2) *
            (v₂.ofLp 0 * v₁.ofLp 0 + v₂.ofLp 1 * v₁.ofLp 1 + v₂.ofLp 2 * v₁.ofLp 2) =
          (a.ofLp 0 * a.ofLp 0 + a.ofLp 1 * a.ofLp 1 + a.ofLp 2 * a.ofLp 2) *
            ((v₁.ofLp 0 * v₁.ofLp 0 + v₁.ofLp 1 * v₁.ofLp 1 + v₁.ofLp 2 * v₁.ofLp 2) *
              (v₂.ofLp 0 * v₂.ofLp 0 + v₂.ofLp 1 * v₂.ofLp 1 + v₂.ofLp 2 * v₂.ofLp 2) -
            (v₂.ofLp 0 * v₁.ofLp 0 + v₂.ofLp 1 * v₁.ofLp 1 + v₂.ofLp 2 * v₁.ofLp 2) ^ 2) := by ring
      rw [ha1_d, ha2_d, hv1_sq, hv2_sq, hv12_dot, ha_sq] at hcb
      linarith
    exact unit_eq_or_neg_of_inner_pm_one_9j ha hc_norm (sq_eq_one_iff.mp hsq)
  rcases hcol_c n₁ hn₁ hv₁_n1 hv₂_n1 with rfl | rfl <;>
    rcases hcol_c n₂ hn₂ hv₁_n2 hv₂_n2 with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (neg_neg _).symm
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Elementary Taylor-projection lemma: if `γ : ℝ → s.carrier` satisfies `γ → q` at `0` and
`s.position ∘ γ` has derivative `v` at `0`, then `⟪coordinateToEuclidean v, N q⟫ = 0`. -/
private lemma normal_orth_curve_tangent_9j (s : PaperSurface)
    {N : s.carrier → E3}
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {q : s.carrier} {γ : ℝ → s.carrier} {v : Fin 3 → ℝ}
    (hγ_lim : Tendsto γ (𝓝 0) (𝓝 q))
    (hpos_fd : HasDerivAt (fun t : ℝ => s.position (γ t)) v 0) :
    ⟪coordinateToEuclidean v, N q⟫ = 0 := by
  let e := chartAt ℂ q
  let F : ℂ → Fin 3 → ℝ := s.position ∘ e.symm
  let z₀ : ℂ := e q
  have hq_src : q ∈ e.source := mem_chart_source ℂ q
  have hz₀_tar : z₀ ∈ e.target := e.map_source hq_src
  have hreg : RegularImmersionChart s.position e := s.regular_charts q
  have hF_diff : DifferentiableAt ℝ F z₀ := (hreg z₀ hz₀_tar).1.differentiableAt (by simp)
  have hF_inj : Injective (fderiv ℝ F z₀) := (hreg z₀ hz₀_tar).2
  have hc₀_ex : ∃ c₀ > 0, ∀ ζ : ℂ, c₀ * ‖ζ‖ ≤ ‖coordinateToEuclidean (fderiv ℝ F z₀ ζ)‖ := by
    let fn : ℂ → ℝ := fun ζ => ‖coordinateToEuclidean (fderiv ℝ F z₀ ζ)‖
    have hcont : Continuous fn := coordinateToEuclidean.continuous.norm.comp (fderiv ℝ F z₀).continuous
    obtain ⟨ζ₀, hζ₀_s, hζ₀_min⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn ⟨1, by simp⟩ hcont.continuousOn
    have hζ₀_ne : ζ₀ ≠ 0 := fun h => by rw [h, mem_sphere_zero_iff_norm, norm_zero] at hζ₀_s; norm_num at hζ₀_s
    have hpos : 0 < fn ζ₀ := norm_pos_iff.mpr fun h0 => hζ₀_ne (hF_inj
      ((surfaceCartesianEquiv.symm.injective (h0.trans (map_zero _).symm)).trans (map_zero _).symm))
    refine ⟨fn ζ₀, hpos, fun ζ => ?_⟩
    by_cases hζ : ζ = 0
    · subst hζ; simp [fn]
    · have hζp : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
      have hunit : (‖ζ‖⁻¹ : ℝ) • ζ ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hζp),
          inv_mul_cancel₀ hζp.ne']
      have hmin := hζ₀_min hunit
      change ‖coordinateToEuclidean (fderiv ℝ F z₀ ζ₀)‖ ≤
        ‖coordinateToEuclidean (fderiv ℝ F z₀ ((‖ζ‖⁻¹ : ℝ) • ζ))‖ at hmin
      rw [map_smul, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hζp)] at hmin
      have hmul := mul_le_mul_of_nonneg_right hmin hζp.le
      rwa [inv_mul_eq_div, div_mul_cancel₀ _ hζp.ne'] at hmul
  obtain ⟨c₀, hc₀_pos, hc₀_low⟩ := hc₀_ex
  let w : ℝ → ℂ := fun t => e (γ t)
  have hw_lim : Tendsto w (𝓝 0) (𝓝 z₀) := (e.continuousAt hq_src).tendsto.comp hγ_lim
  have hγ_src : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ e.source := hγ_lim.eventually (e.open_source.mem_nhds hq_src)
  have hF_o := (coordinateToEuclidean.hasFDerivAt.comp z₀ hF_diff.hasFDerivAt).isLittleO
  have hw_bound : ∀ᶠ t in 𝓝 (0 : ℝ), (c₀ / 2) * ‖w t - z₀‖ ≤
      ‖coordinateToEuclidean (s.position (γ t)) - coordinateToEuclidean (s.position q)‖ := by
    filter_upwards [hγ_src, hw_lim.eventually (hF_o.bound (half_pos hc₀_pos))] with t ht hbd
    have hFw : (coordinateToEuclidean ∘ F) (w t) = coordinateToEuclidean (s.position (γ t)) := by
      change coordinateToEuclidean (s.position (e.symm (e (γ t)))) = _
      rw [e.left_inv ht]
    have hFz0 : (coordinateToEuclidean ∘ F) z₀ = coordinateToEuclidean (s.position q) := by
      change coordinateToEuclidean (s.position (e.symm (e q))) = _
      rw [e.left_inv hq_src]
    rw [hFw, hFz0] at hbd
    change ‖(coordinateToEuclidean (s.position (γ t)) - coordinateToEuclidean (s.position q)) -
      coordinateToEuclidean (fderiv ℝ F z₀ (w t - z₀))‖ ≤ (c₀ / 2) * ‖w t - z₀‖ at hbd
    have h1 : ‖coordinateToEuclidean (fderiv ℝ F z₀ (w t - z₀))‖ -
        ‖coordinateToEuclidean (s.position (γ t)) - coordinateToEuclidean (s.position q)‖ ≤
        ‖(coordinateToEuclidean (s.position (γ t)) - coordinateToEuclidean (s.position q)) -
          coordinateToEuclidean (fderiv ℝ F z₀ (w t - z₀))‖ := by
      rw [norm_sub_rev (coordinateToEuclidean (s.position (γ t)) - coordinateToEuclidean (s.position q))]
      exact norm_sub_norm_le _ _
    linarith [hc₀_low (w t - z₀), h1, hbd]
  have hγ0_pos : s.position (γ 0) = s.position q :=
    tendsto_nhds_unique hpos_fd.continuousAt.tendsto (s.closedEmbedding.continuous.continuousAt.tendsto.comp hγ_lim)
  have hpos_E : HasDerivAt (fun t : ℝ => coordinateToEuclidean (s.position (γ t)))
      (coordinateToEuclidean v) 0 :=
    coordinateToEuclidean.hasFDerivAt.comp_hasDerivAt 0 hpos_fd
  have hinner_fd : HasDerivAt (fun t : ℝ => ⟪coordinateToEuclidean (s.position (γ t)), N q⟫)
      ⟪coordinateToEuclidean v, N q⟫ 0 := by
    have h1 := ((innerSL ℝ (N q)).hasFDerivAt.comp_hasDerivAt 0 hpos_E)
    change HasDerivAt (fun t : ℝ => ⟪N q, coordinateToEuclidean (s.position (γ t))⟫)
      ⟪N q, coordinateToEuclidean v⟫ 0 at h1
    rw [← real_inner_comm (N q) (coordinateToEuclidean v)] at h1
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun t => real_inner_comm _ _)
  by_contra hne
  have hpos_val : 0 < |⟪coordinateToEuclidean v, N q⟫| := abs_pos.mpr hne
  let M : ℝ := ‖coordinateToEuclidean v‖ + 1
  have hM_pos : 0 < M := by positivity
  have hpos_bd : ∀ᶠ t in 𝓝 (0 : ℝ),
      ‖coordinateToEuclidean (s.position (γ t)) - coordinateToEuclidean (s.position q)‖ ≤ M * |t| := by
    have ho := hpos_E.hasFDerivAt.isLittleO
    filter_upwards [ho.bound zero_lt_one] with t ht
    rw [hγ0_pos, sub_zero, Real.norm_eq_abs] at ht
    have htri : ‖coordinateToEuclidean (s.position (γ t)) - coordinateToEuclidean (s.position q)‖ ≤
        ‖(coordinateToEuclidean (s.position (γ t)) - coordinateToEuclidean (s.position q)) -
          t • coordinateToEuclidean v‖ + ‖t • coordinateToEuclidean v‖ := by
      simpa [sub_add_cancel] using norm_add_le
        ((coordinateToEuclidean (s.position (γ t)) - coordinateToEuclidean (s.position q)) -
          t • coordinateToEuclidean v)
        (t • coordinateToEuclidean v)
    have hsm : ‖t • coordinateToEuclidean v‖ = ‖coordinateToEuclidean v‖ * |t| := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
    have h2 : ‖(coordinateToEuclidean (s.position (γ t)) - coordinateToEuclidean (s.position q)) -
        t • coordinateToEuclidean v‖ ≤ 1 * |t| := by simpa [ContinuousLinearMap.smulRight_apply] using ht
    dsimp only [M]; linarith
  have hinner_bd : ∀ᶠ t in 𝓝 (0 : ℝ),
      (|⟪coordinateToEuclidean v, N q⟫| / 2) * |t| ≤
        |⟪coordinateToEuclidean (s.position (γ t)) - coordinateToEuclidean (s.position q), N q⟫| := by
    have ho := hinner_fd.hasFDerivAt.isLittleO
    filter_upwards [ho.bound (half_pos hpos_val)] with t ht
    rw [hγ0_pos, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at ht
    have hsub : ⟪coordinateToEuclidean (s.position (γ t)), N q⟫ - ⟪coordinateToEuclidean (s.position q), N q⟫ =
        ⟪coordinateToEuclidean (s.position (γ t)) - coordinateToEuclidean (s.position q), N q⟫ :=
      (inner_sub_left _ _ _).symm
    rw [hsub] at ht
    have h1 : |t * ⟪coordinateToEuclidean v, N q⟫| -
        |⟪coordinateToEuclidean (s.position (γ t)) - coordinateToEuclidean (s.position q), N q⟫| ≤
        |⟪coordinateToEuclidean (s.position (γ t)) - coordinateToEuclidean (s.position q), N q⟫ -
          t * ⟪coordinateToEuclidean v, N q⟫| := by
      rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
    have h2 : |⟪coordinateToEuclidean (s.position (γ t)) - coordinateToEuclidean (s.position q), N q⟫ -
        t * ⟪coordinateToEuclidean v, N q⟫| ≤ (|⟪coordinateToEuclidean v, N q⟫| / 2) * |t| := by
      simpa [ContinuousLinearMap.smulRight_apply, smul_eq_mul] using ht
    rw [abs_mul] at h1
    linarith
  have hcontra_ev : ∀ᶠ t in 𝓝 (0 : ℝ), t = 0 := by
    let ε₂ : ℝ := c₀ * |⟪coordinateToEuclidean v, N q⟫| / (8 * M * (‖N q‖ + 1))
    have hε₂_pos : 0 < ε₂ := by positivity
    have hrem2 : ∀ᶠ t in 𝓝 (0 : ℝ),
        |⟪coordinateToEuclidean (s.position (γ t)) - coordinateToEuclidean (s.position q), N q⟫| ≤
          ε₂ * ‖w t - z₀‖ * ‖N q‖ := by
      filter_upwards [hγ_src, hw_lim.eventually (hF_o.bound hε₂_pos)] with t ht hbd
      have hFw : (coordinateToEuclidean ∘ F) (w t) = coordinateToEuclidean (s.position (γ t)) := by
        change coordinateToEuclidean (s.position (e.symm (e (γ t)))) = _
        rw [e.left_inv ht]
      have hFz0 : (coordinateToEuclidean ∘ F) z₀ = coordinateToEuclidean (s.position q) := by
        change coordinateToEuclidean (s.position (e.symm (e q))) = _
        rw [e.left_inv hq_src]
      rw [hFw, hFz0] at hbd
      have horth := hN_perp q (w t - z₀)
      have hcs := abs_real_inner_le_norm
        ((coordinateToEuclidean (s.position (γ t)) - coordinateToEuclidean (s.position q)) -
          coordinateToEuclidean (fderiv ℝ F z₀ (w t - z₀))) (N q)
      rw [inner_sub_left, horth, sub_zero] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_right hbd (norm_nonneg _))
    filter_upwards [hw_bound, hpos_bd, hinner_bd, hrem2] with t hwb hpb hib hrb
    by_contra ht_ne
    have ht_pos : 0 < |t| := abs_pos.mpr ht_ne
    have hw_le : ‖w t - z₀‖ ≤ (2 * M / c₀) * |t| := by
      have h1 : (c₀ / 2) * ‖w t - z₀‖ ≤ M * |t| := hwb.trans hpb
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 / c₀ by positivity)
      have hl : (2 / c₀) * ((c₀ / 2) * ‖w t - z₀‖) = ‖w t - z₀‖ := by field_simp [hc₀_pos.ne']
      have hr : (2 / c₀) * (M * |t|) = (2 * M / c₀) * |t| := by ring
      linarith
    have hup : ε₂ * ‖w t - z₀‖ * ‖N q‖ ≤ (|⟪coordinateToEuclidean v, N q⟫| / 4) * |t| := by
      have h1 : ‖N q‖ ≤ ‖N q‖ + 1 := by linarith
      calc ε₂ * ‖w t - z₀‖ * ‖N q‖
          ≤ ε₂ * ((2 * M / c₀) * |t|) * (‖N q‖ + 1) := by
              have ha := mul_le_mul_of_nonneg_left hw_le hε₂_pos.le
              exact mul_le_mul ha h1 (norm_nonneg _) (by positivity)
        _ = (|⟪coordinateToEuclidean v, N q⟫| / 4) * |t| := by
              dsimp only [ε₂]; field_simp [hc₀_pos.ne', hM_pos.ne', (show ‖N q‖ + 1 ≠ 0 by positivity)]
              ring
    have hlt : (|⟪coordinateToEuclidean v, N q⟫| / 4) * |t| < (|⟪coordinateToEuclidean v, N q⟫| / 2) * |t| := by
      nlinarith [hpos_val, ht_pos]
    linarith [hib, hrb, hup, hlt]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hcontra_ev
  have hhalf := hδ (show dist (δ / 2) 0 < δ by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]; linarith)
  linarith

private lemma involution_normal_anti_of_point_9j (s : PaperSurface)
    {N : s.carrier → E3} (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (F : s.carrier ≃ₜ s.carrier) (R : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (RE : E3 ≃ₗᵢ[ℝ] E3)
    (hR_inv : ∀ u, R (R u) = u)
    (hRE_coord : ∀ u, RE (coordinateToEuclidean u) = coordinateToEuclidean (R u))
    (hRE_sym : ∀ u v, ⟪RE u, v⟫ = ⟪u, RE v⟫)
    (hF_move : ∀ q, s.position (F q) = R (s.position q))
    {q₀ : s.carrier} (hq₀ : ⟪N (F q₀), RE (N q₀)⟫ = -1) :
    ∀ q : s.carrier, N (F q) = - RE (N q) := by
  have hF_symm_move : ∀ q, s.position (F.symm q) = R (s.position q) := fun q => by
    have h1 := congrArg R (hF_move (F.symm q))
    rw [F.apply_symm_apply, hR_inv] at h1
    exact h1.symm
  have hsign : ∀ q : s.carrier, ⟪N (F q), RE (N q)⟫ = 1 ∨ ⟪N (F q), RE (N q)⟫ = -1 := by
    intro q
    let e := chartAt ℂ (F q)
    have hFq_src : F q ∈ e.source := mem_chart_source ℂ (F q)
    have hz_tar : e (F q) ∈ e.target := e.map_source hFq_src
    have hreg := s.regular_charts (F q) (e (F q)) hz_tar
    have hcol := two_unit_orth_2d_eq_or_neg_9j (fderiv ℝ (s.position ∘ e.symm) (e (F q))) hreg.2
      (hN_unit (F q)) (by rw [RE.norm_map]; exact hN_unit q) (hN_perp (F q)) (by
      intro ζ
      let γ : ℝ → s.carrier := fun t => F.symm (e.symm (e (F q) + t • ζ))
      have hγ_lim : Tendsto γ (𝓝 0) (𝓝 q) := by
        have h1 : Tendsto (fun t : ℝ => e (F q) + t • ζ) (𝓝 (0 : ℝ)) (𝓝 (e (F q))) := by
          have ht : Tendsto (fun t : ℝ => t • ζ) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) • ζ)) :=
            (tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 (0 : ℝ)) (𝓝 0)).smul_const ζ
          simpa [zero_smul] using tendsto_const_nhds.add ht
        have h2 : Tendsto (fun t : ℝ => e.symm (e (F q) + t • ζ)) (𝓝 (0 : ℝ)) (𝓝 (F q)) := by
          have := (e.symm.continuousAt hz_tar).tendsto.comp h1
          rwa [e.left_inv hFq_src] at this
        have h3 := F.symm.continuous.continuousAt.tendsto.comp h2
        rwa [F.symm_apply_apply] at h3
      have hpos_fd : HasDerivAt (fun t : ℝ => s.position (γ t))
          (R (fderiv ℝ (s.position ∘ e.symm) (e (F q)) ζ)) 0 := by
        have hline : HasDerivAt (fun t : ℝ => e (F q) + t • ζ) ζ 0 := by
          have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const ζ).const_add (e (F q))
          rw [one_smul] at h1
          exact h1
        have hbase : HasDerivAt (fun t : ℝ => (s.position ∘ e.symm) (e (F q) + t • ζ))
            (fderiv ℝ (s.position ∘ e.symm) (e (F q)) ζ) 0 := by
          have hd : HasFDerivAt (s.position ∘ e.symm)
              (fderiv ℝ (s.position ∘ e.symm) (e (F q))) (e (F q) + (0 : ℝ) • ζ) := by
            rw [zero_smul, add_zero]
            exact (hreg.1.differentiableAt (by simp)).hasFDerivAt
          exact hd.comp_hasDerivAt 0 hline
        have hR := R.hasFDerivAt.comp_hasDerivAt 0 hbase
        exact hR.congr_of_eventuallyEq (Eventually.of_forall fun t => hF_symm_move _)
      have horth := normal_orth_curve_tangent_9j s hN_perp hγ_lim hpos_fd
      rw [← hRE_coord, hRE_sym] at horth
      exact horth)
    rcases hcol with heq | hneg
    · left; rw [heq, real_inner_self_eq_norm_sq, RE.norm_map, hN_unit q, one_pow]
    · right; rw [hneg, inner_neg_left, real_inner_self_eq_norm_sq, RE.norm_map, hN_unit q, one_pow]
  let φ : s.carrier → ℝ := fun q => ⟪N (F q), RE (N q)⟫
  have hφ_cont : Continuous φ := (hN_cont.comp F.continuous).inner (RE.continuous.comp hN_cont)
  let _ : PathConnectedSpace (PuncturedPeriodTorus s.modelTorus) :=
    punctured_torus_is_path_connected s.modelTorus
  let _ : ConnectedSpace s.carrier :=
    s.topologicalType.symm.surjective.connectedSpace s.topologicalType.symm.continuous
  have hclopen : IsClopen {q : s.carrier | φ q = -1} := by
    refine ⟨isClosed_eq hφ_cont continuous_const, ?_⟩
    have heq : {q : s.carrier | φ q = -1} = {q : s.carrier | φ q < 0} := by
      ext q; constructor
      · intro h; change φ q < 0; rw [h]; norm_num
      · intro hlt; rcases hsign q with h1 | hm1
        · exfalso; change φ q < 0 at hlt; linarith
        · exact hm1
    rw [heq]
    exact isOpen_lt hφ_cont continuous_const
  have hall : ∀ q : s.carrier, φ q = -1 := by
    rcases isClopen_iff.mp hclopen with hemp | huniv
    · exfalso
      have hmem : q₀ ∈ ({q : s.carrier | φ q = -1} : Set s.carrier) := hq₀
      rw [hemp] at hmem; exact hmem
    · intro q
      have : q ∈ ({q : s.carrier | φ q = -1} : Set s.carrier) := by rw [huniv]; trivial
      exact this
  intro q
  have hq : ⟪N (F q), RE (N q)⟫ = -1 := hall q
  have hq' : ⟪RE (N q), N (F q)⟫ = -1 := by rw [real_inner_comm]; exact hq
  apply eq_neg_of_add_eq_zero_left
  apply norm_eq_zero.mp
  apply (sq_eq_sq₀ (norm_nonneg _) le_rfl).mp
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hN_unit (F q), RE.norm_map, hN_unit q,
    hq, hq']
  norm_num

/-- **Theorem 1**: Global Schwarz half-turn normal antisymmetry for BOTH `R₁` (`halfTurnX`) and
`R₃` (`halfTurnZ`) on any two-axis `PaperSurface`! -/
theorem paper_two_axis_halfTurn_normal_anti (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {N : s.carrier → E3} (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0) :
    ∃ f g : s.carrier ≃ₜ s.carrier,
      (∀ q, s.position (f q) = halfTurnX (s.position q)) ∧
      (∀ q, s.position (g q) = halfTurnZ (s.position q)) ∧
      (∀ q, N (f q) = - halfTurnX_E3 (N q)) ∧
      (∀ q, N (g q) = - halfTurnZ_E3 (N q)) ∧
      (∀ q, (N (f q)) 0 = - (N q) 0) ∧
      (∀ q, (N (g q)) 2 = - (N q) 2) := by
  obtain ⟨_, _, f, g, _, _, _, _, _, _, _, _, hf_move, hg_move, _, _, _⟩ :=
    paper_axis_component_halfTurn_actions s horizontal vertical
  obtain ⟨q₀, hq₀_pos⟩ := horizontal 0
  choose γ₁ hγ₁ using horizontal
  choose γ₃ hγ₃ using vertical
  have hγ₁_lim : Tendsto γ₁ (𝓝 0) (𝓝 q₀) := by
    rw [s.closedEmbedding.toIsInducing.tendsto_nhds_iff]
    have hcont : Continuous (fun t : ℝ => (![t, 0, 0] : Fin 3 → ℝ)) :=
      continuous_pi fun j => by fin_cases j <;> [exact continuous_id; exact continuous_const; exact continuous_const]
    simpa only [comp_def, hγ₁, hq₀_pos] using hcont.continuousAt.tendsto
  have hγ₃_lim : Tendsto γ₃ (𝓝 0) (𝓝 q₀) := by
    rw [s.closedEmbedding.toIsInducing.tendsto_nhds_iff]
    have hcont : Continuous (fun t : ℝ => (![0, 0, t] : Fin 3 → ℝ)) :=
      continuous_pi fun j => by fin_cases j <;> [exact continuous_const; exact continuous_const; exact continuous_id]
    simpa only [comp_def, hγ₃, hq₀_pos] using hcont.continuousAt.tendsto
  have hγ₁_fd : HasDerivAt (fun t : ℝ => s.position (γ₁ t)) (![1, 0, 0] : Fin 3 → ℝ) 0 := by
    have heq : (fun t : ℝ => s.position (γ₁ t)) = fun t => ![t, 0, 0] := funext hγ₁
    rw [heq, hasDerivAt_pi]
    intro j; fin_cases j
    · change HasDerivAt (fun t : ℝ => t) 1 0; exact hasDerivAt_id (0 : ℝ)
    · change HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0; exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · change HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0; exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hγ₃_fd : HasDerivAt (fun t : ℝ => s.position (γ₃ t)) (![0, 0, 1] : Fin 3 → ℝ) 0 := by
    have heq : (fun t : ℝ => s.position (γ₃ t)) = fun t => ![0, 0, t] := funext hγ₃
    rw [heq, hasDerivAt_pi]
    intro j; fin_cases j
    · change HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0; exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · change HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0; exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · change HasDerivAt (fun t : ℝ => t) 1 0; exact hasDerivAt_id (0 : ℝ)
  have hN0_0 : (N q₀) 0 = 0 := by
    have h := normal_orth_curve_tangent_9j s hN_perp hγ₁_lim hγ₁_fd
    rw [inner_eq_dot] at h
    simpa [dotProduct, Fin.sum_univ_three, coord_ofLp_9j] using h
  have hN0_2 : (N q₀) 2 = 0 := by
    have h := normal_orth_curve_tangent_9j s hN_perp hγ₃_lim hγ₃_fd
    rw [inner_eq_dot] at h
    simpa [dotProduct, Fin.sum_univ_three, coord_ofLp_9j] using h
  have hfq₀ : f q₀ = q₀ := s.closedEmbedding.injective (by
    rw [hf_move q₀, hq₀_pos]; ext j; fin_cases j <;> simp [halfTurnX])
  have hgq₀ : g q₀ = q₀ := s.closedEmbedding.injective (by
    rw [hg_move q₀, hq₀_pos]; ext j; fin_cases j <;> simp [halfTurnZ])
  have hX_q0 : halfTurnX_E3 (N q₀) = - N q₀ := by
    apply PiLp.ext; intro j; fin_cases j
    · change (N q₀) 0 = - (N q₀) 0; rw [hN0_0]; ring
    · change - (N q₀) 1 = - (N q₀) 1; rfl
    · change - (N q₀) 2 = - (N q₀) 2; rfl
  have hZ_q0 : halfTurnZ_E3 (N q₀) = - N q₀ := by
    apply PiLp.ext; intro j; fin_cases j
    · change - (N q₀) 0 = - (N q₀) 0; rfl
    · change - (N q₀) 1 = - (N q₀) 1; rfl
    · change (N q₀) 2 = - (N q₀) 2; rw [hN0_2]; ring
  have hRX_sym : ∀ u v : E3, ⟪halfTurnX_E3 u, v⟫ = ⟪u, halfTurnX_E3 v⟫ := fun u v => by
    have := halfTurnX_E3.inner_map_map u (halfTurnX_E3 v)
    rw [halfTurnX_E3_involutive v] at this
    exact this
  have hRZ_sym : ∀ u v : E3, ⟪halfTurnZ_E3 u, v⟫ = ⟪u, halfTurnZ_E3 v⟫ := fun u v => by
    have := halfTurnZ_E3.inner_map_map u (halfTurnZ_E3 v)
    rw [halfTurnZ_E3_involutive v] at this
    exact this
  have hf_anti : ∀ q, N (f q) = - halfTurnX_E3 (N q) :=
    involution_normal_anti_of_point_9j s hN_cont hN_unit hN_perp f halfTurnX_linEquiv halfTurnX_E3
      (fun u => by ext j; fin_cases j <;> simp [halfTurnX_linEquiv, halfTurnX])
      halfTurnX_E3_coord hRX_sym hf_move (q₀ := q₀)
      (by rw [hfq₀, hX_q0, inner_neg_right, real_inner_self_eq_norm_sq, hN_unit q₀]; norm_num)
  have hg_anti : ∀ q, N (g q) = - halfTurnZ_E3 (N q) :=
    involution_normal_anti_of_point_9j s hN_cont hN_unit hN_perp g halfTurnZ_linEquiv halfTurnZ_E3
      (fun u => by ext j; fin_cases j <;> simp [halfTurnZ_linEquiv, halfTurnZ])
      halfTurnZ_E3_coord hRZ_sym hg_move (q₀ := q₀)
      (by rw [hgq₀, hZ_q0, inner_neg_right, real_inner_self_eq_norm_sq, hN_unit q₀]; norm_num)
  refine ⟨f, g, hf_move, hg_move, hf_anti, hg_anti, ?_, ?_⟩
  · intro q; have h := congrArg (fun v : E3 => v 0) (hf_anti q); exact h
  · intro q; have h := congrArg (fun v : E3 => v 2) (hg_anti q); exact h

private lemma patch_param_fderiv_orth_normal_9j (s : PaperSurface)
    {N : s.carrier → E3}
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {L : Set E3} {x : E3}
    (ha_pos : ∀ n, 0 < a n) (Q : ActualRegularLimitPatch s a l L x)
    (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (1 / 4096)) (ζ : ℂ) :
    ⟪coordinateToEuclidean (fderiv ℝ (fun w => a n • s.position (Q.parameter n w)) z ζ),
      N (Q.parameter n z)⟫ = 0 := by
  have hdiff : DifferentiableAt ℝ (fun w => a n • s.position (Q.parameter n w)) z :=
    Q.differentiable n z hz
  have hpos_diff : DifferentiableAt ℝ (s.position ∘ Q.parameter n) z := by
    have h1 := hdiff.const_smul (a n)⁻¹
    have heq : ((a n)⁻¹ • fun w => a n • s.position (Q.parameter n w)) = s.position ∘ Q.parameter n := by
      ext w j
      change (a n)⁻¹ * (a n * s.position (Q.parameter n w) j) = s.position (Q.parameter n w) j
      rw [← mul_assoc, inv_mul_cancel₀ (ha_pos n).ne', one_mul]
    rwa [heq] at h1
  have hcont : ContinuousAt (Q.parameter n) z :=
    (s.closedEmbedding.isEmbedding.continuousAt_iff (f := Q.parameter n) (x := z)).mpr hpos_diff.continuousAt
  let γ : ℝ → s.carrier := fun t => Q.parameter n (z + t • ζ)
  have hγ_lim : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 (Q.parameter n z)) := by
    have ht : Tendsto (fun t : ℝ => t • ζ) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) • ζ)) :=
      (tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 (0 : ℝ)) (𝓝 0)).smul_const ζ
    have h1 : Tendsto (fun t : ℝ => z + t • ζ) (𝓝 (0 : ℝ)) (𝓝 z) := by
      simpa [zero_smul] using tendsto_const_nhds.add ht
    exact hcont.tendsto.comp h1
  have hline : HasDerivAt (fun t : ℝ => z + t • ζ) ζ 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const ζ).const_add z
    rw [one_smul] at h1
    exact h1
  have hpos_fd : HasDerivAt (fun t : ℝ => s.position (γ t))
      (fderiv ℝ (s.position ∘ Q.parameter n) z ζ) 0 := by
    have hd : HasFDerivAt (s.position ∘ Q.parameter n)
        (fderiv ℝ (s.position ∘ Q.parameter n) z) (z + (0 : ℝ) • ζ) := by
      rw [zero_smul, add_zero]
      exact hpos_diff.hasFDerivAt
    exact hd.comp_hasDerivAt 0 hline
  have horth := normal_orth_curve_tangent_9j s hN_perp hγ_lim hpos_fd
  have hfd_sc : fderiv ℝ (fun w => a n • s.position (Q.parameter n w)) z =
      a n • fderiv ℝ (s.position ∘ Q.parameter n) z :=
    (hpos_diff.hasFDerivAt.const_smul (a n)).fderiv
  rw [hfd_sc, _root_.smul_apply, map_smul, real_inner_smul_left, horth, mul_zero]

private lemma patch_normal_orth_tangent_9j
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) {x y : E3} (hy : y ∈ L \ S)
    (Q : ActualRegularLimitPatch s a l L x) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (1 / 4096))
    (hQy : coordinateToEuclidean (Q.position z) = y) :
    ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, euclideanUnitChartNormal Q.position z⟫ = 0 := by
  intro v hv
  have hproj := (A.mem_tangentPlane_iff_normalProjection_zero hy v).mp hv
  rw [← A.normalProjection_eq_of_patch hy Q hz hQy] at hproj
  simp only [unorientedNormalProj_apply] at hproj
  have hunit := euclideanUnitChartNormal_unit (Q.regular z hz)
  have hne : euclideanUnitChartNormal Q.position z ≠ 0 := fun h => by
    rw [h, norm_zero] at hunit; norm_num at hunit
  rw [real_inner_comm]
  exact (smul_eq_zero.mp hproj).resolve_right hne

/-- **Theorem 2**: At any single-sheeted regular blowdown point `x ∈ L \ S`, `N (p n)` converges
along `l` to a UNIQUE unit vector `n_loc y` (orthogonal to `A.tangentPlane y`) for EVERY approaching
sequence `p n → y` and every `y ∈ L ∩ ball x ρ₁`, with `n_loc` continuous on `L ∩ ball x ρ₁`! -/
theorem single_sheet_unique_limit_normal_local
    {s : PaperSurface} {N : s.carrier → E3}
    (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x : E3} (hx : x ∈ L \ S) (hsingle : ¬HasDoubleNormalSheets s N a l S L x) :
    ∃ (ρ₁ : ℝ) (n_loc : E3 → E3), 0 < ρ₁ ∧
      ContinuousOn n_loc (L ∩ ball x ρ₁) ∧
      (∀ y ∈ L ∩ ball x ρ₁, ‖n_loc y‖ = 1 ∧
        (∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, n_loc y⟫ = 0) ∧
        ∀ p : ℕ → s.carrier,
          Tendsto (fun n => a n • coordinateToEuclidean (s.position (p n))) (l : Filter ℕ) (𝓝 y) →
          Tendsto (fun n => N (p n)) (l : Filter ℕ) (𝓝 (n_loc y))) := by
  obtain ⟨Q, d, ρ, hd_pos, hd_lt, hρ_pos, hcover, hsub_leaf, hisol, c, hc_pos, hchord⟩ :=
    raw_no_double_sheets_isolates_one_compact_regular_plaque_with_chord_bound hfiner A hx
      (regular x hx.2) hits outside N hN_cont hN_unit hN_perp hsingle
  let ν : ℂ → E3 := fun z => euclideanUnitChartNormal Q.position z
  have h0_ball : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4096) := mem_ball_self (by norm_num)
  have hν_cont : ContinuousOn ν (ball (0 : ℂ) (1 / 4096)) := fun z hz =>
    (euclideanUnitChartNormal_contDiffAt (Q.analytic z hz).contDiffAt (Q.regular z hz)).continuousAt.continuousWithinAt
  have hν_at0 : ContinuousAt ν 0 := hν_cont.continuousAt (isOpen_ball.mem_nhds h0_ball)
  obtain ⟨r_ν, hr_ν_pos, hr_ν_sub⟩ := Metric.mem_nhds_iff.mp
    (hν_at0.eventually (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 8))))
  let D₀ : ℂ →L[ℝ] E3 := coordinateToEuclidean.toContinuousLinearMap.comp (fderiv ℝ Q.position 0)
  have hD₀_inj : Injective D₀ := surfaceCartesianEquiv.symm.injective.comp (Q.regular 0 h0_ball)
  have hν0_unit : ‖ν 0‖ = 1 := euclideanUnitChartNormal_unit (Q.regular 0 h0_ball)
  have hν0_perp : ∀ v : ℂ, ⟪D₀ v, ν 0⟫ = 0 := fun v =>
    patch_normal_orth_tangent_9j A hx Q h0_ball Q.center _
      (by rw [← A.tangentPlane_eq_of_patch hx Q h0_ball Q.center]; exact ⟨v, rfl⟩)
  obtain ⟨δ_D, hδ_D_pos, hδ_D⟩ := Metric.mem_nhds_iff.mp
    (nearby_regular_chart_normals hD₀_inj hν0_unit hν0_perp (by norm_num : (0 : ℝ) < 1 / 4))
  let postComp : (ℂ →L[ℝ] (Fin 3 → ℝ)) →L[ℝ] (ℂ →L[ℝ] E3) :=
    ContinuousLinearMap.compL ℝ ℂ (Fin 3 → ℝ) E3 coordinateToEuclidean.toContinuousLinearMap
  have hD_cont : ContinuousAt (fun z => postComp (fderiv ℝ Q.position z)) 0 :=
    postComp.continuous.continuousAt.comp
      (((Q.analytic 0 h0_ball).contDiffAt (n := (2 : ℕ))).continuousAt_fderiv (by norm_num))
  obtain ⟨r_D, hr_D_pos, hr_D_sub⟩ := Metric.mem_nhds_iff.mp
    (hD_cont.eventually (ball_mem_nhds D₀ (half_pos hδ_D_pos)))
  let r₁ : ℝ := min d (min (r_ν / 2) (r_D / 2))
  have hr₁_pos : 0 < r₁ := lt_min hd_pos (lt_min (half_pos hr_ν_pos) (half_pos hr_D_pos))
  have hr₁_le_d : r₁ ≤ d := min_le_left _ _
  have hr₁_sub_ball : closedBall (0 : ℂ) r₁ ⊆ ball (0 : ℂ) (1 / 4096) :=
    (closedBall_subset_closedBall hr₁_le_d).trans (closedBall_subset_ball hd_lt)
  have hr₁_ν : ∀ z ∈ closedBall (0 : ℂ) r₁, ‖ν z - ν 0‖ < 1 / 8 := fun z hz => by
    have hlt : dist z 0 < r_ν := lt_of_le_of_lt (mem_closedBall.mp hz)
      (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hr_ν_pos))
    simpa [dist_eq_norm] using hr_ν_sub (mem_ball.mpr hlt)
  have hr₁_D : ∀ z ∈ closedBall (0 : ℂ) r₁, dist (postComp (fderiv ℝ Q.position z)) D₀ < δ_D / 2 := fun z hz => by
    have hlt : dist z 0 < r_D := lt_of_le_of_lt (mem_closedBall.mp hz)
      (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hr_D_pos))
    exact hr_D_sub (mem_ball.mpr hlt)
  have hQ_der_unif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp Q.derivatives
    (closedBall (0 : ℂ) r₁) hr₁_sub_ball (isCompact_closedBall (0 : ℂ) r₁)
  rw [Metric.tendstoUniformlyOn_iff] at hQ_der_unif
  have hnorm_close_ev : ∀ᶠ n in (l : Filter ℕ), ∀ z ∈ closedBall (0 : ℂ) r₁,
      coreNormalDistance (N (Q.parameter n z)) (ν 0) < 1 / 4 := by
    let δ' : ℝ := δ_D / (2 * (‖postComp‖ + 1))
    have hδ'_pos : 0 < δ' := by positivity
    filter_upwards [hQ_der_unif δ' hδ'_pos] with n hder z hz
    have hdist_comp : dist (postComp (fderiv ℝ (fun w => a n • s.position (Q.parameter n w)) z))
        (postComp (fderiv ℝ Q.position z)) < δ_D / 2 := by
      rw [dist_eq_norm, ← map_sub]
      calc ‖postComp (fderiv ℝ (fun w => a n • s.position (Q.parameter n w)) z - fderiv ℝ Q.position z)‖
          ≤ ‖postComp‖ * ‖fderiv ℝ (fun w => a n • s.position (Q.parameter n w)) z - fderiv ℝ Q.position z‖ :=
            postComp.le_opNorm _
        _ = ‖postComp‖ * dist (fderiv ℝ Q.position z) (fderiv ℝ (fun w => a n • s.position (Q.parameter n w)) z) := by
            rw [dist_comm, dist_eq_norm]
        _ ≤ ‖postComp‖ * δ' := mul_le_mul_of_nonneg_left (hder z hz).le (norm_nonneg postComp)
        _ < δ_D / 2 := by
            dsimp only [δ']
            have hlt : ‖postComp‖ < ‖postComp‖ + 1 := lt_add_one _
            have hmul := mul_lt_mul_of_pos_right hlt (show 0 < δ_D / (2 * (‖postComp‖ + 1)) by positivity)
            have heq : (‖postComp‖ + 1) * (δ_D / (2 * (‖postComp‖ + 1))) = δ_D / 2 := by
              field_simp [show ‖postComp‖ + 1 ≠ 0 by positivity]
            linarith
    have hdist_D0 : postComp (fderiv ℝ (fun w => a n • s.position (Q.parameter n w)) z) ∈ ball D₀ δ_D := by
      rw [mem_ball]
      exact lt_of_le_of_lt (dist_triangle _ (postComp (fderiv ℝ Q.position z)) D₀)
        (by linarith [hdist_comp, hr₁_D z hz])
    exact hδ_D hdist_D0 (N (Q.parameter n z)) (hN_unit _) (fun v =>
      patch_param_fderiv_orth_normal_9j s hN_perp A.positive Q n (hr₁_sub_ball hz) v)
  have hQ_param_cont : ∀ n, ContinuousOn (Q.parameter n) (closedBall (0 : ℂ) r₁) := by
    intro n z hz
    have hdiff := Q.differentiable n z (hr₁_sub_ball hz)
    have hpos_diff : DifferentiableAt ℝ (s.position ∘ Q.parameter n) z := by
      have h1 := hdiff.const_smul (a n)⁻¹
      have heq : ((a n)⁻¹ • fun w => a n • s.position (Q.parameter n w)) = s.position ∘ Q.parameter n := by
        ext w j
        change (a n)⁻¹ * (a n * s.position (Q.parameter n w) j) = s.position (Q.parameter n w) j
        rw [← mul_assoc, inv_mul_cancel₀ (A.positive n).ne', one_mul]
      rwa [heq] at h1
    exact ((s.closedEmbedding.isEmbedding.continuousAt_iff (f := Q.parameter n) (x := z)).mpr
      hpos_diff.continuousAt).continuousWithinAt
  have hsign_const_z : ∀ᶠ n in (l : Filter ℕ),
      (∀ z ∈ closedBall (0 : ℂ) r₁, ‖N (Q.parameter n z) - ν 0‖ < 1 / 4) ∨
      (∀ z ∈ closedBall (0 : ℂ) r₁, ‖N (Q.parameter n z) + ν 0‖ < 1 / 4) := by
    filter_upwards [hnorm_close_ev] with n hn
    let K : Set ℂ := closedBall (0 : ℂ) r₁
    have hK_conn : IsPreconnected K := (convex_closedBall (0 : ℂ) r₁).isPreconnected
    have hcont_N : ContinuousOn (fun z => N (Q.parameter n z)) K :=
      hN_cont.comp_continuousOn (hQ_param_cont n)
    let U₁ : Set ℂ := {z | ‖N (Q.parameter n z) - ν 0‖ < 1 / 4}
    let U₂ : Set ℂ := {z | ‖N (Q.parameter n z) + ν 0‖ < 1 / 4}
    have hcov : K ⊆ U₁ ∪ U₂ := fun z hz => by
      have h := hn z hz
      unfold coreNormalDistance at h
      exact min_lt_iff.mp h
    have hdisj : Disjoint U₁ U₂ := Set.disjoint_left.mpr fun z hz1 hz2 => by
      have htri : ‖(2 : ℝ) • ν 0‖ ≤ ‖N (Q.parameter n z) + ν 0‖ + ‖N (Q.parameter n z) - ν 0‖ := by
        have heq : (2 : ℝ) • ν 0 = (N (Q.parameter n z) + ν 0) - (N (Q.parameter n z) - ν 0) := by module
        rw [heq]; exact norm_sub_le _ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos, hν0_unit, mul_one] at htri
      have h1 : ‖N (Q.parameter n z) - ν 0‖ < 1 / 4 := hz1
      have h2 : ‖N (Q.parameter n z) + ν 0‖ < 1 / 4 := hz2
      linarith
    have hsubU₁_open : IsOpen {p : K | p.1 ∈ U₁} := by
      have hcont_sub : Continuous (fun p : K => ‖N (Q.parameter n p.1) - ν 0‖) :=
        ((continuousOn_iff_continuous_domRestrict.mp hcont_N).sub continuous_const).norm
      exact isOpen_lt hcont_sub continuous_const
    have hsubU₂_open : IsOpen {p : K | p.1 ∈ U₂} := by
      have hcont_sub : Continuous (fun p : K => ‖N (Q.parameter n p.1) + ν 0‖) :=
        ((continuousOn_iff_continuous_domRestrict.mp hcont_N).add continuous_const).norm
      exact isOpen_lt hcont_sub continuous_const
    have : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp hK_conn
    have hclop : IsClopen {p : K | p.1 ∈ U₁} := by
      refine ⟨?_, hsubU₁_open⟩
      have heq : ({p : K | p.1 ∈ U₁} : Set K) = ({p : K | p.1 ∈ U₂} : Set K)ᶜ := by
        ext ⟨z, hz⟩; constructor
        · intro h1 h2; exact Set.disjoint_left.mp hdisj h1 h2
        · intro hnot; exact (hcov hz).resolve_right hnot
      rw [heq]; exact hsubU₂_open.isClosed_compl
    rcases isClopen_iff.mp hclop with hemp | huniv
    · right; intro z hz
      have hnot : (⟨z, hz⟩ : K) ∉ ({p : K | p.1 ∈ U₁} : Set K) := by rw [hemp]; exact id
      exact (hcov hz).resolve_left hnot
    · left; intro z hz
      have : (⟨z, hz⟩ : K) ∈ ({p : K | p.1 ∈ U₁} : Set K) := by rw [huniv]; trivial
      exact this
  have hσ_ex : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ᶠ n in (l : Filter ℕ), ∀ z ∈ closedBall (0 : ℂ) r₁, ‖N (Q.parameter n z) - σ • ν 0‖ < 1 / 4 := by
    rcases l.eventually_or.mp hsign_const_z with hpos | hneg
    · exact ⟨1, Or.inl rfl, hpos.mono fun n hn z hz => by simpa using hn z hz⟩
    · exact ⟨-1, Or.inr rfl, hneg.mono fun n hn z hz => by simpa [sub_neg_eq_add] using hn z hz⟩
  obtain ⟨σ, hσ_pm, hσ_ev⟩ := hσ_ex
  let ρ₁ : ℝ := min ρ (c * r₁ / 2)
  have hρ₁_pos : 0 < ρ₁ := lt_min hρ_pos (by positivity)
  have hex_z : ∀ y ∈ L ∩ ball x ρ₁, ∃ z ∈ ball (0 : ℂ) r₁, coordinateToEuclidean (Q.position z) = y := by
    intro y ⟨hyL, hy_ball⟩
    obtain ⟨z, hz_cl, hz_eq⟩ := hcover ⟨hyL, mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy_ball) (min_le_left _ _))⟩
    have hch := hchord z hz_cl 0 (mem_closedBall_self hd_pos.le)
    rw [Q.center, dist_zero_right] at hch
    change c * ‖z‖ ≤ dist ((coordinateToEuclidean ∘ Q.position) z) x at hch
    rw [hz_eq] at hch
    have hlt : dist y x < c * r₁ / 2 := lt_of_lt_of_le (mem_ball.mp hy_ball) (min_le_right _ _)
    have hz_lt : ‖z‖ < r₁ := by nlinarith [hc_pos, hr₁_pos, hch, hlt]
    exact ⟨z, mem_ball_zero_iff.mpr hz_lt, hz_eq⟩
  classical
  let z_of : E3 → ℂ := fun y => if h : y ∈ L ∩ ball x ρ₁ then (hex_z y h).choose else 0
  have hz_of_spec : ∀ y (hy : y ∈ L ∩ ball x ρ₁),
      z_of y ∈ ball (0 : ℂ) r₁ ∧ coordinateToEuclidean (Q.position (z_of y)) = y := by
    intro y hy; simp only [z_of, hy, ↓reduceDIte]; exact (hex_z y hy).choose_spec
  let n_loc : E3 → E3 := fun y => σ • ν (z_of y)
  have hz_of_cont : ContinuousOn z_of (L ∩ ball x ρ₁) := by
    rw [Metric.continuousOn_iff]
    intro y hy ε hε
    refine ⟨c * ε, mul_pos hc_pos hε, fun y' hy' hdist => ?_⟩
    obtain ⟨hzy, hQy⟩ := hz_of_spec y hy
    obtain ⟨hzy', hQy'⟩ := hz_of_spec y' hy'
    have hch := hchord (z_of y') (closedBall_subset_closedBall hr₁_le_d (ball_subset_closedBall hzy'))
      (z_of y) (closedBall_subset_closedBall hr₁_le_d (ball_subset_closedBall hzy))
    rw [hQy', hQy] at hch
    have hmul : c * dist (z_of y') (z_of y) < c * ε := lt_of_le_of_lt hch hdist
    exact lt_of_mul_lt_mul_left hmul hc_pos.le
  have hn_loc_cont : ContinuousOn n_loc (L ∩ ball x ρ₁) :=
    (hν_cont.comp hz_of_cont fun y hy => hr₁_sub_ball (ball_subset_closedBall (hz_of_spec y hy).1)).const_smul σ
  have hQ_val_unif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp Q.values
    (closedBall (0 : ℂ) d) (closedBall_subset_ball hd_lt) (isCompact_closedBall (0 : ℂ) d)
  rw [Metric.tendstoUniformlyOn_iff] at hQ_val_unif
  refine ⟨ρ₁, n_loc, hρ₁_pos, hn_loc_cont, fun y hy => ?_⟩
  obtain ⟨hzy_ball, hQy⟩ := hz_of_spec y hy
  have hzy_in_big : z_of y ∈ ball (0 : ℂ) (1 / 4096) := hr₁_sub_ball (ball_subset_closedBall hzy_ball)
  have hy_reg : y ∈ L \ S := A.leaf_subset_regular hx
    (hsub_leaf ⟨z_of y, closedBall_subset_closedBall hr₁_le_d (ball_subset_closedBall hzy_ball), hQy⟩)
  have hνy_unit : ‖ν (z_of y)‖ = 1 := euclideanUnitChartNormal_unit (Q.regular (z_of y) hzy_in_big)
  have hσ_abs : |σ| = 1 := by rcases hσ_pm with rfl | rfl <;> norm_num
  have hnloc_unit : ‖n_loc y‖ = 1 := by
    dsimp only [n_loc]; rw [norm_smul, Real.norm_eq_abs, hσ_abs, hνy_unit, mul_one]
  have hnloc_perp : ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, n_loc y⟫ = 0 := fun v hv => by
    dsimp only [n_loc]
    rw [real_inner_smul_right, patch_normal_orth_tangent_9j A hy_reg Q hzy_in_big hQy v hv, mul_zero]
  refine ⟨hnloc_unit, hnloc_perp, fun p hp_lim => ?_⟩
  obtain ⟨τ₀, hτ₀_pm, hp_N_lim⟩ :=
    regular_seq_unit_normal_tendsto hN_unit hN_perp A hfiner regular hits outside hy_reg hp_lim
  let n_y := euclideanUnitChartNormal (A.patches y hy_reg).position 0
  have hny_unit : ‖n_y‖ = 1 := euclideanUnitChartNormal_unit ((A.patches y hy_reg).regular 0 h0_ball)
  have hny_eq : n_y = n_loc y ∨ n_y = -n_loc y :=
    two_unit_orth_2d_eq_or_neg_9j (fderiv ℝ Q.position (z_of y)) (Q.regular (z_of y) hzy_in_big)
      hny_unit hnloc_unit
      (fun ζ => patch_normal_orth_tangent_9j A hy_reg (A.patches y hy_reg) h0_ball (A.patches y hy_reg).center _
        (by rw [← A.tangentPlane_eq_of_patch hy_reg Q hzy_in_big hQy]; exact ⟨ζ, rfl⟩))
      (fun ζ => hnloc_perp _ (by rw [← A.tangentPlane_eq_of_patch hy_reg Q hzy_in_big hQy]; exact ⟨ζ, rfl⟩))
  have hp_N_lim' : Tendsto (fun n => N (p n)) (l : Filter ℕ) (𝓝 (τ₀ • n_y)) := hp_N_lim
  have hlim_pm : Tendsto (fun n => N (p n)) (l : Filter ℕ) (𝓝 (n_loc y)) ∨
      Tendsto (fun n => N (p n)) (l : Filter ℕ) (𝓝 (-n_loc y)) := by
    rcases hτ₀_pm with rfl | rfl <;> rcases hny_eq with h | h
    · left; simpa [h] using hp_N_lim'
    · right; simpa [h] using hp_N_lim'
    · right; simpa [h] using hp_N_lim'
    · left; simpa [h] using hp_N_lim'
  rcases hlim_pm with hgood | hbad
  · exact hgood
  · exfalso
    have hy_lt_ρ : dist y x < ρ := lt_of_lt_of_le (mem_ball.mp hy.2) (min_le_left _ _)
    have hp_in_ρ : ∀ᶠ n in (l : Filter ℕ), dist (a n • coordinateToEuclidean (s.position (p n))) x < ρ :=
      hp_lim.eventually (isOpen_ball.mem_nhds (mem_ball.mpr hy_lt_ρ))
    let δ_z : ℝ := r₁ - ‖z_of y‖
    have hδz_pos : 0 < δ_z := sub_pos.mpr (mem_ball_zero_iff.mp hzy_ball)
    have hclose_y : ∀ᶠ n in (l : Filter ℕ),
        dist (a n • coordinateToEuclidean (s.position (p n))) y < c * δ_z / 4 :=
      hp_lim.eventually (ball_mem_nhds y (by positivity))
    have hN_bad_ev : ∀ᶠ n in (l : Filter ℕ), dist (N (p n)) (-n_loc y) < 1 / 4 :=
      hbad.eventually (ball_mem_nhds _ (by norm_num))
    obtain ⟨n, hisol_n, hp_ρ_n, hclose_n, hval_n, hσ_n, hN_bad_n⟩ :=
      (hisol.and (hp_in_ρ.and (hclose_y.and ((hQ_val_unif (c * δ_z / 8) (by positivity)).and
        (hσ_ev.and hN_bad_ev))))).exists
    obtain ⟨z_n, hz_n_ball, hz_n_eq⟩ := hisol_n (p n) hp_ρ_n
    have hval_dist : dist (a n • coordinateToEuclidean (s.position (p n))) (coordinateToEuclidean (Q.position z_n)) <
        c * δ_z / 4 := by
      rw [← hz_n_eq, dist_eq_norm]
      have h1 := hval_n z_n (ball_subset_closedBall hz_n_ball)
      rw [dist_comm, dist_eq_norm] at h1
      have h2 := norm_coord_le_two_norm_9j (a n • s.position (Q.parameter n z_n) - Q.position z_n)
      rw [map_sub, map_smul] at h2
      linarith
    have hQ_dist : dist (coordinateToEuclidean (Q.position z_n)) (coordinateToEuclidean (Q.position (z_of y))) <
        c * δ_z / 2 := by
      rw [hQy]
      have htri := dist_triangle (coordinateToEuclidean (Q.position z_n))
        (a n • coordinateToEuclidean (s.position (p n))) y
      rw [dist_comm (coordinateToEuclidean (Q.position z_n))
        (a n • coordinateToEuclidean (s.position (p n)))] at htri
      have hclose_d : dist (a n • coordinateToEuclidean (s.position (p n))) y < c * δ_z / 4 := hclose_n
      linarith
    have hzn_close : dist z_n (z_of y) < δ_z / 2 := by
      have hch := hchord z_n (ball_subset_closedBall hz_n_ball) (z_of y)
        (closedBall_subset_closedBall hr₁_le_d (ball_subset_closedBall hzy_ball))
      have hmul : c * dist z_n (z_of y) < c * (δ_z / 2) := by linarith
      exact lt_of_mul_lt_mul_left hmul hc_pos.le
    have hzn_in_r1 : z_n ∈ closedBall (0 : ℂ) r₁ := by
      rw [mem_closedBall_zero_iff]
      have htri : ‖z_n‖ ≤ ‖z_n - z_of y‖ + ‖z_of y‖ := by
        simpa [sub_add_cancel] using norm_add_le (z_n - z_of y) (z_of y)
      rw [← dist_eq_norm] at htri
      dsimp only [δ_z] at hzn_close; linarith
    have hN_good : ‖N (p n) - σ • ν 0‖ < 1 / 4 := by rw [← hz_n_eq]; exact hσ_n z_n hzn_in_r1
    have hν_close : ‖n_loc y - σ • ν 0‖ < 1 / 8 := by
      dsimp only [n_loc]
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, hσ_abs, one_mul]
      exact hr₁_ν (z_of y) (ball_subset_closedBall hzy_ball)
    have htri : ‖(2 : ℝ) • (σ • ν 0)‖ ≤ ‖N (p n) - σ • ν 0‖ + ‖N (p n) - (-n_loc y)‖ + ‖n_loc y - σ • ν 0‖ := by
      have heq : (2 : ℝ) • (σ • ν 0) =
          -(N (p n) - σ • ν 0) + (N (p n) - (-n_loc y)) - (n_loc y - σ • ν 0) := by module
      rw [heq]
      calc ‖-(N (p n) - σ • ν 0) + (N (p n) - (-n_loc y)) - (n_loc y - σ • ν 0)‖
          ≤ ‖-(N (p n) - σ • ν 0) + (N (p n) - (-n_loc y))‖ + ‖n_loc y - σ • ν 0‖ := norm_sub_le _ _
        _ ≤ (‖-(N (p n) - σ • ν 0)‖ + ‖N (p n) - (-n_loc y)‖) + ‖n_loc y - σ • ν 0‖ := by
            gcongr; exact norm_add_le _ _
        _ = ‖N (p n) - σ • ν 0‖ + ‖N (p n) - (-n_loc y)‖ + ‖n_loc y - σ • ν 0‖ := by rw [norm_neg]
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos two_pos, hσ_abs,
      hν0_unit, mul_one, mul_one] at htri
    rw [dist_eq_norm] at hN_bad_n
    linarith

/-- Generic flat-plane double-sheetedness from an anti-invariant half-turn fixing the plane's normal. -/
private lemma flat_plane_everywhere_double_of_halfTurn_9j
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (s : PaperSurface)
    {N : s.carrier → E3} (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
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
    (F : s.carrier ≃ₜ s.carrier) (R : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (RE : E3 ≃ₗᵢ[ℝ] E3)
    (hRE_coord : ∀ u, RE (coordinateToEuclidean u) = coordinateToEuclidean (R u))
    (hF_move : ∀ q, s.position (F q) = R (s.position q))
    (hF_anti : ∀ q, N (F q) = - RE (N q))
    (hS_inv : ∀ y, RE y ∈ S ↔ y ∈ S)
    {n₀ : E3} {c : ℝ} (hRE_fix : RE n₀ = n₀) (hflat : IsFlatBlowdownPlane A n₀ c) :
    ∀ y ∈ {z : E3 | ⟪z, n₀⟫ = c} \ S, HasDoubleNormalSheets s N a l S L y := by
  obtain ⟨hn₀_norm, _, ⟨y₀, hy₀_reg, hy₀_P⟩, hP_orth⟩ := hflat
  have horth_y0 : ∀ z ∈ A.leaf y₀, ∀ v ∈ A.tangentPlane z, ⟪coordinateToEuclidean v, n₀⟫ = 0 :=
    hP_orth y₀ hy₀_reg hy₀_P
  obtain ⟨_, hleaf_eq, _, _⟩ :=
    flat_leaf_fills_plane_and_discrete_singularity cm s hN_cont hN_unit hN_perp a shrinks hfiner A
      blowup regular hits outside hy₀_reg hn₀_norm horth_y0
  rw [hy₀_P] at hleaf_eq
  have hdouble_y0 : HasDoubleNormalSheets s N a l S L y₀ := by
    by_contra hsingle_y0
    have hsingle_all : ∀ y ∈ A.leaf y₀, ¬HasDoubleNormalSheets s N a l S L y := fun y hy hdy =>
      hsingle_y0 ((double_normal_sheets_iff_of_leaf hN_cont hN_unit hN_perp hfiner A regular hits outside hy).mpr hdy)
    let U_pos : Set E3 := {y ∈ A.leaf y₀ | ∀ p : ℕ → s.carrier,
      Tendsto (fun n => a n • coordinateToEuclidean (s.position (p n))) (l : Filter ℕ) (𝓝 y) →
      Tendsto (fun n => N (p n)) (l : Filter ℕ) (𝓝 n₀)}
    let U_neg : Set E3 := {y ∈ A.leaf y₀ | ∀ p : ℕ → s.carrier,
      Tendsto (fun n => a n • coordinateToEuclidean (s.position (p n))) (l : Filter ℕ) (𝓝 y) →
      Tendsto (fun n => N (p n)) (l : Filter ℕ) (𝓝 (-n₀))}
    have hloc_sign : ∀ y ∈ A.leaf y₀, ∃ ρ > 0,
        (A.leaf y₀ ∩ ball y ρ ⊆ U_pos) ∨ (A.leaf y₀ ∩ ball y ρ ⊆ U_neg) := by
      intro y hy
      have hy_reg : y ∈ L \ S := A.leaf_subset_regular hy₀_reg hy
      obtain ⟨ρ, n_loc, hρ_pos, hn_cont, hn_spec⟩ :=
        single_sheet_unique_limit_normal_local hN_cont hN_unit hN_perp hfiner A regular hits outside
          hy_reg (hsingle_all y hy)
      have hn_pm : ∀ w ∈ A.leaf y₀ ∩ ball y ρ, n_loc w = n₀ ∨ n_loc w = -n₀ := by
        intro w ⟨hw_leaf, hw_ball⟩
        have hw_reg : w ∈ L \ S := A.leaf_subset_regular hy₀_reg hw_leaf
        obtain ⟨hunit, hperp, _⟩ := hn_spec w ⟨hw_reg.1, hw_ball⟩
        exact two_unit_orth_2d_eq_or_neg_9j (fderiv ℝ (A.patches w hw_reg).position 0)
          ((A.patches w hw_reg).regular 0 (mem_ball_self (by norm_num))) hunit hn₀_norm
          (fun ζ => hperp _ (by
            rw [← A.tangentPlane_eq_of_patch hw_reg (A.patches w hw_reg)
              (mem_ball_self (by norm_num)) (A.patches w hw_reg).center]; exact ⟨ζ, rfl⟩))
          (fun ζ => horth_y0 w hw_leaf _ (by
            rw [← A.tangentPlane_eq_of_patch hw_reg (A.patches w hw_reg)
              (mem_ball_self (by norm_num)) (A.patches w hw_reg).center]; exact ⟨ζ, rfl⟩))
      obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.continuousOn_iff.mp hn_cont y ⟨hy_reg.1, mem_ball_self hρ_pos⟩ 1 zero_lt_one
      let ρ' := min ρ r₂
      have hρ'_pos : 0 < ρ' := lt_min hρ_pos hr₂_pos
      rcases hn_pm y ⟨hy, mem_ball_self hρ_pos⟩ with hy_pos | hy_neg
      · refine ⟨ρ', hρ'_pos, Or.inl fun w ⟨hw_leaf, hw_ball⟩ => ⟨hw_leaf, fun p hp => ?_⟩⟩
        have hw_ρ : w ∈ ball y ρ := mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hw_ball) (min_le_left _ _))
        have hw_r2 : dist w y < r₂ := lt_of_lt_of_le (mem_ball.mp hw_ball) (min_le_right _ _)
        have hw_reg : w ∈ L \ S := A.leaf_subset_regular hy₀_reg hw_leaf
        have hclose : dist (n_loc w) (n_loc y) < 1 := hr₂_sub w ⟨hw_reg.1, hw_ρ⟩ hw_r2
        have hnw_eq : n_loc w = n₀ := by
          rcases hn_pm w ⟨hw_leaf, hw_ρ⟩ with h | h
          · exact h
          · exfalso; rw [h, hy_pos, dist_eq_norm] at hclose
            have h2 : ‖-n₀ - n₀‖ = 2 := by
              rw [show -n₀ - n₀ = (-2 : ℝ) • n₀ by module, norm_smul, Real.norm_eq_abs, hn₀_norm]; norm_num
            linarith
        rw [← hnw_eq]; exact (hn_spec w ⟨hw_reg.1, hw_ρ⟩).2.2 p hp
      · refine ⟨ρ', hρ'_pos, Or.inr fun w ⟨hw_leaf, hw_ball⟩ => ⟨hw_leaf, fun p hp => ?_⟩⟩
        have hw_ρ : w ∈ ball y ρ := mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hw_ball) (min_le_left _ _))
        have hw_r2 : dist w y < r₂ := lt_of_lt_of_le (mem_ball.mp hw_ball) (min_le_right _ _)
        have hw_reg : w ∈ L \ S := A.leaf_subset_regular hy₀_reg hw_leaf
        have hclose : dist (n_loc w) (n_loc y) < 1 := hr₂_sub w ⟨hw_reg.1, hw_ρ⟩ hw_r2
        have hnw_eq : n_loc w = -n₀ := by
          rcases hn_pm w ⟨hw_leaf, hw_ρ⟩ with h | h
          · exfalso; rw [h, hy_neg, dist_eq_norm, sub_neg_eq_add] at hclose
            have h2 : ‖n₀ + n₀‖ = 2 := by
              rw [show n₀ + n₀ = (2 : ℝ) • n₀ by module, norm_smul, Real.norm_eq_abs, hn₀_norm]; norm_num
            linarith
          · exact h
        rw [← hnw_eq]; exact (hn_spec w ⟨hw_reg.1, hw_ρ⟩).2.2 p hp
    have hex_seq : ∀ y ∈ A.leaf y₀, ∃ p : ℕ → s.carrier,
        Tendsto (fun n => a n • coordinateToEuclidean (s.position (p n))) (l : Filter ℕ) (𝓝 y) := by
      intro y hy
      have hy_reg : y ∈ L \ S := A.leaf_subset_regular hy₀_reg hy
      let P := A.patches y hy_reg
      refine ⟨fun n => P.parameter n 0, ?_⟩
      have h1 := P.values.tendsto_at (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4096))
      have h2 := coordinateToEuclidean.continuous.continuousAt.tendsto.comp h1
      simpa only [comp_def, map_smul, P.center] using h2
    have hdisj : Disjoint U_pos U_neg := Set.disjoint_left.mpr fun y h1 h2 => by
      obtain ⟨p, hp⟩ := hex_seq y h1.1
      have heq : n₀ = -n₀ := tendsto_nhds_unique (h1.2 p hp) (h2.2 p hp)
      have h2e : ‖(2 : ℝ) • n₀‖ = 0 := by
        rw [show (2 : ℝ) • n₀ = n₀ - (-n₀) by module, ← heq, sub_self, norm_zero]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos, hn₀_norm, mul_one] at h2e
      norm_num at h2e
    have hstep_pres : ∀ u v : E3, A.directStep u v → (u ∈ U_pos ↔ v ∈ U_pos) := by
      intro u v hstep
      by_cases hu_leaf : u ∈ A.leaf y₀
      · have hv_leaf : v ∈ A.leaf y₀ := Relation.EqvGen.trans _ _ _ hu_leaf (Relation.EqvGen.rel _ _ hstep)
        obtain ⟨hu_reg, _, r, hr_pos, hr_le, hreg_ball, z_v, hz_v, hPv⟩ := hstep
        let P := A.patches u hu_reg
        let B : Set ℂ := ball (0 : ℂ) r
        have hB_conn : IsPreconnected B := (convex_ball (0 : ℂ) r).isPreconnected
        have hP_in_leaf : ∀ z ∈ B, coordinateToEuclidean (P.position z) ∈ A.leaf y₀ := fun z hz =>
          Relation.EqvGen.trans _ _ _ hu_leaf (Relation.EqvGen.rel _ _
            ⟨hu_reg, hreg_ball z hz, r, hr_pos, hr_le, hreg_ball, z, hz, rfl⟩)
        have hP_cont : ContinuousOn (fun z => coordinateToEuclidean (P.position z)) B :=
          fun z hz => (coordinateToEuclidean.continuous.continuousAt.comp
            (P.analytic z (ball_subset_ball hr_le hz)).continuousAt).continuousWithinAt
        let S₁ : Set B := {z : B | coordinateToEuclidean (P.position z.1) ∈ U_pos}
        let S₂ : Set B := {z : B | coordinateToEuclidean (P.position z.1) ∈ U_neg}
        have hS₁_open : IsOpen S₁ := by
          rw [Metric.isOpen_iff]; intro ⟨z, hz⟩ hz1
          obtain ⟨ρ, hρ_pos, hρ_or⟩ := hloc_sign _ (hP_in_leaf z hz)
          have hsub_pos : A.leaf y₀ ∩ ball (coordinateToEuclidean (P.position z)) ρ ⊆ U_pos :=
            hρ_or.resolve_right fun hsub_neg => Set.disjoint_left.mp hdisj hz1
              (hsub_neg ⟨hP_in_leaf z hz, mem_ball_self hρ_pos⟩)
          obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hP_cont z hz ρ hρ_pos
          exact ⟨δ, hδ_pos, fun ⟨w, hw⟩ hw_d => hsub_pos ⟨hP_in_leaf w hw, hδ w hw hw_d⟩⟩
        have hS₂_open : IsOpen S₂ := by
          rw [Metric.isOpen_iff]; intro ⟨z, hz⟩ hz2
          obtain ⟨ρ, hρ_pos, hρ_or⟩ := hloc_sign _ (hP_in_leaf z hz)
          have hsub_neg : A.leaf y₀ ∩ ball (coordinateToEuclidean (P.position z)) ρ ⊆ U_neg :=
            hρ_or.resolve_left fun hsub_pos => Set.disjoint_left.mp hdisj
              (hsub_pos ⟨hP_in_leaf z hz, mem_ball_self hρ_pos⟩) hz2
          obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hP_cont z hz ρ hρ_pos
          exact ⟨δ, hδ_pos, fun ⟨w, hw⟩ hw_d => hsub_neg ⟨hP_in_leaf w hw, hδ w hw hw_d⟩⟩
        have hcov : ∀ z : B, z ∈ S₁ ∨ z ∈ S₂ := fun ⟨z, hz⟩ => by
          obtain ⟨ρ, hρ_pos, hρ_or⟩ := hloc_sign _ (hP_in_leaf z hz)
          rcases hρ_or with h1 | h2
          · exact Or.inl (h1 ⟨hP_in_leaf z hz, mem_ball_self hρ_pos⟩)
          · exact Or.inr (h2 ⟨hP_in_leaf z hz, mem_ball_self hρ_pos⟩)
        have hclop : IsClopen S₁ := by
          refine ⟨?_, hS₁_open⟩
          have heq : S₁ = S₂ᶜ := by
            ext z; constructor
            · intro h1 h2; exact Set.disjoint_left.mp hdisj h1 h2
            · intro hnot; exact (hcov z).resolve_right hnot
          rw [heq]; exact hS₂_open.isClosed_compl
        have : PreconnectedSpace B := isPreconnected_iff_preconnectedSpace.mp hB_conn
        rcases isClopen_iff.mp hclop with hemp | huniv
        · constructor
          · intro hu1
            have h0m : (⟨0, mem_ball_self hr_pos⟩ : B) ∈ S₁ := by
              change coordinateToEuclidean (P.position 0) ∈ U_pos; rw [P.center]; exact hu1
            rw [hemp] at h0m; exact h0m.elim
          · intro hv1
            have hvm : (⟨z_v, hz_v⟩ : B) ∈ S₁ := by
              change coordinateToEuclidean (P.position z_v) ∈ U_pos; rw [hPv]; exact hv1
            rw [hemp] at hvm; exact hvm.elim
        · constructor
          · intro _
            have hvm : (⟨z_v, hz_v⟩ : B) ∈ S₁ := by rw [huniv]; trivial
            change coordinateToEuclidean (P.position z_v) ∈ U_pos at hvm; rwa [hPv] at hvm
          · intro _
            have h0m : (⟨0, mem_ball_self hr_pos⟩ : B) ∈ S₁ := by rw [huniv]; trivial
            change coordinateToEuclidean (P.position 0) ∈ U_pos at h0m; rwa [P.center] at h0m
      · have hv_not : v ∉ A.leaf y₀ := fun hv => hu_leaf
          (Relation.EqvGen.trans _ _ _ hv (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hstep)))
        exact ⟨fun h => (hu_leaf h.1).elim, fun h => (hv_not h.1).elim⟩
    have hleaf_pres_gen : ∀ u v : E3, Relation.EqvGen A.directStep u v → (u ∈ U_pos ↔ v ∈ U_pos) := by
      intro u v huv
      induction huv with
      | rel a b hstep => exact hstep_pres a b hstep
      | refl a => exact Iff.rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
    have hleaf_pres : ∀ y ∈ A.leaf y₀, (y₀ ∈ U_pos ↔ y ∈ U_pos) := fun y hy => hleaf_pres_gen y₀ y hy
    have hRy₀_in : RE y₀ ∈ A.leaf y₀ := by
      rw [hleaf_eq]
      refine ⟨?_, fun hS => hy₀_reg.2 ((hS_inv y₀).mp hS)⟩
      change ⟪RE y₀, n₀⟫ = c
      calc ⟪RE y₀, n₀⟫ = ⟪RE y₀, RE n₀⟫ := by rw [hRE_fix]
        _ = ⟪y₀, n₀⟫ := RE.inner_map_map y₀ n₀
        _ = c := hy₀_P
    obtain ⟨p, hp_lim⟩ := hex_seq y₀ (A.mem_leaf_self y₀)
    have hFp_lim : Tendsto (fun n => a n • coordinateToEuclidean (s.position (F (p n))))
        (l : Filter ℕ) (𝓝 (RE y₀)) := by
      have h1 := RE.continuous.continuousAt.tendsto.comp hp_lim
      refine h1.congr fun n => ?_
      change RE (a n • coordinateToEuclidean (s.position (p n))) = _
      rw [map_smul, hRE_coord, ← hF_move]
    obtain ⟨ρ, hρ_pos, hρ_or⟩ := hloc_sign y₀ (A.mem_leaf_self y₀)
    rcases hρ_or with hpos | hneg
    · have hy₀_pos : y₀ ∈ U_pos := hpos ⟨A.mem_leaf_self y₀, mem_ball_self hρ_pos⟩
      have hRy₀_pos : RE y₀ ∈ U_pos := (hleaf_pres _ hRy₀_in).mp hy₀_pos
      have hlim1 : Tendsto (fun n => N (F (p n))) (l : Filter ℕ) (𝓝 n₀) := hRy₀_pos.2 (F ∘ p) hFp_lim
      have hlim2 : Tendsto (fun n => N (F (p n))) (l : Filter ℕ) (𝓝 (-n₀)) := by
        have h1 : Tendsto (fun n => -(RE (N (p n)))) (l : Filter ℕ) (𝓝 (-(RE n₀))) :=
          (continuous_neg.comp RE.continuous).continuousAt.tendsto.comp (hy₀_pos.2 p hp_lim)
        rw [hRE_fix] at h1
        exact h1.congr fun n => (hF_anti (p n)).symm
      have heq := tendsto_nhds_unique hlim1 hlim2
      have h2e : ‖(2 : ℝ) • n₀‖ = 0 := by
        rw [show (2 : ℝ) • n₀ = n₀ - (-n₀) by module, ← heq, sub_self, norm_zero]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos, hn₀_norm, mul_one] at h2e
      norm_num at h2e
    · have hy₀_neg : y₀ ∈ U_neg := hneg ⟨A.mem_leaf_self y₀, mem_ball_self hρ_pos⟩
      have hRy₀_not_pos : RE y₀ ∉ U_pos := fun h =>
        Set.disjoint_left.mp hdisj ((hleaf_pres _ hRy₀_in).mpr h) hy₀_neg
      obtain ⟨ρ2, hρ2_pos, hρ2_or⟩ := hloc_sign (RE y₀) hRy₀_in
      have hRy₀_neg : RE y₀ ∈ U_neg :=
        (hρ2_or.resolve_left fun h => hRy₀_not_pos (h ⟨hRy₀_in, mem_ball_self hρ2_pos⟩))
          ⟨hRy₀_in, mem_ball_self hρ2_pos⟩
      have hlim1 : Tendsto (fun n => N (F (p n))) (l : Filter ℕ) (𝓝 (-n₀)) := hRy₀_neg.2 (F ∘ p) hFp_lim
      have hlim2 : Tendsto (fun n => N (F (p n))) (l : Filter ℕ) (𝓝 n₀) := by
        have h1 : Tendsto (fun n => -(RE (N (p n)))) (l : Filter ℕ) (𝓝 (-(RE (-n₀)))) :=
          (continuous_neg.comp RE.continuous).continuousAt.tendsto.comp (hy₀_neg.2 p hp_lim)
        rw [map_neg, hRE_fix, neg_neg] at h1
        exact h1.congr fun n => (hF_anti (p n)).symm
      have heq := tendsto_nhds_unique hlim2 hlim1
      have h2e : ‖(2 : ℝ) • n₀‖ = 0 := by
        rw [show (2 : ℝ) • n₀ = n₀ - (-n₀) by module, ← heq, sub_self, norm_zero]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos, hn₀_norm, mul_one] at h2e
      norm_num at h2e
  intro y hy
  have hy_leaf : y ∈ A.leaf y₀ := hleaf_eq.symm ▸ hy
  exact (double_normal_sheets_iff_of_leaf hN_cont hN_unit hN_perp hfiner A regular hits outside hy_leaf).mp hdouble_y0

/-- **Theorem 3a**: Every flat horizontal blowdown plane `IsFlatBlowdownPlane A e3 c` is
automatically **everywhere double-sheeted**! -/
theorem horizontal_flat_plane_everywhere_double
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {N : s.carrier → E3} (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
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
    {c : ℝ} (hflat : IsFlatBlowdownPlane A e3 c) :
    ∀ y ∈ {z : E3 | ⟪z, e3⟫ = c} \ S, HasDoubleNormalSheets s N a l S L y := by
  obtain ⟨_, g, _, hg_move, _, hg_anti, _, _⟩ :=
    paper_two_axis_halfTurn_normal_anti s horizontal vertical hN_cont hN_unit hN_perp
  obtain ⟨_, _, _, _, _, _, hSZ, _⟩ :=
    paper_two_axis_blowdown_symmetry s horizontal vertical a A.positive blowup regular hits outside
  exact flat_plane_everywhere_double_of_halfTurn_9j cm s hN_cont hN_unit hN_perp a shrinks hfiner A
    blowup regular hits outside g halfTurnZ_linEquiv halfTurnZ_E3 halfTurnZ_E3_coord hg_move hg_anti hSZ
    (by apply PiLp.ext; intro j; fin_cases j <;> simp [e3, halfTurnZ_E3, halfTurnZ]) hflat

/-- **Theorem 3b**: Every flat `e1`-blowdown plane `IsFlatBlowdownPlane A e1 c` is
automatically **everywhere double-sheeted**! -/
theorem x1_flat_plane_everywhere_double
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {N : s.carrier → E3} (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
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
    {c : ℝ} (hflat : IsFlatBlowdownPlane A e1 c) :
    ∀ y ∈ {z : E3 | ⟪z, e1⟫ = c} \ S, HasDoubleNormalSheets s N a l S L y := by
  obtain ⟨f, _, hf_move, _, hf_anti, _, _, _⟩ :=
    paper_two_axis_halfTurn_normal_anti s horizontal vertical hN_cont hN_unit hN_perp
  obtain ⟨_, _, _, _, _, hSX, _, _⟩ :=
    paper_two_axis_blowdown_symmetry s horizontal vertical a A.positive blowup regular hits outside
  exact flat_plane_everywhere_double_of_halfTurn_9j cm s hN_cont hN_unit hN_perp a shrinks hfiner A
    blowup regular hits outside f halfTurnX_linEquiv halfTurnX_E3 halfTurnX_E3_coord hf_move hf_anti hSX
    (by apply PiLp.ext; intro j; fin_cases j <;> simp [e1, halfTurnX_E3, halfTurnX]) hflat

/-- **Theorem 4**: On ANY single-sheeted regular blowdown leaf `Λ = A.leaf x`, no `2π`-periodic
continuous loop `γ(θ) = ![r cos θ, r sin θ, u θ]` in `Λ` can stay non-vertical
(`![0, 0, 1] ∉ A.tangentPlane (γ θ)`)! -/
theorem single_sheet_R3_invariant_no_closed_nonvertical_loop
    (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {N : s.carrier → E3} (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x : E3} (hx : x ∈ L \ S) (hsingle : ¬HasDoubleNormalSheets s N a l S L x)
    {r : ℝ} {u : ℝ → ℝ} (hu_cont : Continuous u) (hu_per : ∀ θ, u (θ + 2 * Real.pi) = u θ)
    (hγ_leaf : ∀ θ, coordinateToEuclidean ![r * Real.cos θ, r * Real.sin θ, u θ] ∈ A.leaf x)
    (hnonvert : ∀ θ, (![0, 0, 1] : Fin 3 → ℝ) ∉ A.tangentPlane
      (coordinateToEuclidean ![r * Real.cos θ, r * Real.sin θ, u θ])) :
    False := by
  obtain ⟨_, g, _, hg_move, _, _, _, hg_anti2⟩ :=
    paper_two_axis_halfTurn_normal_anti s horizontal vertical hN_cont hN_unit hN_perp
  let γ : ℝ → E3 := fun θ => coordinateToEuclidean ![r * Real.cos θ, r * Real.sin θ, u θ]
  have hγ_cont : Continuous γ :=
    coordinateToEuclidean.continuous.comp (continuous_pi fun j => by
      fin_cases j
      · exact continuous_const.mul Real.continuous_cos
      · exact continuous_const.mul Real.continuous_sin
      · exact hu_cont)
  have hex_seq : ∀ θ, ∃ p : ℕ → s.carrier,
      Tendsto (fun n => a n • coordinateToEuclidean (s.position (p n))) (l : Filter ℕ) (𝓝 (γ θ)) := by
    intro θ
    have hreg := A.leaf_subset_regular hx (hγ_leaf θ)
    let P := A.patches (γ θ) hreg
    refine ⟨fun n => P.parameter n 0, ?_⟩
    have h1 := P.values.tendsto_at (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4096))
    have h2 := coordinateToEuclidean.continuous.continuousAt.tendsto.comp h1
    simpa only [comp_def, map_smul, P.center] using h2
  have hloc : ∀ θ : ℝ, ∃ (δ : ℝ) (n_loc : E3 → E3), 0 < δ ∧
      ContinuousOn n_loc (L ∩ ball (γ θ) δ) ∧
      ∀ θ', dist (γ θ') (γ θ) < δ →
        ‖n_loc (γ θ')‖ = 1 ∧ (n_loc (γ θ')) 2 ≠ 0 ∧
        ∀ p : ℕ → s.carrier,
          Tendsto (fun n => a n • coordinateToEuclidean (s.position (p n))) (l : Filter ℕ) (𝓝 (γ θ')) →
          Tendsto (fun n => N (p n)) (l : Filter ℕ) (𝓝 (n_loc (γ θ'))) := by
    intro θ
    have hreg := A.leaf_subset_regular hx (hγ_leaf θ)
    have hsing_θ : ¬HasDoubleNormalSheets s N a l S L (γ θ) := fun hd =>
      hsingle ((double_normal_sheets_iff_of_leaf hN_cont hN_unit hN_perp hfiner A regular hits outside (hγ_leaf θ)).mpr hd)
    obtain ⟨ρ, n_loc, hρ_pos, hn_cont, hn_spec⟩ :=
      single_sheet_unique_limit_normal_local hN_cont hN_unit hN_perp hfiner A regular hits outside hreg hsing_θ
    refine ⟨ρ, n_loc, hρ_pos, hn_cont, fun θ' hdist => ?_⟩
    have hreg' := A.leaf_subset_regular hx (hγ_leaf θ')
    obtain ⟨hunit, hperp, hlim⟩ := hn_spec (γ θ') ⟨hreg'.1, mem_ball.mpr hdist⟩
    refine ⟨hunit, ?_, hlim⟩
    intro h0
    apply hnonvert θ'
    rw [A.mem_tangentPlane_iff_normalProjection_zero hreg']
    unfold BlowdownRegularAtlas.normalProjection
    simp only [hreg', ↓reduceDIte, unorientedNormalProj_apply]
    let n_y := euclideanUnitChartNormal (A.patches (γ θ') hreg').position 0
    have hny_unit : ‖n_y‖ = 1 :=
      euclideanUnitChartNormal_unit ((A.patches (γ θ') hreg').regular 0 (mem_ball_self (by norm_num)))
    have hny_eq : n_y = n_loc (γ θ') ∨ n_y = -n_loc (γ θ') :=
      two_unit_orth_2d_eq_or_neg_9j (fderiv ℝ (A.patches (γ θ') hreg').position 0)
        ((A.patches (γ θ') hreg').regular 0 (mem_ball_self (by norm_num))) hny_unit hunit
        (fun ζ => patch_normal_orth_tangent_9j A hreg' (A.patches (γ θ') hreg')
          (mem_ball_self (by norm_num)) (A.patches (γ θ') hreg').center _ (by
          rw [← A.tangentPlane_eq_of_patch hreg' (A.patches (γ θ') hreg')
            (mem_ball_self (by norm_num)) (A.patches (γ θ') hreg').center]; exact ⟨ζ, rfl⟩))
        (fun ζ => hperp _ (by
          rw [← A.tangentPlane_eq_of_patch hreg' (A.patches (γ θ') hreg')
            (mem_ball_self (by norm_num)) (A.patches (γ θ') hreg').center]; exact ⟨ζ, rfl⟩))
    have hny2 : n_y 2 = 0 := by
      rcases hny_eq with h | h
      · rw [h]; exact h0
      · rw [h]; change -(n_loc (γ θ') 2) = 0; rw [h0]; ring
    have hdot0 : ⟪n_y, coordinateToEuclidean ![0, 0, 1]⟫ = 0 := by
      rw [inner_eq_dot]; simp [dotProduct, Fin.sum_univ_three, hny2]
    rw [hdot0, zero_smul]
  choose δ n_loc hδ_pos hn_cont hn_spec using hloc
  let nz : ℝ → ℝ := fun θ => (n_loc θ (γ θ)) 2
  have hnz_unique : ∀ θ (p : ℕ → s.carrier),
      Tendsto (fun n => a n • coordinateToEuclidean (s.position (p n))) (l : Filter ℕ) (𝓝 (γ θ)) →
      Tendsto (fun n => (N (p n)) 2) (l : Filter ℕ) (𝓝 (nz θ)) := by
    intro θ p hp
    have hlim := (hn_spec θ θ (by rw [dist_self]; exact hδ_pos θ)).2.2 p hp
    have hproj : Continuous (fun v : E3 => v 2) :=
      (continuous_apply 2).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous
    exact hproj.continuousAt.tendsto.comp hlim
  have hnz_cont : Continuous nz := by
    rw [continuous_iff_continuousAt]
    intro θ
    have hnear : ∀ᶠ θ' in 𝓝 θ, dist (γ θ') (γ θ) < δ θ :=
      hγ_cont.continuousAt.eventually (ball_mem_nhds (γ θ) (hδ_pos θ))
    have hagree : nz =ᶠ[𝓝 θ] fun θ' => (n_loc θ (γ θ')) 2 := by
      filter_upwards [hnear] with θ' hdist
      obtain ⟨p, hp⟩ := hex_seq θ'
      have h1 := hnz_unique θ' p hp
      have h2 := ((continuous_apply 2).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous).continuousAt.tendsto.comp
        ((hn_spec θ θ' hdist).2.2 p hp)
      exact tendsto_nhds_unique h1 h2
    have hcont_rhs : ContinuousAt (fun θ' => (n_loc θ (γ θ')) 2) θ := by
      have hproj : Continuous (fun v : E3 => v 2) :=
        (continuous_apply 2).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous
      have h1 : ContinuousAt (fun θ' => n_loc θ (γ θ')) θ := by
        rw [Metric.continuousAt_iff]
        intro ε hε
        obtain ⟨r_n, hr_n_pos, hr_n⟩ := Metric.continuousOn_iff.mp (hn_cont θ) (γ θ)
          ⟨(A.leaf_subset_regular hx (hγ_leaf θ)).1, mem_ball_self (hδ_pos θ)⟩ ε hε
        obtain ⟨r_g, hr_g_pos, hr_g⟩ := Metric.continuousAt_iff.mp hγ_cont.continuousAt
          (min (δ θ) r_n) (lt_min (hδ_pos θ) hr_n_pos)
        refine ⟨r_g, hr_g_pos, fun θ' hθ' => ?_⟩
        have hd := hr_g hθ'
        exact hr_n (γ θ') ⟨(A.leaf_subset_regular hx (hγ_leaf θ')).1,
          mem_ball.mpr (lt_of_lt_of_le hd (min_le_left _ _))⟩ (lt_of_lt_of_le hd (min_le_right _ _))
      exact hproj.continuousAt.comp h1
    exact hcont_rhs.congr hagree.symm
  have hnz_ne : ∀ θ, nz θ ≠ 0 := fun θ => (hn_spec θ θ (by rw [dist_self]; exact hδ_pos θ)).2.1
  let f : ℝ → ℝ := fun θ => u θ - u (θ + Real.pi)
  have hf_cont : Continuous f := hu_cont.sub (hu_cont.comp (continuous_id.add continuous_const))
  have hf_pi : f Real.pi = -f 0 := by
    dsimp only [f]
    have h2pi : Real.pi + Real.pi = 0 + 2 * Real.pi := by ring
    rw [h2pi, hu_per 0, zero_add]
    ring
  have h0_ex : ∃ θ₀ ∈ Icc (0 : ℝ) Real.pi, f θ₀ = 0 := by
    rcases le_total (f 0) 0 with hle | hge
    · exact intermediate_value_Icc Real.pi_pos.le hf_cont.continuousOn ⟨hle, by linarith⟩
    · exact intermediate_value_Icc' Real.pi_pos.le hf_cont.continuousOn ⟨by linarith, hge⟩
  obtain ⟨θ₀, _, hf₀⟩ := h0_ex
  have hu_eq : u (θ₀ + Real.pi) = u θ₀ := (sub_eq_zero.mp hf₀).symm
  have hγ_halfTurn : γ (θ₀ + Real.pi) = halfTurnZ_E3 (γ θ₀) := by
    apply PiLp.ext; intro j; fin_cases j
    · change r * Real.cos (θ₀ + Real.pi) = -(r * Real.cos θ₀)
      rw [Real.cos_add_pi]; ring
    · change r * Real.sin (θ₀ + Real.pi) = -(r * Real.sin θ₀)
      rw [Real.sin_add_pi]; ring
    · change u (θ₀ + Real.pi) = u θ₀; exact hu_eq
  obtain ⟨p, hp⟩ := hex_seq θ₀
  have hgp : Tendsto (fun n => a n • coordinateToEuclidean (s.position (g (p n))))
      (l : Filter ℕ) (𝓝 (γ (θ₀ + Real.pi))) := by
    rw [hγ_halfTurn]
    have h1 := halfTurnZ_E3.continuous.continuousAt.tendsto.comp hp
    refine h1.congr fun n => ?_
    change halfTurnZ_E3 (a n • coordinateToEuclidean (s.position (p n))) = _
    rw [map_smul, halfTurnZ_E3_coord, ← hg_move]
  have hnz_flip : nz (θ₀ + Real.pi) = - nz θ₀ := by
    have h1 := hnz_unique (θ₀ + Real.pi) (g ∘ p) hgp
    have h2 : Tendsto (fun n => (N (g (p n))) 2) (l : Filter ℕ) (𝓝 (- nz θ₀)) :=
      (hnz_unique θ₀ p hp).neg.congr fun n => (hg_anti2 (p n)).symm
    exact tendsto_nhds_unique h1 h2
  have hnz_zero : ∃ θ' ∈ Icc θ₀ (θ₀ + Real.pi), nz θ' = 0 := by
    rcases le_total (nz θ₀) 0 with hle | hge
    · exact intermediate_value_Icc (by linarith [Real.pi_pos]) hnz_cont.continuousOn ⟨hle, by linarith⟩
    · exact intermediate_value_Icc' (by linarith [Real.pi_pos]) hnz_cont.continuousOn ⟨by linarith, hge⟩
  obtain ⟨θ', _, h0'⟩ := hnz_zero
  exact hnz_ne θ' h0'

end TwoAxisHelicoid.Paper
