import TwoAxisHelicoid.TwoAxisSlabExteriorAndFlatClosure
import TwoAxisHelicoid.PaperRawRegularUniformLeafDisks
import TwoAxisHelicoid.PaperTransverseRegularNormalProjection
import TwoAxisHelicoid.MinimalGraphDivergenceDifference

/-!
# Track A2-9d: Unconditional Two-Near-Sheets Bridge & Regular Closure Leaf-Saturation

Pure-axiom, zero-`TraceData` bridging module combining our Track A1 + Track A2 Modules 1–9c
with AUX's sealed `PaperRawRegularUniformLeafDisks`, `PaperTransverseRegularNormalProjection`,
and `PaperTwoNearSheetsCenterCurvature`:

1. `paper_unconditional_two_near_sheets_estimate : TwoNearSheetsCurvatureEstimate`:
   discharges CM IV Corollary 0.4 unconditionally from Track A1
   `paper_unconditional_one_sided_disk_estimate` + `PaperTwoNearSheetsCenterCurvature`.
2. `regular_closure_leaf_saturated`:
   for ANY blowdown regular atlas `(S, L, l, A)` and ANY leaf-saturated subset `E ⊆ L \ S`,
   every regular point in `closure E` carries its entire leaf inside `closure E`:
   `y ∈ closure E → y ∈ L \ S → A.leaf y ⊆ closure E`
   (proved via uniform bi-Lipschitz leaf disks + transverse continuity of normal projections
   + `minimal_graph_separation_harnack` + `Relation.EqvGen` induction).
3. `leaf_closure_halfspace_contains_flat_plane`,
   `leaf_closure_upper_halfspace_contains_flat_plane`,
   `leaf_closure_two_axis_halfspace_normal`, and
   `leaf_closure_slab_contains_min_max_planes`:
   plugs `closure (A.leaf x)` directly into Module 9b's Hoffman–Meeks Halfspace Lamination
   Theorem whenever `Disjoint (closure (A.leaf x)) S`!
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-! ### Part 2: Local Minimal-Graph Extraction & Harnack Transfer on Regular Patches -/

/-- Quantitative angle bound from operator-norm closeness of unoriented normal projections. -/
private lemma inner_normal_le_of_unorientedNormalProj_dist {n₀ n_y : E3}
    (hn₀ : ‖n₀‖ = 1) (hny : ‖n_y‖ = 1) {ε : ℝ} (hε : 0 < ε)
    (hproj : ‖unorientedNormalProj n_y - unorientedNormalProj n₀‖ < ε)
    {v : E3} (hv : ⟪v, n_y⟫ = 0) :
    |⟪v, n₀⟫| ≤ 2 * ε * ‖v‖ := by
  have happ : ‖(unorientedNormalProj n_y - unorientedNormalProj n₀) n₀‖ < ε := by
    have h1 := ContinuousLinearMap.le_opNorm (unorientedNormalProj n_y - unorientedNormalProj n₀) n₀
    rw [hn₀, mul_one] at h1
    exact lt_of_le_of_lt h1 hproj
  have hval : (unorientedNormalProj n_y - unorientedNormalProj n₀) n₀ = ⟪n_y, n₀⟫ • n_y - n₀ := by
    simp [unorientedNormalProj, hn₀]
  rw [hval] at happ
  have hsq : 1 - ⟪n_y, n₀⟫ ^ 2 < ε ^ 2 := by
    have hnorm_sq : ‖⟪n_y, n₀⟫ • n_y - n₀‖ ^ 2 = 1 - ⟪n_y, n₀⟫ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn₀, hny, real_inner_comm n₀ n_y]
      simp; ring
    have hlt_sq : ‖⟪n_y, n₀⟫ • n_y - n₀‖ ^ 2 < ε ^ 2 :=
      pow_lt_pow_left₀ happ (norm_nonneg _) two_ne_zero
    linarith
  let σ : ℝ := if 0 ≤ ⟪n_y, n₀⟫ then 1 else -1
  have hσ_abs : σ * ⟪n_y, n₀⟫ = |⟪n_y, n₀⟫| := by
    dsimp [σ]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
  have hσ_sq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have habs_le : |⟪n_y, n₀⟫| ≤ 1 := by
    have hcs := abs_real_inner_le_norm n_y n₀
    rw [hny, hn₀, mul_one] at hcs
    exact hcs
  have hdiff_sq : ‖n_y - σ • n₀‖ ^ 2 ≤ (2 * ε) ^ 2 := by
    have h1 : ‖n_y - σ • n₀‖ ^ 2 = 2 * (1 - |⟪n_y, n₀⟫|) := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn₀, hny, real_inner_comm n₀ n_y]
      simp only [conj_trivial, one_pow, mul_one]
      have hsq' : σ * σ = 1 := by simpa [sq] using hσ_sq
      have hcomm : ⟪n₀, n_y⟫ = ⟪n_y, n₀⟫ := real_inner_comm _ _
      rw [hcomm]
      nlinarith [hσ_abs, hsq']
    have h2 : 1 - |⟪n_y, n₀⟫| ≤ 1 - ⟪n_y, n₀⟫ ^ 2 := by
      have : ⟪n_y, n₀⟫ ^ 2 = |⟪n_y, n₀⟫| ^ 2 := (sq_abs _).symm
      nlinarith [abs_nonneg ⟪n_y, n₀⟫]
    nlinarith [sq_nonneg ε]
  have hdiff_le : ‖n_y - σ • n₀‖ ≤ 2 * ε := by
    have h1 := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2 * ε)).mp hdiff_sq
    exact h1
  have hident : |⟪v, n₀⟫| = |⟪v, σ • n₀ - n_y⟫| := by
    rw [inner_sub_right, hv, sub_zero, inner_smul_right, abs_mul]
    have hσ1 : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
    rw [hσ1, one_mul]
  rw [hident]
  have hcs := abs_real_inner_le_norm v (σ • n₀ - n_y)
  rw [norm_sub_rev] at hcs
  calc |⟪v, σ • n₀ - n_y⟫| ≤ ‖v‖ * ‖n_y - σ • n₀‖ := hcs
    _ ≤ ‖v‖ * (2 * ε) := mul_le_mul_of_nonneg_left hdiff_le (norm_nonneg v)
    _ = 2 * ε * ‖v‖ := mul_comm _ _

/-- Coordinate-norm decomposition under an orthogonal frame `T` sending `n₀` to `e₃`:
`‖x‖ ^ 2 = ‖π_T x‖ ^ 2 + (T x.ofLp 2) ^ 2`. -/
private lemma orthogonal_frame_norm_sq_decomp (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (hT_orth : ∀ u v, T u ⬝ᵥ T v = u ⬝ᵥ v) (x : E3) :
    ‖x‖ ^ 2 = ‖spatialGraphProjection 0 1 (T x.ofLp)‖ ^ 2 + (T x.ofLp 2) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_dot, ← hT_orth x.ofLp x.ofLp,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [spatialGraphProjection, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe,
    Complex.equivRealProdCLM_symm_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.add_im, Complex.mul_im, zero_add, dotProduct, Fin.sum_univ_three]
  ring

/-- Operator-norm bound from a Lipschitz estimate on an open ball in `ℂ`. -/
private lemma fderiv_norm_le_of_lipschitz_ball {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℂ → F} {z : ℂ} {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    (hdiff : DifferentiableAt ℝ f z)
    (hlip : ∀ u ∈ ball z r, ∀ v ∈ ball z r, dist (f u) (f v) ≤ L * dist u v) :
    ‖fderiv ℝ f z‖ ≤ L := by
  refine ContinuousLinearMap.opNorm_le_bound _ hL fun v => ?_
  by_cases hv : v = 0
  · subst hv; simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hline : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z
    have hcomp : HasDerivAt (fun t : ℝ => f (z + t • v)) (fderiv ℝ f z v) 0 := by
      have hdiff' : HasFDerivAt f (fderiv ℝ f z) (z + (0 : ℝ) • v) := by
        simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
      exact hdiff'.comp_hasDerivAt (0 : ℝ) hline
    have hslope := hcomp.tendsto_slope_zero_right.norm
    have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0,
        ‖t⁻¹ • (f (z + (0 + t) • v) - f (z + (0 : ℝ) • v))‖ ≤ L * ‖v‖ := by
      filter_upwards [Ioo_mem_nhdsGT (div_pos hr hv_pos)] with t ht
      have htz : z + t • v ∈ ball z r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
        exact (lt_div_iff₀ hv_pos).mp ht.2
      have hl := hlip (z + t • v) htz z (mem_ball_self hr)
      rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht.1] at hl
      rw [zero_add, zero_smul, add_zero, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht.1,
        inv_mul_le_iff₀ ht.1]
      linarith
    exact le_of_tendsto hslope hbound

/-- Reparameterizing a conformal harmonic regular limit patch `Q` whose normals stay close to `n₀`
over a fixed ball `ball 0 r_1` produces a classical smooth minimal graph `u` with `|∇ u|² ≤ 1/4`! -/
private lemma patch_minimal_graph_over_fixed_ball
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (_A : BlowdownRegularAtlas s a l S L)
    {z₀ n₀ : E3} (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (hT_orth : ∀ u v, T u ⬝ᵥ T v = u ⬝ᵥ v)
    (hT_e3 : ∀ y : E3, T y.ofLp 2 = ⟪y, n₀⟫)
    {e : E3} (Q : ActualRegularLimitPatch s a l L e)
    {d c C r₁ : ℝ} (hd_pos : 0 < d) (hd_lt : d < 1 / 4096) (hc_pos : 0 < c) (hC_pos : 0 < C)
    (hr₁_pos : 0 < r₁) (hr₁_le : r₁ ≤ c * d / 4) (he_close : dist e z₀ < r₁ / 2)
    (hQ_bilip : ∀ u ∈ closedBall (0 : ℂ) d, ∀ v ∈ closedBall (0 : ℂ) d,
      c * dist u v ≤ dist (coordinateToEuclidean (Q.position u)) (coordinateToEuclidean (Q.position v)) ∧
      dist (coordinateToEuclidean (Q.position u)) (coordinateToEuclidean (Q.position v)) ≤ C * dist u v)
    (hQ_tilt : ∀ ζ ∈ ball (0 : ℂ) d, ∀ v : ℂ,
      |⟪coordinateToEuclidean (fderiv ℝ Q.position ζ v), n₀⟫| ≤
        min (1 / 16) (c / (8 * C)) * ‖coordinateToEuclidean (fderiv ℝ Q.position ζ v)‖) :
    ∃ (inv : ℂ → ℂ) (u : ℂ → ℝ),
      (∀ w ∈ ball (0 : ℂ) r₁, inv w ∈ ball (0 : ℂ) d) ∧
      (∀ w ∈ ball (0 : ℂ) r₁,
        T (Q.position (inv w) - z₀.ofLp) = ![w.re, w.im, u w]) ∧
      (∀ w ∈ ball (0 : ℂ) r₁, ContDiffAt ℝ ∞ u w ∧ MinimalGraphEquation u w ∧
        (fderiv ℝ u w 1) ^ 2 + (fderiv ℝ u w I) ^ 2 ≤ 1 / 4) ∧
      |u 0| ≤ 2 * dist e z₀ := by
  classical
  let Y_rot : ℂ → Fin 3 → ℝ := fun ζ => T (Q.position ζ - z₀.ofLp)
  let π_T : E3 →L[ℝ] ℂ := (spatialGraphProjection 0 1).comp
    (T.toContinuousLinearMap.comp surfaceCartesianEquiv.toContinuousLinearMap)
  let ψ : ℂ → ℂ := fun ζ => spatialGraphProjection 0 1 (Y_rot ζ)
  let ht : ℂ → ℝ := fun ζ => Y_rot ζ 2
  have hY_sm (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) d) : ContDiffAt ℝ ∞ Y_rot ζ :=
    T.contDiff.contDiffAt.comp _ ((Q.analytic ζ (ball_subset_ball hd_lt.le hζ)).contDiffAt.sub contDiffAt_const)
  have hY_fd (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) d) :
      fderiv ℝ Y_rot ζ = T.toContinuousLinearMap.comp (fderiv ℝ Q.position ζ) :=
    (T.hasFDerivAt.comp _ ((Q.analytic ζ (ball_subset_ball hd_lt.le hζ)).differentiableAt.hasFDerivAt.sub_const _)).fderiv
  have hψ_sm (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) d) : ContDiffAt ℝ ∞ ψ ζ :=
    (spatialGraphProjection 0 1).contDiff.contDiffAt.comp ζ (hY_sm ζ hζ)
  have hht_sm (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) d) : ContDiffAt ℝ ∞ ht ζ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp ζ (hY_sm ζ hζ)
  have hht_eq (ζ : ℂ) : ht ζ = ⟪coordinateToEuclidean (Q.position ζ) - z₀, n₀⟫ := by
    have h1 := hT_e3 (coordinateToEuclidean (Q.position ζ) - z₀)
    simpa [ht, Y_rot] using h1
  -- Step 1: Derivative of `ht` is bounded by `c / 8` on `ball 0 d`, and `|ht' v| ≤ (1/8) ‖ψ' v‖`!
  have hQ_fd_le (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) d) :
      ‖fderiv ℝ (coordinateToEuclidean ∘ Q.position) ζ‖ ≤ C := by
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_ball ζ hζ
    refine fderiv_norm_le_of_lipschitz_ball hδ_pos hC_pos.le
      (coordinateToEuclidean.differentiableAt.comp ζ (Q.analytic ζ (ball_subset_ball hd_lt.le hζ)).differentiableAt) ?_
    intro u hu v hv
    exact (hQ_bilip u (ball_subset_closedBall (hδ_sub hu)) v (ball_subset_closedBall (hδ_sub hv))).2
  have hht_fd_eq (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) d) (v : ℂ) :
      fderiv ℝ ht ζ v = ⟪coordinateToEuclidean (fderiv ℝ Q.position ζ v), n₀⟫ := by
    have hfun : ht = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (2 : Fin 3)) ∘ Y_rot := rfl
    have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (2 : Fin 3)).hasFDerivAt.comp ζ
      ((hY_sm ζ hζ).differentiableAt (by simp)).hasFDerivAt).fderiv
    have h2 : fderiv ℝ ht ζ v = T (fderiv ℝ Q.position ζ v) 2 := by
      rw [hfun, h1]
      simp [hY_fd ζ hζ]
    rw [h2]
    exact hT_e3 (coordinateToEuclidean (fderiv ℝ Q.position ζ v))
  have hψ_fd_eq (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) d) (v : ℂ) :
      fderiv ℝ ψ ζ v = spatialGraphProjection 0 1 (T (fderiv ℝ Q.position ζ v)) := by
    have hfun : ψ = spatialGraphProjection 0 1 ∘ Y_rot := rfl
    have h1 := ((spatialGraphProjection 0 1).hasFDerivAt.comp ζ
      ((hY_sm ζ hζ).differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hfun, h1]
    simp [hY_fd ζ hζ]
  have hht_fd_norm (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) d) : ‖fderiv ℝ ht ζ‖ ≤ c / 8 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [Real.norm_eq_abs, hht_fd_eq ζ hζ v]
    have ht1 := (hQ_tilt ζ hζ v).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
    have hfd_c : coordinateToEuclidean (fderiv ℝ Q.position ζ v) =
        fderiv ℝ (coordinateToEuclidean ∘ Q.position) ζ v := by
      have h1 := (coordinateToEuclidean.hasFDerivAt.comp ζ
        (Q.analytic ζ (ball_subset_ball hd_lt.le hζ)).differentiableAt.hasFDerivAt).fderiv
      exact (congrArg (fun L : ℂ →L[ℝ] E3 => L v) h1).symm
    have hvn : ‖coordinateToEuclidean (fderiv ℝ Q.position ζ v)‖ ≤ C * ‖v‖ := by
      rw [hfd_c]
      exact (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right (hQ_fd_le ζ hζ) (norm_nonneg v))
    have hmul := mul_le_mul_of_nonneg_left hvn (show 0 ≤ c / (8 * C) by positivity)
    have hring : c / (8 * C) * (C * ‖v‖) = c / 8 * ‖v‖ := by
      have hCne : C ≠ 0 := hC_pos.ne'
      field_simp [hCne]
    linarith
  have hht_lip_ball : ∀ u ∈ ball (0 : ℂ) d, ∀ v ∈ ball (0 : ℂ) d, |ht u - ht v| ≤ (c / 8) * dist u v := by
    have hlip := (convex_ball (0 : ℂ) d).lipschitzOnWith_of_nnnorm_fderiv_le (C := ⟨c / 8, by positivity⟩)
      (fun ζ hζ => (hht_sm ζ hζ).differentiableAt (by simp))
      (fun ζ hζ => by change ‖fderiv ℝ ht ζ‖ ≤ c / 8; exact hht_fd_norm ζ hζ)
    intro u hu v hv
    have h := hlip.dist_le_mul u hu v hv
    rw [Real.dist_eq] at h
    exact h
  -- Actually `d < 1 / 4096`, so `closedBall 0 d ⊆ ball 0 (1 / 4096)`!
  have hht_lip_cl : ∀ u ∈ closedBall (0 : ℂ) d, ∀ v ∈ closedBall (0 : ℂ) d,
      |ht u - ht v| ≤ (c / 8) * dist u v := by
    intro u hu v hv
    have hseq (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) d) :
        Tendsto (fun n : ℕ => ((1 - 1 / ((n : ℝ) + 2)) : ℝ) • w) atTop (𝓝 w) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa only [sub_zero, one_smul] using h1.smul_const w
    have hin (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) d) (n : ℕ) :
        ((1 - 1 / ((n : ℝ) + 2)) : ℝ) • w ∈ ball (0 : ℂ) d := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
      have h1 : 0 < 1 - 1 / ((n : ℝ) + 2) := by
        have : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith
      have h2 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
        have : 0 < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      rw [abs_of_pos h1]
      have hwn : ‖w‖ ≤ d := mem_closedBall_zero_iff.mp hw
      nlinarith [norm_nonneg w]
    have hcl_sub : closedBall (0 : ℂ) d ⊆ ball (0 : ℂ) (1 / 4096) := closedBall_subset_ball hd_lt
    have hht_at (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) d) : ContinuousAt ht w :=
      ((ContinuousLinearMap.proj (R := ℝ) 2).continuous.comp T.continuous).continuousAt.comp
        ((Q.analytic w (hcl_sub hw)).continuousAt.sub continuousAt_const)
    have hlimL : Tendsto (fun n : ℕ => |ht (((1 - 1 / ((n : ℝ) + 2)) : ℝ) • u) -
        ht (((1 - 1 / ((n : ℝ) + 2)) : ℝ) • v)|) atTop (𝓝 |ht u - ht v|) :=
      (((hht_at u hu).tendsto.comp (hseq u hu)).sub ((hht_at v hv).tendsto.comp (hseq v hv))).abs
    have hlimR : Tendsto (fun n : ℕ => (c / 8) * dist (((1 - 1 / ((n : ℝ) + 2)) : ℝ) • u)
        (((1 - 1 / ((n : ℝ) + 2)) : ℝ) • v)) atTop (𝓝 ((c / 8) * dist u v)) :=
      tendsto_const_nhds.mul ((hseq u hu).dist (hseq v hv))
    exact le_of_tendsto_of_tendsto hlimL hlimR
      (Eventually.of_forall fun n => hht_lip_ball _ (hin u hu n) _ (hin v hv n))
  -- Step 2: `‖ψ u - ψ v‖ ≥ (c / 2) * dist u v` on `closedBall 0 d`!
  have hψ_lower (u : ℂ) (hu : u ∈ closedBall (0 : ℂ) d) (v : ℂ) (hv : v ∈ closedBall (0 : ℂ) d) :
      (c / 2) * dist u v ≤ dist (ψ u) (ψ v) := by
    have hdec := orthogonal_frame_norm_sq_decomp T hT_orth
      (coordinateToEuclidean (Q.position u) - coordinateToEuclidean (Q.position v))
    have hsub_ofLp : (coordinateToEuclidean (Q.position u) - coordinateToEuclidean (Q.position v)).ofLp =
        (Q.position u - z₀.ofLp) - (Q.position v - z₀.ofLp) := by ext j; simp
    have hproj_eq : spatialGraphProjection 0 1 (T (coordinateToEuclidean (Q.position u) -
        coordinateToEuclidean (Q.position v)).ofLp) = ψ u - ψ v := by
      rw [hsub_ofLp, map_sub, map_sub]
    have h2_eq : T (coordinateToEuclidean (Q.position u) - coordinateToEuclidean (Q.position v)).ofLp 2 =
        ht u - ht v := by
      rw [hsub_ofLp, map_sub]; rfl
    rw [hproj_eq, h2_eq, ← dist_eq_norm, ← dist_eq_norm] at hdec
    have h1 := (hQ_bilip u hu v hv).1
    have h2 := hht_lip_cl u hu v hv
    have hsq1 : (c * dist u v) ^ 2 ≤ dist (coordinateToEuclidean (Q.position u)) (coordinateToEuclidean (Q.position v)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have hsq2 : (ht u - ht v) ^ 2 ≤ ((c / 8) * dist u v) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have hsq_ψ : ((c / 2) * dist u v) ^ 2 ≤ dist (ψ u) (ψ v) ^ 2 := by
      nlinarith [sq_nonneg (c * dist u v), sq_nonneg (dist u v)]
    exact (sq_le_sq₀ (by positivity) dist_nonneg).mp hsq_ψ
  -- Step 3: `fderiv ℝ ψ ζ` is bijective at every `ζ ∈ ball 0 d`, with `|ht' v| ≤ (1 / 8) ‖ψ' v‖`!
  have hslope_le (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) d) (v : ℂ) :
      |fderiv ℝ ht ζ v| ≤ (1 / 8) * ‖fderiv ℝ ψ ζ v‖ := by
    have hdec := orthogonal_frame_norm_sq_decomp T hT_orth (coordinateToEuclidean (fderiv ℝ Q.position ζ v))
    have hproj_eq : spatialGraphProjection 0 1 (T (coordinateToEuclidean (fderiv ℝ Q.position ζ v)).ofLp) =
        fderiv ℝ ψ ζ v := (hψ_fd_eq ζ hζ v).symm
    have h2_eq : T (coordinateToEuclidean (fderiv ℝ Q.position ζ v)).ofLp 2 = fderiv ℝ ht ζ v := by
      rw [hht_fd_eq ζ hζ v]; exact hT_e3 _
    rw [hproj_eq, h2_eq] at hdec
    have ht1 : |fderiv ℝ ht ζ v| ≤ (1 / 16) * ‖coordinateToEuclidean (fderiv ℝ Q.position ζ v)‖ := by
      rw [hht_fd_eq ζ hζ v]
      exact (hQ_tilt ζ hζ v).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
    have hsq_ht : (fderiv ℝ ht ζ v) ^ 2 ≤ (1 / 256) * ‖coordinateToEuclidean (fderiv ℝ Q.position ζ v)‖ ^ 2 := by
      rw [← sq_abs]
      have := pow_le_pow_left₀ (abs_nonneg _) ht1 2
      linarith [show ((1 / 16 : ℝ) * ‖coordinateToEuclidean (fderiv ℝ Q.position ζ v)‖) ^ 2 =
        (1 / 256) * ‖coordinateToEuclidean (fderiv ℝ Q.position ζ v)‖ ^ 2 by ring]
    have hsq_ψ : (1 / 2) * ‖coordinateToEuclidean (fderiv ℝ Q.position ζ v)‖ ^ 2 ≤ ‖fderiv ℝ ψ ζ v‖ ^ 2 := by
      linarith [hdec, hsq_ht, sq_nonneg ‖coordinateToEuclidean (fderiv ℝ Q.position ζ v)‖]
    have hsq_fin : |fderiv ℝ ht ζ v| ^ 2 ≤ ((1 / 8) * ‖fderiv ℝ ψ ζ v‖) ^ 2 := by
      rw [sq_abs]
      nlinarith [hsq_ht, hsq_ψ]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq_fin
  have hψ_inj_fd (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) d) : Injective (fderiv ℝ ψ ζ) := by
    intro v₁ v₂ hv
    have hsub : fderiv ℝ ψ ζ (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
    have hht0 : fderiv ℝ ht ζ (v₁ - v₂) = 0 := by
      have h1 := hslope_le ζ hζ (v₁ - v₂)
      rw [hsub, norm_zero, mul_zero] at h1
      exact abs_nonpos_iff.mp h1
    have hdec := orthogonal_frame_norm_sq_decomp T hT_orth (coordinateToEuclidean (fderiv ℝ Q.position ζ (v₁ - v₂)))
    have hproj_eq : spatialGraphProjection 0 1 (T (coordinateToEuclidean (fderiv ℝ Q.position ζ (v₁ - v₂))).ofLp) = 0 := by
      change spatialGraphProjection 0 1 (T (fderiv ℝ Q.position ζ (v₁ - v₂))) = 0
      rw [← hψ_fd_eq ζ hζ, hsub]
    have h2_eq : T (coordinateToEuclidean (fderiv ℝ Q.position ζ (v₁ - v₂))).ofLp 2 = 0 := by
      rw [hT_e3, ← hht_fd_eq ζ hζ, hht0]
    rw [hproj_eq, h2_eq, norm_zero] at hdec
    have hn0 : ‖coordinateToEuclidean (fderiv ℝ Q.position ζ (v₁ - v₂))‖ = 0 := by nlinarith [sq_nonneg ‖coordinateToEuclidean (fderiv ℝ Q.position ζ (v₁ - v₂))‖]
    have hv0 : fderiv ℝ Q.position ζ (v₁ - v₂) = 0 :=
      surfaceCartesianEquiv.symm.injective ((norm_eq_zero.mp hn0).trans (map_zero coordinateToEuclidean).symm)
    exact sub_eq_zero.mp (Q.regular ζ (ball_subset_ball hd_lt.le hζ) (hv0.trans (map_zero _).symm))
  -- Step 4: `ψ '' ball 0 d` is open and covers `ball 0 r₁` by connectedness!
  have hψ_open : IsOpen (ψ '' ball (0 : ℂ) d) := by
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨ζ, hζ, rfl⟩
    have hbij : Bijective (fderiv ℝ ψ ζ) :=
      ⟨hψ_inj_fd ζ hζ, LinearMap.surjective_of_injective (f := (fderiv ℝ ψ ζ).toLinearMap) (hψ_inj_fd ζ hζ)⟩
    let eL : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (fderiv ℝ ψ ζ).toLinearMap hbij).toContinuousLinearEquiv
    have hStrict : HasStrictFDerivAt ψ eL.toContinuousLinearMap ζ := (hψ_sm ζ hζ).hasStrictFDerivAt (by simp)
    have hnhds : ψ '' ball (0 : ℂ) d ∈ 𝓝 (ψ ζ) := by
      rw [← hStrict.map_nhds_eq_of_equiv]
      exact Filter.image_mem_map (isOpen_ball.mem_nhds hζ)
    obtain ⟨U, hU_sub, hU_open, hψζ_U⟩ := _root_.mem_nhds_iff.mp hnhds
    exact ⟨U, hU_sub, hU_open, hψζ_U⟩
  have hψ0_norm : ‖ψ 0‖ ≤ dist e z₀ := by
    have hdec := orthogonal_frame_norm_sq_decomp T hT_orth (e - z₀)
    have h0 : ψ 0 = spatialGraphProjection 0 1 (T (e - z₀).ofLp) := by
      have hQ0 : Q.position 0 = e.ofLp := surfaceCartesianEquiv.symm.injective Q.center
      simp [ψ, Y_rot, hQ0]
    rw [← h0, ← dist_eq_norm] at hdec
    have hsq : ‖ψ 0‖ ^ 2 ≤ dist e z₀ ^ 2 := by nlinarith [sq_nonneg (T (e - z₀).ofLp 2)]
    exact (sq_le_sq₀ (norm_nonneg _) dist_nonneg).mp hsq
  have hball_sub : ball (0 : ℂ) r₁ ⊆ ψ '' ball (0 : ℂ) d := by
    let W₁ : Set ℂ := ball (0 : ℂ) r₁ ∩ (ψ '' ball (0 : ℂ) d)
    let W₂ : Set ℂ := ball (0 : ℂ) r₁ \ (ψ '' ball (0 : ℂ) d)
    have hW₁_open : IsOpen W₁ := isOpen_ball.inter hψ_open
    have hW₂_open : IsOpen W₂ := by
      rw [isOpen_iff_mem_nhds]
      intro w ⟨hw_b, hw_not⟩
      -- Show `w ∉ closure (ψ '' ball 0 d)` using compactness of `closedBall 0 d` and `hψ_lower`!
      have hnot_cl : w ∉ closure (ψ '' ball (0 : ℂ) d) := by
        intro hcl
        have hcont_cl : ContinuousOn ψ (closedBall (0 : ℂ) d) := fun ζ hζ =>
          ((spatialGraphProjection 0 1).continuous.comp T.continuous).continuousAt.comp
            ((Q.analytic ζ (closedBall_subset_ball hd_lt hζ)).continuousAt.sub continuousAt_const)
            |>.continuousWithinAt
        have hcomp_img : IsCompact (ψ '' closedBall (0 : ℂ) d) :=
          (isCompact_closedBall (0 : ℂ) d).image_of_continuousOn hcont_cl
        have hw_in : w ∈ ψ '' closedBall (0 : ℂ) d :=
          closure_minimal (image_mono ball_subset_closedBall) hcomp_img.isClosed hcl
        obtain ⟨ζ, hζ_cl, rfl⟩ := hw_in
        have hζ_norm : ‖ζ‖ = d := by
          by_contra hne
          have hlt : ‖ζ‖ < d := lt_of_le_of_ne (mem_closedBall_zero_iff.mp hζ_cl) hne
          exact hw_not ⟨ζ, mem_ball_zero_iff.mpr hlt, rfl⟩
        have hlow := hψ_lower ζ hζ_cl 0 (mem_closedBall_self hd_pos.le)
        rw [dist_zero_right, hζ_norm, dist_eq_norm] at hlow
        have htri := norm_sub_le (ψ ζ) (ψ 0)
        have hwn : ‖ψ ζ‖ < r₁ := mem_ball_zero_iff.mp hw_b
        linarith [htri, hlow, hwn, hψ0_norm, he_close, hr₁_le]
      exact Filter.mem_of_superset
        (inter_mem (isOpen_ball.mem_nhds hw_b) (isClosed_closure.isOpen_compl.mem_nhds hnot_cl))
        fun u ⟨hu_b, hu_nc⟩ => ⟨hu_b, fun h => hu_nc (subset_closure h)⟩
    have hcov : ball (0 : ℂ) r₁ ⊆ W₁ ∪ W₂ := fun w hw => by
      by_cases h : w ∈ ψ '' ball (0 : ℂ) d
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr ⟨hw, h⟩
    have hne₁ : (ball (0 : ℂ) r₁ ∩ W₁).Nonempty := by
      have hψ0_in : ψ 0 ∈ ball (0 : ℂ) r₁ := by
        rw [mem_ball_zero_iff]; linarith
      exact ⟨ψ 0, hψ0_in, hψ0_in, 0, mem_ball_self hd_pos, rfl⟩
    intro w hw
    by_contra hnot
    obtain ⟨u, _, hu₁, hu₂⟩ := (convex_ball (0 : ℂ) r₁).isPreconnected W₁ W₂ hW₁_open hW₂_open hcov
      hne₁ ⟨w, hw, hw, hnot⟩
    exact hu₂.2 hu₁.2
  -- Step 5: Define `inv` on `ball 0 r₁` and `u := ht ∘ inv`, and verify smoothness, minimality, slope, and `|u 0|`!
  let inv : ℂ → ℂ := fun w => if h : w ∈ ball (0 : ℂ) r₁ then (hball_sub h).choose else 0
  let u : ℂ → ℝ := fun w => ht (inv w)
  have hinv_mem (w : ℂ) (hw : w ∈ ball (0 : ℂ) r₁) : inv w ∈ ball (0 : ℂ) d := by
    dsimp [inv]; simp only [hw, ↓reduceDIte]; exact (hball_sub hw).choose_spec.1
  have hinv_eq (w : ℂ) (hw : w ∈ ball (0 : ℂ) r₁) : ψ (inv w) = w := by
    dsimp [inv]; simp only [hw, ↓reduceDIte]; exact (hball_sub hw).choose_spec.2
  have hinv_unique (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) d) (w : ℂ) (hw : w ∈ ball (0 : ℂ) r₁) (heq : ψ ζ = w) :
      inv w = ζ := by
    have hlow := hψ_lower (inv w) (ball_subset_closedBall (hinv_mem w hw)) ζ (ball_subset_closedBall hζ)
    rw [hinv_eq w hw, heq, dist_self] at hlow
    have hd0 : dist (inv w) ζ = 0 := le_antisymm (by nlinarith [dist_nonneg (x := inv w) (y := ζ)]) dist_nonneg
    exact dist_eq_zero.mp hd0
  have hgraph (w : ℂ) (hw : w ∈ ball (0 : ℂ) r₁) : T (Q.position (inv w) - z₀.ofLp) = ![w.re, w.im, u w] := by
    have hψw := hinv_eq w hw
    ext j; fin_cases j
    · exact congrArg Complex.re hψw
    · exact congrArg Complex.im hψw
    · rfl
  have hprops (w : ℂ) (hw : w ∈ ball (0 : ℂ) r₁) :
      ContDiffAt ℝ ∞ u w ∧ MinimalGraphEquation u w ∧
      (fderiv ℝ u w 1) ^ 2 + (fderiv ℝ u w I) ^ 2 ≤ 1 / 4 := by
    let ζ := inv w
    have hζ : ζ ∈ ball (0 : ℂ) d := hinv_mem w hw
    have hbij : Bijective (fderiv ℝ ψ ζ) :=
      ⟨hψ_inj_fd ζ hζ, LinearMap.surjective_of_injective (f := (fderiv ℝ ψ ζ).toLinearMap) (hψ_inj_fd ζ hζ)⟩
    let eL : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (fderiv ℝ ψ ζ).toLinearMap hbij).toContinuousLinearEquiv
    have hD : HasFDerivAt ψ eL.toContinuousLinearMap ζ := ((hψ_sm ζ hζ).differentiableAt (by simp)).hasFDerivAt
    let e_loc := (hψ_sm ζ hζ).toOpenPartialHomeomorph ψ hD (by simp)
    have hζ_src : ζ ∈ e_loc.source := (hψ_sm ζ hζ).mem_toOpenPartialHomeomorph_source hD (by simp)
    have hw_tgt : w ∈ e_loc.target := by
      have : e_loc ζ = w := hinv_eq w hw
      rw [← this]; exact e_loc.map_source hζ_src
    have he_symm_sm : ContDiffAt ℝ ∞ e_loc.symm w := by
      have hinv_c := (hψ_sm ζ hζ).to_localInverse hD (by simp)
      rw [hinv_eq w hw] at hinv_c
      exact hinv_c
    have hinv_ev : inv =ᶠ[𝓝 w] e_loc.symm := by
      have hnear_d : ∀ᶠ w' in 𝓝 w, e_loc.symm w' ∈ ball (0 : ℂ) d := by
        have hcont : ContinuousAt e_loc.symm w := he_symm_sm.continuousAt
        have h0 : e_loc.symm w = ζ := by
          have : e_loc ζ = w := hinv_eq w hw
          rw [← this]; exact e_loc.left_inv hζ_src
        exact hcont.eventually (by rw [h0]; exact isOpen_ball.mem_nhds hζ)
      filter_upwards [isOpen_ball.mem_nhds hw, e_loc.open_target.mem_nhds hw_tgt, hnear_d] with w' hw' hwt' hwd'
      exact hinv_unique (e_loc.symm w') hwd' w' hw' (e_loc.right_inv hwt')
    have hinv_sm : ContDiffAt ℝ ∞ inv w := he_symm_sm.congr_of_eventuallyEq hinv_ev
    have hu_sm : ContDiffAt ℝ ∞ u w := by
      change ContDiffAt ℝ ∞ (ht ∘ inv) w
      exact (hht_sm ζ hζ).comp w hinv_sm
    have hgraph_ev : euclideanGraph u =ᶠ[𝓝 w] Y_rot ∘ inv := by
      filter_upwards [isOpen_ball.mem_nhds hw] with w' hw'
      exact (hgraph w' hw').symm
    have hu_min : MinimalGraphEquation u w := by
      rw [← euclideanGraph_zero_mean_curvature_iff (hu_sm.of_le (by norm_num))]
      have hQ_min : coordinateMeanCurvature Q.position ζ = 0 := Q.meanCurvature_zero (ball_subset_ball hd_lt.le hζ)
      have hQ_tr : coordinateMeanCurvature (fun τ => Q.position τ - z₀.ofLp) ζ = 0 := by
        have h1 := coordinate_minimal_dilation_translation (a := (1 : ℝ)) one_ne_zero z₀.ofLp hQ_min
        simpa only [one_smul] using h1
      have hY_min : coordinateMeanCurvature Y_rot ζ = 0 :=
        coordinate_minimal_linear_similarity T (fun a b => by rw [one_mul]; exact hT_orth a b) hQ_tr
      have hrep := minimal_surface_reparametrization ((hY_sm ζ hζ).of_le (by simp)) (hinv_sm.of_le (by norm_num)) hY_min
      rw [coordinateMeanCurvature_congr hgraph_ev]
      exact hrep
    -- Derivative bound `|fderiv ℝ u w dir| ≤ (1 / 8) * ‖dir‖`!
    have hψ_inv_id : fderiv ℝ ψ ζ ∘L fderiv ℝ inv w = ContinuousLinearMap.id ℝ ℂ := by
      have hev_id : ψ ∘ inv =ᶠ[𝓝 w] id :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds hw) fun w' hw' => hinv_eq w' hw'
      have hcomp := ((hψ_sm ζ hζ).differentiableAt (by simp)).hasFDerivAt.comp w
        (hinv_sm.differentiableAt (by simp)).hasFDerivAt
      exact (hcomp.congr_of_eventuallyEq hev_id.symm).unique (hasFDerivAt_id w)
    have hu_fd (dir : ℂ) : |fderiv ℝ u w dir| ≤ (1 / 8) * ‖dir‖ := by
      have hcomp := ((hht_sm ζ hζ).differentiableAt (by simp)).hasFDerivAt.comp w
        (hinv_sm.differentiableAt (by simp)).hasFDerivAt
      have heq1 : fderiv ℝ u w dir = fderiv ℝ ht ζ (fderiv ℝ inv w dir) :=
        congrArg (fun L : ℂ →L[ℝ] ℝ => L dir) hcomp.fderiv
      have heq2 : fderiv ℝ ψ ζ (fderiv ℝ inv w dir) = dir :=
        congrArg (fun L : ℂ →L[ℝ] ℂ => L dir) hψ_inv_id
      calc |fderiv ℝ u w dir|
          = |fderiv ℝ ht ζ (fderiv ℝ inv w dir)| := by rw [heq1]
        _ ≤ (1 / 8) * ‖fderiv ℝ ψ ζ (fderiv ℝ inv w dir)‖ := hslope_le ζ hζ (fderiv ℝ inv w dir)
        _ = (1 / 8) * ‖dir‖ := by rw [heq2]
    have h1 := hu_fd 1
    have hI := hu_fd I
    rw [norm_one, mul_one] at h1
    rw [Complex.norm_I, mul_one] at hI
    have hsq1 : (fderiv ℝ u w 1) ^ 2 ≤ (1 / 8) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hsqI : (fderiv ℝ u w I) ^ 2 ≤ (1 / 8) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hI 2
    exact ⟨hu_sm, hu_min, by linarith⟩
  have hu0_bound : |u 0| ≤ 2 * dist e z₀ := by
    have h0b : (0 : ℂ) ∈ ball (0 : ℂ) r₁ := mem_ball_self hr₁_pos
    have hinv0_b : inv 0 ∈ closedBall (0 : ℂ) d := ball_subset_closedBall (hinv_mem 0 h0b)
    have hlow := hψ_lower (inv 0) hinv0_b 0 (mem_closedBall_self hd_pos.le)
    rw [hinv_eq 0 h0b, dist_zero_right, dist_zero_left] at hlow
    have hnorm_inv0 : ‖inv 0‖ ≤ (2 / c) * dist e z₀ := by
      have : (c / 2) * ‖inv 0‖ ≤ dist e z₀ := hlow.trans hψ0_norm
      have hdiv : (2 / c) * ((c / 2) * ‖inv 0‖) = ‖inv 0‖ := by field_simp [hc_pos.ne']
      nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ 2 / c by positivity)]
    have hdiff := hht_lip_cl (inv 0) hinv0_b 0 (mem_closedBall_self hd_pos.le)
    rw [dist_zero_right] at hdiff
    have hht0 : |ht 0| ≤ dist e z₀ := by
      have hdec := orthogonal_frame_norm_sq_decomp T hT_orth (e - z₀)
      have h1 : T (e - z₀).ofLp 2 = ht 0 := by
        have hQ0 : Q.position 0 = e.ofLp := surfaceCartesianEquiv.symm.injective Q.center
        simp [ht, Y_rot, hQ0]
      rw [h1, ← dist_eq_norm] at hdec
      have hsq : |ht 0| ^ 2 ≤ dist e z₀ ^ 2 := by
        rw [sq_abs]; nlinarith [sq_nonneg ‖spatialGraphProjection 0 1 (T (e - z₀).ofLp)‖]
      exact (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp hsq
    have htri := abs_sub_abs_le_abs_sub (ht (inv 0)) (ht 0)
    have hmul : (c / 8) * ((2 / c) * dist e z₀) = (1 / 4) * dist e z₀ := by field_simp [hc_pos.ne']; ring
    have h1 : (c / 8) * ‖inv 0‖ ≤ (1 / 4) * dist e z₀ := by
      linarith [mul_le_mul_of_nonneg_left hnorm_inv0 (show 0 ≤ c / 8 by positivity)]
    change |ht (inv 0)| ≤ 2 * dist e z₀
    linarith [dist_nonneg (x := e) (y := z₀)]
  exact ⟨inv, u, hinv_mem, hgraph, hprops, hu0_bound⟩

/-! ### Part 3: Regular Closure Leaf-Saturation Theorem -/

set_option maxHeartbeats 1200000 in
/-- **Local Harnack Saturation in a Regular Patch**:
if `E ⊆ L \ S` is leaf-saturated and `z₀ ∈ closure E ∩ (L \ S)`, then the regular limit patch
`A.patches z₀` maps an entire open ball `ball (0 : ℂ) ρ` around `0` into `closure E`! -/
private lemma regular_closure_open_in_patch
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {E : Set E3} (hE_sub : E ⊆ L \ S) (hE_sat : ∀ x ∈ E, A.leaf x ⊆ E)
    {z₀ : E3} (hz₀_reg : z₀ ∈ L \ S) (hz₀_cl : z₀ ∈ closure E) :
    ∃ ρ > 0, ρ ≤ 1 / 4096 ∧
      ∀ w ∈ ball (0 : ℂ) ρ, coordinateToEuclidean ((A.patches z₀ hz₀_reg).position w) ∈ closure E := by
  classical
  let P := A.patches z₀ hz₀_reg
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4096) := mem_ball_self (by norm_num)
  let n₀ : E3 := euclideanUnitChartNormal P.position 0
  have hn₀_unit : ‖n₀‖ = 1 := euclideanUnitChartNormal_unit (P.regular 0 h0)
  obtain ⟨T, hT_orth, _, hT_e3⟩ := exists_orthogonal_frame_sending_normal_to_e3 hn₀_unit
  -- Uniform bi-Lipschitz embedded disks around all `y ∈ L` near `z₀` (AUX `PaperRawRegularUniformLeafDisks`)!
  obtain ⟨η, d₀, c, C, hη_pos, hd₀_pos, hd₀_lt, hc_pos, hC_pos, hdisks⟩ :=
    raw_regular_leaves_have_uniform_embedded_closed_disks hfiner A hz₀_reg.2
      (regular z₀ hz₀_reg.2) hits outside
  -- Transverse continuity of `A.normalProjection` at `z₀` (AUX `PaperTransverseRegularNormalProjection`)!
  have hnorm_cont := raw_normal_projection_continuous_on_regular_limit hfiner A regular z₀ hz₀_reg
  let ε_ang : ℝ := min (1 / 32) (c / (16 * C))
  have hε_ang_pos : 0 < ε_ang := lt_min (by norm_num) (by positivity)
  obtain ⟨η₁, hη₁_pos, hη₁_ang⟩ := Metric.continuousWithinAt_iff.mp hnorm_cont ε_ang hε_ang_pos
  obtain ⟨η₂, hη₂_pos, hη₂_notS⟩ := Metric.isOpen_iff.mp A.closedS.isOpen_compl z₀ hz₀_reg.2
  let η_loc : ℝ := min η (min η₁ η₂)
  have hη_loc_pos : 0 < η_loc := lt_min hη_pos (lt_min hη₁_pos hη₂_pos)
  let d : ℝ := min d₀ (η_loc / (4 * C))
  have hd_pos : 0 < d := lt_min hd₀_pos (by positivity)
  have hd_le_d₀ : d ≤ d₀ := min_le_left _ _
  have hd_lt : d < 1 / 4096 := lt_of_le_of_lt hd_le_d₀ hd₀_lt
  let r₁ : ℝ := c * d / 4
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; positivity
  -- Helper: any `e ∈ L` with `dist e z₀ < min (η_loc / 2) (c * d / 8)` produces a smooth minimal graph `u_e`
  -- over `ball 0 r₁` lying inside `A.leaf e`!
  have hmake_graph : ∀ e ∈ L, dist e z₀ < min (η_loc / 2) (c * d / 8) →
      ∃ u : ℂ → ℝ,
        (∀ w ∈ ball (0 : ℂ) r₁, z₀ + coordinateToEuclidean (T.symm ![w.re, w.im, u w]) ∈ A.leaf e) ∧
        (∀ w ∈ ball (0 : ℂ) r₁, ContDiffAt ℝ ∞ u w ∧ MinimalGraphEquation u w ∧
          (fderiv ℝ u w 1) ^ 2 + (fderiv ℝ u w I) ^ 2 ≤ 1 / 4) ∧
        |u 0| ≤ 2 * dist e z₀ := by
    intro e he_L he_dist
    have he_η : dist e z₀ < η := lt_of_lt_of_le (lt_of_lt_of_le he_dist (min_le_left _ _))
      (le_trans (half_lt_self hη_loc_pos).le (min_le_left _ _))
    obtain ⟨Q, _, hQ_leaf, hQ_bilip₀, _⟩ := hdisks e he_L he_η
    have hQ_bilip : ∀ u ∈ closedBall (0 : ℂ) d, ∀ v ∈ closedBall (0 : ℂ) d,
        c * dist u v ≤ dist (coordinateToEuclidean (Q.position u)) (coordinateToEuclidean (Q.position v)) ∧
        dist (coordinateToEuclidean (Q.position u)) (coordinateToEuclidean (Q.position v)) ≤ C * dist u v :=
      fun u hu v hv => hQ_bilip₀ u (closedBall_subset_closedBall hd_le_d₀ hu) v (closedBall_subset_closedBall hd_le_d₀ hv)
    have hQ_tilt : ∀ ζ ∈ ball (0 : ℂ) d, ∀ v : ℂ,
        |⟪coordinateToEuclidean (fderiv ℝ Q.position ζ v), n₀⟫| ≤
          min (1 / 16) (c / (8 * C)) * ‖coordinateToEuclidean (fderiv ℝ Q.position ζ v)‖ := by
      intro ζ hζ v
      let y_ζ : E3 := coordinateToEuclidean (Q.position ζ)
      have hy_dist : dist y_ζ z₀ < η_loc := by
        have h1 : dist y_ζ e ≤ C * dist ζ 0 := by
          simpa only [Q.center] using (hQ_bilip ζ (ball_subset_closedBall hζ) 0 (mem_closedBall_self hd_pos.le)).2
        have h2 : dist ζ 0 < d := mem_ball.mp hζ
        have h3 : C * d ≤ η_loc / 4 := by
          have : d ≤ η_loc / (4 * C) := min_le_right _ _
          have hmul := mul_le_mul_of_nonneg_left this hC_pos.le
          have hring : C * (η_loc / (4 * C)) = η_loc / 4 := by field_simp [hC_pos.ne']
          linarith
        have h4 : dist e z₀ < η_loc / 2 := lt_of_lt_of_le he_dist (min_le_left _ _)
        linarith [dist_triangle y_ζ e z₀, mul_lt_mul_of_pos_left h2 hC_pos]
      have hy_notS : y_ζ ∉ S :=
        hη₂_notS (mem_ball.mpr (lt_of_lt_of_le hy_dist (le_trans (min_le_right _ _) (min_le_right _ _))))
      have hy_reg : y_ζ ∈ L \ S := ⟨Q.in_limit ζ (ball_subset_ball hd_lt.le hζ), hy_notS⟩
      have hproj_dist : ‖A.normalProjection y_ζ - A.normalProjection z₀‖ < ε_ang := by
        have h1 := hη₁_ang hy_reg (lt_of_lt_of_le hy_dist (le_trans (min_le_right _ _) (min_le_left _ _)))
        simpa only [dist_eq_norm] using h1
      let n_y : E3 := euclideanUnitChartNormal Q.position ζ
      have hny_u : ‖n_y‖ = 1 := euclideanUnitChartNormal_unit (Q.regular ζ (ball_subset_ball hd_lt.le hζ))
      have hny_proj : unorientedNormalProj n_y = A.normalProjection y_ζ :=
        A.normalProjection_eq_of_patch hy_reg Q (ball_subset_ball hd_lt.le hζ) rfl
      have hn₀_proj : unorientedNormalProj n₀ = A.normalProjection z₀ :=
        A.normalProjection_eq_of_patch hz₀_reg P h0 P.center
      rw [← hny_proj, ← hn₀_proj] at hproj_dist
      have hv_orth : ⟪coordinateToEuclidean (fderiv ℝ Q.position ζ v), n_y⟫ = 0 := by
        let e_id : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.refl ℂ
        have h1 := (chartEuclideanTangent_iff_unitNormal (M := ℂ) (F := Q.position) (e := e_id)
          (Q.regular ζ (ball_subset_ball hd_lt.le hζ))
          (coordinateToEuclidean (fderiv ℝ Q.position ζ v))).mp ⟨v, rfl⟩
        exact h1
      have h2ε : 2 * ε_ang ≤ min (1 / 16) (c / (8 * C)) := by
        apply le_min
        · linarith [min_le_left (1 / 32 : ℝ) (c / (16 * C))]
        · have hring : 2 * (c / (16 * C)) = c / (8 * C) := by ring
          linarith [min_le_right (1 / 32 : ℝ) (c / (16 * C))]
      exact (inner_normal_le_of_unorientedNormalProj_dist hn₀_unit hny_u hε_ang_pos hproj_dist hv_orth).trans
        (mul_le_mul_of_nonneg_right h2ε (norm_nonneg _))
    obtain ⟨inv, u, hinv_mem, hgraph, hprops, hu0⟩ :=
      patch_minimal_graph_over_fixed_ball A T hT_orth hT_e3 Q hd_pos hd_lt hc_pos hC_pos
        hr₁_pos le_rfl (lt_of_lt_of_eq (lt_of_lt_of_le he_dist (min_le_right _ _)) (by dsimp [r₁]; ring))
        hQ_bilip hQ_tilt
    refine ⟨u, fun w hw => ?_, hprops, hu0⟩
    have heq : z₀ + coordinateToEuclidean (T.symm ![w.re, w.im, u w]) = coordinateToEuclidean (Q.position (inv w)) := by
      have h1 := congrArg T.symm (hgraph w hw)
      rw [T.symm_apply_apply] at h1
      have h2 : z₀.ofLp + T.symm ![w.re, w.im, u w] = Q.position (inv w) := by
        rw [← h1]; abel
      exact (congrArg coordinateToEuclidean h2).trans rfl
    rw [heq]
    exact hQ_leaf (inv w) (closedBall_subset_closedBall hd_le_d₀ (ball_subset_closedBall (hinv_mem w hw)))
  -- Construct the local minimal graph `u_loc` directly on `P = A.patches z₀ hz₀_reg`!
  let Y_P : ℂ → Fin 3 → ℝ := fun ζ => T (P.position ζ - z₀.ofLp)
  let ψ_P : ℂ → ℂ := fun ζ => spatialGraphProjection 0 1 (Y_P ζ)
  have hYP_sm (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) (1 / 4096)) : ContDiffAt ℝ ∞ Y_P ζ :=
    T.contDiff.contDiffAt.comp _ ((P.analytic ζ hζ).contDiffAt.sub contDiffAt_const)
  have hψP_sm (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) (1 / 4096)) : ContDiffAt ℝ ∞ ψ_P ζ :=
    (spatialGraphProjection 0 1).contDiff.contDiffAt.comp ζ (hYP_sm ζ hζ)
  have hψP0 : ψ_P 0 = 0 := by
    have hP0 : P.position 0 = z₀.ofLp := surfaceCartesianEquiv.symm.injective P.center
    simp [ψ_P, Y_P, hP0]
  have hψP_inj : Injective (fderiv ℝ ψ_P 0) := by
    have hYP_fd : fderiv ℝ Y_P 0 = T.toContinuousLinearMap.comp (fderiv ℝ P.position 0) :=
      (T.hasFDerivAt.comp _ ((P.analytic 0 h0).differentiableAt.hasFDerivAt.sub_const _)).fderiv
    have hψP_fd : fderiv ℝ ψ_P 0 = (spatialGraphProjection 0 1).comp (fderiv ℝ Y_P 0) :=
      ((spatialGraphProjection 0 1).hasFDerivAt.comp 0 ((hYP_sm 0 h0).differentiableAt (by simp)).hasFDerivAt).fderiv
    intro v₁ v₂ hv
    have hsub : spatialGraphProjection 0 1 (T (fderiv ℝ P.position 0 (v₁ - v₂))) = 0 := by
      have h1 : fderiv ℝ ψ_P 0 (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
      simpa [hψP_fd, hYP_fd] using h1
    have h2 : T (fderiv ℝ P.position 0 (v₁ - v₂)) 2 = 0 := by
      have hteq : T (fderiv ℝ P.position 0 (v₁ - v₂)) 2 =
          T (coordinateToEuclidean (fderiv ℝ P.position 0 (v₁ - v₂))).ofLp 2 := rfl
      rw [hteq, hT_e3 (coordinateToEuclidean (fderiv ℝ P.position 0 (v₁ - v₂)))]
      let e_id : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.refl ℂ
      exact (chartEuclideanTangent_iff_unitNormal (M := ℂ) (F := P.position) (e := e_id)
        (P.regular 0 h0) _).mp ⟨v₁ - v₂, rfl⟩
    have hT0 : T (fderiv ℝ P.position 0 (v₁ - v₂)) = 0 := by
      ext j; fin_cases j
      · exact congrArg Complex.re hsub
      · exact congrArg Complex.im hsub
      · exact h2
    exact sub_eq_zero.mp (P.regular 0 h0 ((T.injective (hT0.trans (map_zero T).symm)).trans (map_zero _).symm))
  have hψP_bij : Bijective (fderiv ℝ ψ_P 0) :=
    ⟨hψP_inj, LinearMap.surjective_of_injective (f := (fderiv ℝ ψ_P 0).toLinearMap) hψP_inj⟩
  let eL_P : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (fderiv ℝ ψ_P 0).toLinearMap hψP_bij).toContinuousLinearEquiv
  have hDP : HasFDerivAt ψ_P eL_P.toContinuousLinearMap 0 :=
    ((hψP_sm 0 h0).differentiableAt (by simp)).hasFDerivAt
  let eP := (hψP_sm 0 h0).toOpenPartialHomeomorph ψ_P hDP (by simp)
  have h0_src : (0 : ℂ) ∈ eP.source := (hψP_sm 0 h0).mem_toOpenPartialHomeomorph_source hDP (by simp)
  have h0_tgt : (0 : ℂ) ∈ eP.target := by
    have : eP 0 = 0 := hψP0
    rw [← this]; exact eP.map_source h0_src
  have h0e : eP.symm 0 = 0 := by
    have h := eP.left_inv h0_src
    change eP.symm (ψ_P 0) = 0 at h
    rw [hψP0] at h
    exact h
  have heP_symm_sm : ContDiffAt ℝ ∞ eP.symm 0 := by
    have hinv_c := (hψP_sm 0 h0).to_localInverse hDP (by simp)
    rw [hψP0] at hinv_c
    exact hinv_c
  let u_loc : ℂ → ℝ := fun w => Y_P (eP.symm w) 2
  have huloc_sm : ContDiffAt ℝ ∞ u_loc 0 := by
    have h1 : ContDiffAt ℝ ∞ (fun ζ => Y_P ζ 2) (eP.symm 0) := by
      rw [h0e]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp 0
        (hYP_sm 0 h0)
    change ContDiffAt ℝ ∞ ((fun ζ => Y_P ζ 2) ∘ eP.symm) 0
    exact h1.comp 0 heP_symm_sm
  have huloc_fd0 : fderiv ℝ u_loc 0 = 0 := by
    have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (2 : Fin 3)).hasFDerivAt.comp _
      ((hYP_sm (eP.symm 0) (by rwa [h0e])).differentiableAt (by simp)).hasFDerivAt).comp 0
      (heP_symm_sm.differentiableAt (by simp)).hasFDerivAt
    have hfd_eq : fderiv ℝ u_loc 0 =
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (2 : Fin 3)).comp
          (fderiv ℝ Y_P (eP.symm 0))).comp (fderiv ℝ eP.symm 0) := h1.fderiv
    rw [hfd_eq, h0e]
    apply ContinuousLinearMap.ext; intro dir
    have hYP_fd : fderiv ℝ Y_P 0 = T.toContinuousLinearMap.comp (fderiv ℝ P.position 0) :=
      (T.hasFDerivAt.comp _ ((P.analytic 0 h0).differentiableAt.hasFDerivAt.sub_const _)).fderiv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hYP_fd,
      ContinuousLinearEquiv.coe_coe, _root_.zero_apply]
    have hteq : T (fderiv ℝ P.position 0 (fderiv ℝ eP.symm 0 dir)) 2 =
        T (coordinateToEuclidean (fderiv ℝ P.position 0 (fderiv ℝ eP.symm 0 dir))).ofLp 2 := rfl
    rw [hteq, hT_e3 (coordinateToEuclidean (fderiv ℝ P.position 0 (fderiv ℝ eP.symm 0 dir)))]
    let e_id : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.refl ℂ
    exact (chartEuclideanTangent_iff_unitNormal (M := ℂ) (F := P.position) (e := e_id)
      (P.regular 0 h0) _).mp ⟨_, rfl⟩
  -- Pick `r_loc ∈ (0, r₁]` small enough that `u_loc` is a `C^2` minimal graph on `ball 0 r_loc` with `|∇ u_loc|² ≤ 1/4`,
  -- AND `eP.symm '' ball 0 r_loc ⊆ ball 0 (1/4096)` maps into `A.leaf z₀`!
  obtain ⟨r_leaf, hr_leaf_pos, hr_leaf_le, _, hP_leaf⟩ := A.leaf_contains_patch_nbhd hz₀_reg (A.mem_leaf_self z₀) P
  have hev_u : ∀ᶠ w in 𝓝 (0 : ℂ),
      w ∈ eP.target ∧ eP.symm w ∈ ball (0 : ℂ) r_leaf ∧
      ContDiffAt ℝ 2 u_loc w ∧ MinimalGraphEquation u_loc w ∧
      (fderiv ℝ u_loc w 1) ^ 2 + (fderiv ℝ u_loc w I) ^ 2 ≤ 1 / 4 := by
    have hsm_ev : ∀ᶠ w in 𝓝 (0 : ℂ), ContDiffAt ℝ 2 u_loc w := (huloc_sm.of_le (by norm_num)).eventually (by simp)
    have hesm_ev : ∀ᶠ w in 𝓝 (0 : ℂ), ContDiffAt ℝ 2 eP.symm w := (heP_symm_sm.of_le (by norm_num)).eventually (by simp)
    have hball_ev : ∀ᶠ w in 𝓝 (0 : ℂ), eP.symm w ∈ ball (0 : ℂ) r_leaf :=
      heP_symm_sm.continuousAt.eventually (by rw [h0e]; exact isOpen_ball.mem_nhds (mem_ball_self hr_leaf_pos))
    have hgrad_ev : ∀ᶠ w in 𝓝 (0 : ℂ), (fderiv ℝ u_loc w 1) ^ 2 + (fderiv ℝ u_loc w I) ^ 2 ≤ 1 / 4 := by
      have hcont : ContinuousAt (fun w => (fderiv ℝ u_loc w 1) ^ 2 + (fderiv ℝ u_loc w I) ^ 2) 0 := by
        have hfd := (huloc_sm.fderiv_right (m := 1) (by simp)).continuousAt
        exact ((hfd.clm_apply continuousAt_const).pow 2).add ((hfd.clm_apply continuousAt_const).pow 2)
      have h0v : (fderiv ℝ u_loc 0 1) ^ 2 + (fderiv ℝ u_loc 0 I) ^ 2 < 1 / 4 := by
        rw [huloc_fd0]; norm_num
      exact (hcont.eventually (Iio_mem_nhds h0v)).mono fun _ h => h.le
    filter_upwards [eP.open_target.mem_nhds h0_tgt, hball_ev, hsm_ev, hesm_ev, hgrad_ev] with w hwt hwb hsm hesm hgr
    refine ⟨hwt, hwb, hsm, ?_, hgr⟩
    rw [← euclideanGraph_zero_mean_curvature_iff hsm]
    have hP_min : coordinateMeanCurvature P.position (eP.symm w) = 0 :=
      P.meanCurvature_zero (ball_subset_ball hr_leaf_le hwb)
    have hP_tr : coordinateMeanCurvature (fun τ => P.position τ - z₀.ofLp) (eP.symm w) = 0 := by
      have h1 := coordinate_minimal_dilation_translation (a := (1 : ℝ)) one_ne_zero z₀.ofLp hP_min
      simpa only [one_smul] using h1
    have hYP_min : coordinateMeanCurvature Y_P (eP.symm w) = 0 :=
      coordinate_minimal_linear_similarity T (fun a b => by rw [one_mul]; exact hT_orth a b) hP_tr
    have hrep := minimal_surface_reparametrization ((hYP_sm (eP.symm w) (ball_subset_ball hr_leaf_le hwb)).of_le (by simp))
      hesm hYP_min
    have hgr_ev : euclideanGraph u_loc =ᶠ[𝓝 w] Y_P ∘ eP.symm := by
      filter_upwards [eP.open_target.mem_nhds hwt] with w' hw'
      have hψw' : ψ_P (eP.symm w') = w' := eP.right_inv hw'
      ext j; fin_cases j
      · exact (congrArg Complex.re hψw').symm
      · exact (congrArg Complex.im hψw').symm
      · rfl
    rw [coordinateMeanCurvature_congr hgr_ev]
    exact hrep
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hev_u
  let r_loc : ℝ := min r₁ r₂
  have hr_loc_pos : 0 < r_loc := lt_min hr₁_pos hr₂_pos
  have huloc0 : u_loc 0 = 0 := by
    have hP0 : P.position 0 = z₀.ofLp := surfaceCartesianEquiv.symm.injective P.center
    simp [u_loc, h0e, Y_P, hP0]
  -- Repeat the exact Harnack step against `u_loc` on `ball 0 r_loc` to prove `z₀ + T⁻¹(w, u_loc w) ∈ closure E`!
  have huloc_in_cl : ∀ w ∈ ball (0 : ℂ) (r_loc / 4),
      z₀ + coordinateToEuclidean (T.symm ![w.re, w.im, u_loc w]) ∈ closure E := by
    intro w hw
    rw [Metric.mem_closure_iff]
    intro ε hε
    let C_H : ℝ := max 1 minimalGraphSeparationHarnackConstant
    have hCH_pos : 0 < C_H := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let δ_e : ℝ := min (min (η_loc / 2) (c * d / 8)) (ε / (4 * C_H))
    have hδe_pos : 0 < δ_e := lt_min (lt_min (half_pos hη_loc_pos) (by positivity)) (by positivity)
    obtain ⟨e, he_E, he_dist⟩ := Metric.mem_closure_iff.mp hz₀_cl δ_e hδe_pos
    rw [dist_comm] at he_dist
    have huloc_leaf (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) r_loc) :
        z₀ + coordinateToEuclidean (T.symm ![ζ.re, ζ.im, u_loc ζ]) ∈ A.leaf z₀ := by
      have hinfo := hr₂_sub (ball_subset_ball (min_le_right _ _) hζ)
      have hψζ : ψ_P (eP.symm ζ) = ζ := eP.right_inv hinfo.1
      have heq_vec : Y_P (eP.symm ζ) = ![ζ.re, ζ.im, u_loc ζ] := by
        ext j; fin_cases j
        · exact congrArg Complex.re hψζ
        · exact congrArg Complex.im hψζ
        · rfl
      have hpt : z₀ + coordinateToEuclidean (T.symm ![ζ.re, ζ.im, u_loc ζ]) =
          coordinateToEuclidean (P.position (eP.symm ζ)) := by
        rw [← heq_vec]
        change z₀ + coordinateToEuclidean (T.symm (T (P.position (eP.symm ζ) - z₀.ofLp))) = _
        rw [T.symm_apply_apply]
        apply PiLp.ext; intro j; simp
      rw [hpt]
      exact (hP_leaf (eP.symm ζ) hinfo.2.1).1
    by_cases hsame : A.leaf e = A.leaf z₀
    · refine ⟨z₀ + coordinateToEuclidean (T.symm ![w.re, w.im, u_loc w]), ?_, by simpa using hε⟩
      apply hE_sat e he_E
      rw [hsame]
      exact huloc_leaf w (ball_subset_ball (by linarith) hw)
    · have hdisj : Disjoint (A.leaf e) (A.leaf z₀) :=
        (A.leaf_eq_or_disjoint e z₀).resolve_left hsame
      obtain ⟨u_e, hue_leaf, hue_props, hue0⟩ :=
        hmake_graph e (hE_sub he_E).1 (lt_of_lt_of_le he_dist (min_le_left _ _))
      have hne_all : ∀ ζ ∈ ball (0 : ℂ) r_loc, u_e ζ ≠ u_loc ζ := fun ζ hζ heq => by
        have h1 := hue_leaf ζ (ball_subset_ball (min_le_left _ _) hζ)
        rw [heq] at h1
        exact Set.disjoint_left.mp hdisj h1 (huloc_leaf ζ hζ)
      have hdiff_cont : ContinuousOn (fun ζ => u_e ζ - u_loc ζ) (ball (0 : ℂ) r_loc) := fun ζ hζ =>
        ((hue_props ζ (ball_subset_ball (min_le_left _ _) hζ)).1.continuousAt.sub
          (hr₂_sub (ball_subset_ball (min_le_right _ _) hζ)).2.2.1.continuousAt).continuousWithinAt
      have hsign : (∀ ζ ∈ ball (0 : ℂ) r_loc, u_e ζ < u_loc ζ) ∨ (∀ ζ ∈ ball (0 : ℂ) r_loc, u_loc ζ < u_e ζ) := by
        let V₁ : Set ℂ := {ζ ∈ ball (0 : ℂ) r_loc | u_e ζ < u_loc ζ}
        let V₂ : Set ℂ := {ζ ∈ ball (0 : ℂ) r_loc | u_loc ζ < u_e ζ}
        have hV₁ : IsOpen V₁ := by
          have : V₁ = ball (0 : ℂ) r_loc ∩ (fun ζ => u_e ζ - u_loc ζ) ⁻¹' Iio 0 := by
            ext ζ; simp [V₁]
          rw [this]; exact hdiff_cont.isOpen_inter_preimage isOpen_ball isOpen_Iio
        have hV₂ : IsOpen V₂ := by
          have : V₂ = ball (0 : ℂ) r_loc ∩ (fun ζ => u_e ζ - u_loc ζ) ⁻¹' Ioi 0 := by
            ext ζ; simp [V₂, sub_pos]
          rw [this]; exact hdiff_cont.isOpen_inter_preimage isOpen_ball isOpen_Ioi
        have hcov : ball (0 : ℂ) r_loc ⊆ V₁ ∪ V₂ := fun ζ hζ => by
          rcases lt_or_gt_of_ne (hne_all ζ hζ) with h | h
          · exact Or.inl ⟨hζ, h⟩
          · exact Or.inr ⟨hζ, h⟩
        rcases lt_or_gt_of_ne (hne_all 0 (mem_ball_self hr_loc_pos)) with h0 | h0
        · left; intro ζ hζ; by_contra hle
          have hgt : u_loc ζ < u_e ζ := lt_of_le_of_ne (not_lt.mp hle) (hne_all ζ hζ).symm
          obtain ⟨z, _, hz₁, hz₂⟩ := (convex_ball (0 : ℂ) r_loc).isPreconnected V₁ V₂ hV₁ hV₂ hcov
            ⟨0, mem_ball_self hr_loc_pos, mem_ball_self hr_loc_pos, h0⟩ ⟨ζ, hζ, hζ, hgt⟩
          linarith [hz₁.2, hz₂.2]
        · right; intro ζ hζ; by_contra hle
          have hlt : u_e ζ < u_loc ζ := lt_of_le_of_ne (not_lt.mp hle) (hne_all ζ hζ)
          obtain ⟨z, _, hz₁, hz₂⟩ := (convex_ball (0 : ℂ) r_loc).isPreconnected V₁ V₂ hV₁ hV₂ hcov
            ⟨ζ, hζ, hζ, hlt⟩ ⟨0, mem_ball_self hr_loc_pos, mem_ball_self hr_loc_pos, h0⟩
          linarith [hz₁.2, hz₂.2]
      have hhar : |u_e w - u_loc w| ≤ C_H * |u_e 0 - u_loc 0| := by
        have hsub : closedBall (0 : ℂ) (r_loc / 2) ⊆ ball (0 : ℂ) r_loc := closedBall_subset_ball (by linarith)
        have h0_in : (0 : ℂ) ∈ ball (0 : ℂ) ((r_loc / 2) / 2) := mem_ball_self (by positivity)
        have hw_in : w ∈ ball (0 : ℂ) ((r_loc / 2) / 2) := by
          simpa [show (r_loc / 2) / 2 = r_loc / 4 by ring] using hw
        rcases hsign with hlt | hgt
        · have hh := minimal_graph_separation_harnack isOpen_ball (half_pos hr_loc_pos) hsub
            (fun ζ hζ => (hue_props ζ (ball_subset_ball (min_le_left _ _) hζ)).1.of_le (by simp))
            (fun ζ hζ => (hr₂_sub (ball_subset_ball (min_le_right _ _) hζ)).2.2.1)
            (fun ζ hζ => (hue_props ζ (ball_subset_ball (min_le_left _ _) hζ)).2.1)
            (fun ζ hζ => (hr₂_sub (ball_subset_ball (min_le_right _ _) hζ)).2.2.2.1)
            (fun ζ hζ => (hue_props ζ (ball_subset_ball (min_le_left _ _) hζ)).2.2)
            (fun ζ hζ => (hr₂_sub (ball_subset_ball (min_le_right _ _) hζ)).2.2.2.2)
            (fun ζ hζ => hlt ζ (ball_subset_ball (by linarith) hζ)) hw_in h0_in
          have h1 : 0 < u_loc w - u_e w := sub_pos.mpr (hlt w (ball_subset_ball (by linarith) hw))
          have h2 : 0 < u_loc 0 - u_e 0 := sub_pos.mpr (hlt 0 (mem_ball_self hr_loc_pos))
          rw [abs_sub_comm, abs_of_pos h1, abs_sub_comm (u_e 0), abs_of_pos h2]
          exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) h2.le)
        · have hh := minimal_graph_separation_harnack isOpen_ball (half_pos hr_loc_pos) hsub
            (fun ζ hζ => (hr₂_sub (ball_subset_ball (min_le_right _ _) hζ)).2.2.1)
            (fun ζ hζ => (hue_props ζ (ball_subset_ball (min_le_left _ _) hζ)).1.of_le (by simp))
            (fun ζ hζ => (hr₂_sub (ball_subset_ball (min_le_right _ _) hζ)).2.2.2.1)
            (fun ζ hζ => (hue_props ζ (ball_subset_ball (min_le_left _ _) hζ)).2.1)
            (fun ζ hζ => (hr₂_sub (ball_subset_ball (min_le_right _ _) hζ)).2.2.2.2)
            (fun ζ hζ => (hue_props ζ (ball_subset_ball (min_le_left _ _) hζ)).2.2)
            (fun ζ hζ => hgt ζ (ball_subset_ball (by linarith) hζ)) hw_in h0_in
          have h1 : 0 < u_e w - u_loc w := sub_pos.mpr (hgt w (ball_subset_ball (by linarith) hw))
          have h2 : 0 < u_e 0 - u_loc 0 := sub_pos.mpr (hgt 0 (mem_ball_self hr_loc_pos))
          rw [abs_of_pos h1, abs_of_pos h2]
          exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) h2.le)
      refine ⟨z₀ + coordinateToEuclidean (T.symm ![w.re, w.im, u_e w]),
        hE_sat e he_E (hue_leaf w (ball_subset_ball (by linarith [min_le_left r₁ r₂]) hw)), ?_⟩
      have hdist_eq : dist (z₀ + coordinateToEuclidean (T.symm ![w.re, w.im, u_loc w]))
          (z₀ + coordinateToEuclidean (T.symm ![w.re, w.im, u_e w])) = |u_e w - u_loc w| := by
        rw [dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, ← map_sub]
        have hT_norm (v : Fin 3 → ℝ) : ‖coordinateToEuclidean (T.symm v)‖ = ‖coordinateToEuclidean v‖ := by
          apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_eq_dot, inner_eq_dot]
          have h1 := hT_orth (T.symm v) (T.symm v)
          rw [T.apply_symm_apply] at h1
          exact h1.symm
        rw [hT_norm]
        apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
        rw [← real_inner_self_eq_norm_sq, inner_eq_dot, sq_abs]
        change (![w.re, w.im, u_loc w] - ![w.re, w.im, u_e w]) ⬝ᵥ
          (![w.re, w.im, u_loc w] - ![w.re, w.im, u_e w]) = (u_e w - u_loc w) ^ 2
        simp [dotProduct, Fin.sum_univ_three]
        ring
      rw [hdist_eq]
      rw [huloc0, sub_zero] at hhar
      have hlt_e : dist e z₀ < ε / (4 * C_H) := lt_of_lt_of_le he_dist (min_le_right _ _)
      have hbound1 : C_H * |u_e 0| ≤ C_H * (2 * dist e z₀) := mul_le_mul_of_nonneg_left hue0 hCH_pos.le
      have hbound2 : C_H * (2 * dist e z₀) < ε / 2 := by
        have := mul_lt_mul_of_pos_left hlt_e (show 0 < 2 * C_H by positivity)
        have hring : 2 * C_H * (ε / (4 * C_H)) = ε / 2 := by field_simp [hCH_pos.ne']; ring
        linarith
      linarith
  -- Pull back `ball 0 (r_loc / 4)` along `ψ_P` to a ball `ball 0 ρ` in `P`'s domain!
  have hψP_cont0 : ContinuousAt ψ_P 0 := (hψP_sm 0 h0).continuousAt
  have hnear_P : ∀ᶠ ζ in 𝓝 (0 : ℂ), ζ ∈ eP.source ∧ ψ_P ζ ∈ ball (0 : ℂ) (r_loc / 4) :=
    Filter.Eventually.and (eP.open_source.mem_nhds h0_src)
      (hψP_cont0.eventually (by rw [hψP0]; exact isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < r_loc / 4))))
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.mem_nhds_iff.mp hnear_P
  let ρ : ℝ := min ρ₀ (1 / 4096)
  refine ⟨ρ, lt_min hρ₀_pos (by norm_num), min_le_right _ _, fun ζ hζ => ?_⟩
  obtain ⟨hζ_src, hψζ_b⟩ := hρ₀_sub (ball_subset_ball (min_le_left _ _) hζ)
  have hleft : eP.symm (ψ_P ζ) = ζ := eP.left_inv hζ_src
  have hpt : z₀ + coordinateToEuclidean (T.symm ![(ψ_P ζ).re, (ψ_P ζ).im, u_loc (ψ_P ζ)]) =
      coordinateToEuclidean (P.position ζ) := by
    have hvec : ![(ψ_P ζ).re, (ψ_P ζ).im, u_loc (ψ_P ζ)] = Y_P ζ := by
      ext j; fin_cases j
      · rfl
      · rfl
      · simp [u_loc, hleft]
    rw [hvec]
    change z₀ + coordinateToEuclidean (T.symm (T (P.position ζ - z₀.ofLp))) = _
    rw [T.symm_apply_apply]
    apply PiLp.ext; intro j; simp
  rw [← hpt]
  exact huloc_in_cl (ψ_P ζ) hψζ_b

/-- **Regular Closure Leaf-Saturation Theorem**:
for ANY leaf-saturated subset `E ⊆ L \ S`, every regular point `y ∈ closure E ∩ (L \ S)` carries
its entire blowdown lamination leaf inside `closure E` (`A.leaf y ⊆ closure E`)! -/
theorem regular_closure_leaf_saturated
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {E : Set E3} (hE_sub : E ⊆ L \ S) (hE_sat : ∀ x ∈ E, A.leaf x ⊆ E)
    {y : E3} (hy_cl : y ∈ closure E) (hy_reg : y ∈ L \ S) :
    A.leaf y ⊆ closure E := by
  have _ := hy_reg
  have hstep : ∀ u v : E3, A.directStep u v → (u ∈ closure E ↔ v ∈ closure E) := by
    intro u v hds
    obtain ⟨hu_reg, _, r, hr_pos, hr_le, hreg_ball, ζ, hζ_ball, hPζ⟩ := hds
    let P := A.patches u hu_reg
    let U₁ : Set ℂ := {w ∈ ball (0 : ℂ) r | coordinateToEuclidean (P.position w) ∈ closure E}
    let U₂ : Set ℂ := {w ∈ ball (0 : ℂ) r | coordinateToEuclidean (P.position w) ∉ closure E}
    have hP_cont : ContinuousOn (fun w => coordinateToEuclidean (P.position w)) (ball (0 : ℂ) r) :=
      fun w hw => (coordinateToEuclidean.continuous.continuousAt.comp
        (P.analytic w (ball_subset_ball hr_le hw)).continuousAt).continuousWithinAt
    have hU₂_open : IsOpen U₂ := hP_cont.isOpen_inter_preimage isOpen_ball isClosed_closure.isOpen_compl
    have hU₁_open : IsOpen U₁ := by
      rw [isOpen_iff_mem_nhds]
      intro w ⟨hw_b, hw_cl⟩
      let y_w : E3 := coordinateToEuclidean (P.position w)
      have hyw_reg : y_w ∈ L \ S := hreg_ball w hw_b
      obtain ⟨ρ, hρ_pos, _, hρ_cl⟩ :=
        regular_closure_open_in_patch hfiner A regular hits outside hE_sub hE_sat hyw_reg hw_cl
      let Q := A.patches y_w hyw_reg
      have hsame : Q.position 0 = P.position w := surfaceCartesianEquiv.symm.injective Q.center
      have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4096) := mem_ball_self (by norm_num)
      obtain ⟨U_Q, U_P, _, hUP_open, _, hw_UP, hUQ_sub, hUP_sub, _, _, hEqImg⟩ :=
        Q.compatible A.positive P h0 (ball_subset_ball hr_le hw_b) hsame
          (Metric.ball_mem_nhds (0 : ℂ) hρ_pos) (isOpen_ball.mem_nhds hw_b)
      filter_upwards [hUP_open.mem_nhds hw_UP] with w' hw'
      have hmem : P.position w' ∈ Q.position '' U_Q := hEqImg.symm ▸ ⟨w', hw', rfl⟩
      obtain ⟨τ, hτ_UQ, hτ_eq⟩ := hmem
      refine ⟨hUP_sub hw', ?_⟩
      have hEq : coordinateToEuclidean (P.position w') = coordinateToEuclidean (Q.position τ) :=
        congrArg coordinateToEuclidean hτ_eq.symm
      rw [hEq]
      exact hρ_cl τ (hUQ_sub hτ_UQ)
    have hcov : ball (0 : ℂ) r ⊆ U₁ ∪ U₂ := fun w hw => by
      by_cases h : coordinateToEuclidean (P.position w) ∈ closure E
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr ⟨hw, h⟩
    have h0b : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr_pos
    constructor
    · intro hu_cl
      by_contra hv_not
      obtain ⟨w, _, hw₁, hw₂⟩ := (convex_ball (0 : ℂ) r).isPreconnected U₁ U₂ hU₁_open hU₂_open hcov
        ⟨0, h0b, h0b, by simpa only [P.center] using hu_cl⟩
        ⟨ζ, hζ_ball, hζ_ball, by rw [hPζ]; exact hv_not⟩
      exact hw₂.2 hw₁.2
    · intro hv_cl
      by_contra hu_not
      obtain ⟨w, _, hw₁, hw₂⟩ := (convex_ball (0 : ℂ) r).isPreconnected U₁ U₂ hU₁_open hU₂_open hcov
        ⟨ζ, hζ_ball, hζ_ball, by rw [hPζ]; exact hv_cl⟩
        ⟨0, h0b, h0b, by simpa only [P.center] using hu_not⟩
      exact hw₂.2 hw₁.2
  have heqv : ∀ u v : E3, Relation.EqvGen A.directStep u v → (u ∈ closure E ↔ v ∈ closure E) := by
    intro u v h
    induction h with
    | rel a b hab => exact hstep a b hab
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  intro z hz
  exact (heqv y z hz).mp hy_cl

/-! ### Part 4: Hoffman–Meeks Halfspace Corollaries for Closures of Regular Leaves -/

/-- Any regular blowdown leaf `A.leaf x` whose Euclidean closure avoids `S` and lies in a closed
halfspace `{y | c₀ ≤ ⟪y, n₀⟫}` contains an entire flat blowdown plane `IsFlatBlowdownPlane A n₀ h₀`
(`c₀ ≤ h₀`) in its closure! -/
theorem leaf_closure_halfspace_contains_flat_plane
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x : E3} (hx : x ∈ L \ S) (hdisj : Disjoint (closure (A.leaf x)) S)
    {n₀ : E3} (hn₀ : ‖n₀‖ = 1) {c₀ : ℝ} (hhalf : ∀ y ∈ A.leaf x, c₀ ≤ ⟪y, n₀⟫) :
    ∃ h₀ : ℝ, c₀ ≤ h₀ ∧ IsFlatBlowdownPlane A n₀ h₀ ∧ {y : E3 | ⟪y, n₀⟫ = h₀} ⊆ closure (A.leaf x) := by
  have hE_sub : A.leaf x ⊆ L \ S := fun y hy => A.leaf_subset_regular hx hy
  have hE_sat : ∀ y ∈ A.leaf x, A.leaf y ⊆ A.leaf x := fun y hy z hz =>
    Relation.EqvGen.trans x y z hy hz
  have hcl_L : closure (A.leaf x) ⊆ L :=
    closure_minimal (fun y hy => (hE_sub hy).1) A.closedL
  have hcl_sub : closure (A.leaf x) ⊆ L \ S := fun y hy =>
    ⟨hcl_L hy, Set.disjoint_left.mp hdisj hy⟩
  have hcl_sat : ∀ y ∈ closure (A.leaf x), A.leaf y ⊆ closure (A.leaf x) := fun y hy =>
    regular_closure_leaf_saturated hfiner A regular hits outside hE_sub hE_sat hy (hcl_sub hy)
  have hcl_half : ∀ y ∈ closure (A.leaf x), c₀ ≤ ⟪y, n₀⟫ := by
    have hclosed : IsClosed {y : E3 | c₀ ≤ ⟪y, n₀⟫} :=
      isClosed_le continuous_const (continuous_id.inner continuous_const)
    exact closure_minimal hhalf hclosed
  exact closed_regular_subset_halfspace_contains_plane A ⟨x, subset_closure (A.mem_leaf_self x)⟩
    hcl_sub isClosed_closure hcl_sat hn₀ hcl_half

/-- Two-axis normal rigidity for a regular leaf whose closure avoids `S` and stays in a halfspace
`{c₀ ≤ ⟪y, n₀⟫}` with `0 < c₀`: forces `n₀ ∈ {±e₁, ±e₃}`! -/
theorem leaf_closure_two_axis_halfspace_normal
    (cm : OneSidedEmbeddedMinimalDiskEstimate)
    {s : PaperSurface} (hx1 : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (hx3 : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {a : ℕ → ℝ} (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop, ∃ p : s.carrier,
      a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    (hno_x2 : ∀ t : ℝ, t ≠ 0 → coordinateToEuclidean ![0, t, 0] ∉ S)
    {x : E3} (hx : x ∈ L \ S) (hdisj : Disjoint (closure (A.leaf x)) S)
    {n₀ : E3} (hn₀ : ‖n₀‖ = 1) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hhalf : ∀ y ∈ A.leaf x, c₀ ≤ ⟪y, n₀⟫) :
    (n₀ = coordinateToEuclidean ![1, 0, 0] ∨ n₀ = -coordinateToEuclidean ![1, 0, 0]) ∨
    (n₀ = coordinateToEuclidean ![0, 0, 1] ∨ n₀ = -coordinateToEuclidean ![0, 0, 1]) := by
  obtain ⟨h₀, hc₀_le, hflat, _⟩ :=
    leaf_closure_halfspace_contains_flat_plane hfiner A regular hits outside hx hdisj hn₀ hhalf
  rcases flat_plane_nonzero_normal_x1_or_x3 cm
      s hx1 hx3 a shrinks hfiner A blowup regular hits outside hno_x2
      (lt_of_lt_of_le hc₀ hc₀_le).ne' hflat with h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

end TwoAxisHelicoid.Paper
