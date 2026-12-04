import TwoAxisHelicoid.TwoAxisSingularSmoothLeaf
import TwoAxisHelicoid.TwoAxisLeafDoubleSheet
import TwoAxisHelicoid.TwoAxisSlabFoliationOfFlatPlane
import TwoAxisHelicoid.TwoAxisUnconditionalCM4

/-!
# Track A2-9g: Conical Regularity Wedge Around Nonzero Singular Blowdown Points

Pure-axiom, zero-`TraceData` module proving the **Conical Regularity Wedge** around every
nonzero singular point `x₀ ∈ S \ {0}` of a `PaperSurface` blowdown `(S, L, l, A)`:

1. `paper_singular_blowdown_conical_wedge`:
   combines Module 6 (`paper_singular_blowdown_smooth_extended_leaf`), Module 7
   (`paper_singular_blowdown_leaf_has_double_normal_sheets`), and Module 9d0
   (`paper_unconditional_two_near_sheets_estimate`, CM IV Corollary 0.4) to show that around
   the smooth extended minimal disk `D(x₀) = {x₀ + T_lim⁻¹(z, u_ext z) | ‖z‖ < r₀}` (`D(x₀) \ {x₀} ⊆ Λ₀`,
   every point of `Λ₀` has `HasDoubleNormalSheets`), there exist universal constants `α_cone > 0` and
   `C_cone > 0` such that for EVERY `z ∈ ball 0 r₀ \ {0}`:
   - the entire Euclidean ball `ball (x₀ + T_lim⁻¹(z, u_ext z)) (α_cone * ‖z‖)` is **completely disjoint from `S`**, AND
   - along the blowdown ultrafilter `l`, `a n • s.position` has uniform quantitative curvature bound
     `surfaceCurvatureScale (fun w => a n • s.position w) q ≤ C_cone / ‖z‖` on that entire ball!
2. `singular_set_avoids_conical_wedge`:
   direct geometric corollary: for every `z ∈ ball 0 r₀ \ {0}` and `|t| < α_cone * ‖z‖`,
   `x₀ + T_lim⁻¹(z, u_ext z + t) ∉ S`, so `S` cannot accumulate on `x₀` tangentially to `D(x₀)`!
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper
open TwoAxisHelicoid
open Complex Set Function Metric Filter Topology Module InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "E3" => SurfaceEuclideanSpace

/-! ### Part 1: Local Helpers (Orthogonal Frame Norm, Dilated Cuts, Openness of Shifted Graphs) -/

private lemma orth_equiv_norm_eq_9g (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (hT_orth : ∀ u v, T u ⬝ᵥ T v = u ⬝ᵥ v) (v : Fin 3 → ℝ) :
    ‖coordinateToEuclidean (T v)‖ = ‖coordinateToEuclidean v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_eq_dot, inner_eq_dot]
  exact hT_orth v v

private lemma orth_equiv_symm_norm_eq_9g (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (hT_orth : ∀ u v, T u ⬝ᵥ T v = u ⬝ᵥ v) (v : Fin 3 → ℝ) :
    ‖coordinateToEuclidean (T.symm v)‖ = ‖coordinateToEuclidean v‖ := by
  have h1 := orth_equiv_norm_eq_9g T hT_orth (T.symm v)
  rw [T.apply_symm_apply] at h1
  exact h1.symm

private lemma orth_equiv_proj_dist_le_9g (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (hT_orth : ∀ u v, T u ⬝ᵥ T v = u ⬝ᵥ v) (u v : Fin 3 → ℝ) :
    dist (spatialGraphProjection 0 1 (T u)) (spatialGraphProjection 0 1 (T v)) ≤
      dist (coordinateToEuclidean u) (coordinateToEuclidean v) := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub, ← map_sub]
  have hnorm : ‖coordinateToEuclidean (T (u - v))‖ = ‖coordinateToEuclidean (u - v)‖ :=
    orth_equiv_norm_eq_9g T hT_orth (u - v)
  rw [← hnorm]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← real_inner_self_eq_norm_sq, inner_eq_dot]
  simp only [spatialGraphProjection, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe,
    Complex.equivRealProdCLM_symm_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.add_im, Complex.mul_im, zero_add, dotProduct, Fin.sum_univ_three]
  change T (u - v) 0 * T (u - v) 0 + T (u - v) 1 * T (u - v) 1 ≤
    T (u - v) 0 * T (u - v) 0 + T (u - v) 1 * T (u - v) 1 + T (u - v) 2 * T (u - v) 2
  nlinarith [sq_nonneg (T (u - v) 2)]

private lemma orth_equiv_inv_opNorm_le_9g (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (hT_orth : ∀ u v, T u ⬝ᵥ T v = u ⬝ᵥ v) :
    ‖T.symm.toContinuousLinearMap‖ ≤ 3 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  have hle_j : ∀ j : Fin 3, |T.symm v j| ≤ ‖coordinateToEuclidean (T.symm v)‖ := fun j => by
    apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
    rw [sq_abs, ← real_inner_self_eq_norm_sq, inner_eq_dot]
    simp only [dotProduct, Fin.sum_univ_three]
    fin_cases j
    · change T.symm v 0 ^ 2 ≤ T.symm v 0 * T.symm v 0 + T.symm v 1 * T.symm v 1 + T.symm v 2 * T.symm v 2
      nlinarith [sq_nonneg (T.symm v 1), sq_nonneg (T.symm v 2)]
    · change T.symm v 1 ^ 2 ≤ T.symm v 0 * T.symm v 0 + T.symm v 1 * T.symm v 1 + T.symm v 2 * T.symm v 2
      nlinarith [sq_nonneg (T.symm v 0), sq_nonneg (T.symm v 2)]
    · change T.symm v 2 ^ 2 ≤ T.symm v 0 * T.symm v 0 + T.symm v 1 * T.symm v 1 + T.symm v 2 * T.symm v 2
      nlinarith [sq_nonneg (T.symm v 0), sq_nonneg (T.symm v 1)]
  have hnorm_v : ‖coordinateToEuclidean v‖ ≤ 3 * ‖v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [← real_inner_self_eq_norm_sq, inner_eq_dot]
    simp only [dotProduct, Fin.sum_univ_three]
    change v 0 * v 0 + v 1 * v 1 + v 2 * v 2 ≤ (3 * ‖v‖) ^ 2
    have h0 : |v 0| ≤ ‖v‖ := norm_le_pi_norm v 0
    have h1 : |v 1| ≤ ‖v‖ := norm_le_pi_norm v 1
    have h2 : |v 2| ≤ ‖v‖ := norm_le_pi_norm v 2
    have hs0 : v 0 * v 0 ≤ ‖v‖ ^ 2 := by rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
    have hs1 : v 1 * v 1 ≤ ‖v‖ ^ 2 := by rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hs2 : v 2 * v 2 ≤ ‖v‖ ^ 2 := by rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    nlinarith [sq_nonneg ‖v‖]
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  calc ‖T.symm v j‖ = |T.symm v j| := rfl
    _ ≤ ‖coordinateToEuclidean (T.symm v)‖ := hle_j j
    _ = ‖coordinateToEuclidean v‖ := orth_equiv_symm_norm_eq_9g T hT_orth v
    _ ≤ 3 * ‖v‖ := hnorm_v

private lemma orth_equiv_symm_tendsto_9g
    {l : Filter ℕ} {T_n : ℕ → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {T_lim : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    (hT_orth_all : ∀ n u v, T_n n u ⬝ᵥ T_n n v = u ⬝ᵥ v)
    (hT_lim_orth : ∀ u v, T_lim u ⬝ᵥ T_lim v = u ⬝ᵥ v)
    (hT_lim : Tendsto (fun n => (T_n n).toContinuousLinearMap) l (𝓝 T_lim.toContinuousLinearMap)) :
    Tendsto (fun n => (T_n n).symm.toContinuousLinearMap) l (𝓝 T_lim.symm.toContinuousLinearMap) := by
  have hsub : Tendsto (fun n => ‖(T_n n).toContinuousLinearMap - T_lim.toContinuousLinearMap‖) l (𝓝 0) := by
    simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hT_lim
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) (by simpa using hsub.const_mul 9)
  rw [dist_eq_norm]
  have hfac : (T_n n).symm.toContinuousLinearMap - T_lim.symm.toContinuousLinearMap =
      (T_n n).symm.toContinuousLinearMap.comp
        ((T_lim.toContinuousLinearMap - (T_n n).toContinuousLinearMap).comp
          T_lim.symm.toContinuousLinearMap) := by
    ext v; simp
  rw [hfac]
  calc ‖(T_n n).symm.toContinuousLinearMap.comp
          ((T_lim.toContinuousLinearMap - (T_n n).toContinuousLinearMap).comp
            T_lim.symm.toContinuousLinearMap)‖
      ≤ ‖(T_n n).symm.toContinuousLinearMap‖ *
          ‖(T_lim.toContinuousLinearMap - (T_n n).toContinuousLinearMap).comp
            T_lim.symm.toContinuousLinearMap‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖(T_n n).symm.toContinuousLinearMap‖ *
          (‖T_lim.toContinuousLinearMap - (T_n n).toContinuousLinearMap‖ *
            ‖T_lim.symm.toContinuousLinearMap‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ 3 * (‖(T_n n).toContinuousLinearMap - T_lim.toContinuousLinearMap‖ * 3) := by
        rw [norm_sub_rev]
        exact mul_le_mul (orth_equiv_inv_opNorm_le_9g (T_n n) (hT_orth_all n))
          (mul_le_mul_of_nonneg_left (orth_equiv_inv_opNorm_le_9g T_lim hT_lim_orth) (norm_nonneg _))
          (by positivity) (by norm_num)
    _ = 9 * ‖(T_n n).toContinuousLinearMap - T_lim.toContinuousLinearMap‖ := by ring

/-- Dilated transverse disk cuts on any open interval `(r₁, r₂)` outside the compact genus core. -/
private lemma paper_dilated_transverseDiskCutAt_Ioo_9g (s : PaperSurface) :
    ∃ B : ℝ, 0 < B ∧ ∀ a : ℝ, 0 < a → ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → ∀ c : E3,
      a * B + r₂ ≤ ‖c‖ →
      ∃ R ∈ Ioo r₁ r₂, TransverseDiskCutAt (fun q => a • s.position q) c R := by
  obtain ⟨B, hB_pos, hcut⟩ := paper_transverse_ball_closed_disks_outside_fixed_core s
    (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ))
  refine ⟨B, hB_pos, fun a ha r₁ r₂ hr₁ hr12 c hfar => ?_⟩
  let c₀ : E3 := a⁻¹ • c
  have hc₀_far : B + r₂ / a ≤ ‖c₀‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
    apply (mul_le_mul_iff_right₀ ha).mp
    have h1 : a⁻¹ * ‖c‖ * a = ‖c‖ := by field_simp [ha.ne']
    have h2 : (B + r₂ / a) * a = a * B + r₂ := by field_simp [ha.ne']
    linarith
  have : SecondCountableTopology s.carrier := s.closedEmbedding.isInducing.secondCountableTopology
  obtain ⟨R₀, hR₀_in, htrans₀⟩ := minimal_surface_exists_regular_radius s.regular_charts s.minimal
    c₀ (div_nonneg hr₁.le ha.le) (div_lt_div_of_pos_right hr12 ha)
  have hR₀_pos : 0 < R₀ := lt_trans (div_pos hr₁ ha) hR₀_in.1
  have hdisks₀ := hcut R₀ hR₀_pos c₀ (by linarith [hR₀_in.2]) htrans₀
  let R : ℝ := a * R₀
  have hR_in : R ∈ Ioo r₁ r₂ := by
    constructor
    · have h1 := mul_lt_mul_of_pos_left hR₀_in.1 ha
      rw [mul_div_cancel₀ _ ha.ne'] at h1
      exact h1
    · have h2 := mul_lt_mul_of_pos_left hR₀_in.2 ha
      rw [mul_div_cancel₀ _ ha.ne'] at h2
      exact h2
  refine ⟨R, hR_in, ?_, ?_⟩
  · intro q hq
    have hq₀ : dist (coordinateToEuclidean (s.position q)) c₀ = R₀ := by
      have h1 : a * dist (coordinateToEuclidean (s.position q)) c₀ = a * R₀ := by
        calc a * dist (coordinateToEuclidean (s.position q)) c₀
            = ‖a • (coordinateToEuclidean (s.position q) - c₀)‖ := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, dist_eq_norm]
          _ = dist (a • coordinateToEuclidean (s.position q)) c := by
                rw [smul_sub, show a • c₀ = c by simp [c₀, smul_smul, ha.ne'], dist_eq_norm]
          _ = a * R₀ := by simpa [Function.comp_def, map_smul, R] using hq
      exact mul_left_cancel₀ ha.ne' h1
    obtain ⟨b, hqb, v, hv⟩ := htrans₀ q hq₀
    refine ⟨b, hqb, v, ?_⟩
    have hfd : fderiv ℝ ((fun w => a • s.position w) ∘ (chartAt ℂ b).symm) ((chartAt ℂ b) q) =
        a • fderiv ℝ (s.position ∘ (chartAt ℂ b).symm) ((chartAt ℂ b) q) :=
      (((s.regular_charts b ((chartAt ℂ b) q) ((chartAt ℂ b).map_source hqb)).1.differentiableAt
        (by simp)).hasFDerivAt.const_smul a).fderiv
    have hdiff : c - (coordinateToEuclidean ∘ fun w => a • s.position w) q =
        a • (c₀ - coordinateToEuclidean (s.position q)) := by
      simp only [Function.comp_def, map_smul, smul_sub, c₀, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    rw [hfd, _root_.smul_apply, map_smul, hdiff, real_inner_smul_left, real_inner_smul_right]
    exact mul_ne_zero ha.ne' (mul_ne_zero ha.ne' hv)
  · intro p hp
    have hset_eq : (coordinateToEuclidean ∘ fun w => a • s.position w) ⁻¹' ball c R =
        (coordinateToEuclidean ∘ s.position) ⁻¹' ball c₀ R₀ := by
      ext w
      simp only [mem_preimage, mem_ball, Function.comp_def, map_smul]
      have hd : dist (a • coordinateToEuclidean (s.position w)) c =
          a * dist (coordinateToEuclidean (s.position w)) c₀ := by
        rw [dist_eq_norm, dist_eq_norm, show c = a • c₀ by simp [c₀, smul_smul, ha.ne'],
          ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      rw [hd, show R = a * R₀ from rfl, mul_lt_mul_iff_right₀ ha]
    have hp₀ : (coordinateToEuclidean ∘ s.position) p ∈ ball c₀ R₀ := by
      change p ∈ (coordinateToEuclidean ∘ s.position) ⁻¹' ball c₀ R₀
      rw [← hset_eq]; exact hp
    obtain ⟨hfr₀, D, hD⟩ := hdisks₀ p hp₀
    have hV_eq : connectedComponentIn ((coordinateToEuclidean ∘ fun w => a • s.position w) ⁻¹' ball c R) p =
        connectedComponentIn ((coordinateToEuclidean ∘ s.position) ⁻¹' ball c₀ R₀) p := by
      rw [hset_eq]
    refine ⟨?_, ?_⟩
    · intro q hq
      rw [hV_eq] at hq
      have hq₀ : dist (coordinateToEuclidean (s.position q)) c₀ = R₀ := mem_sphere.mp (hfr₀ q hq)
      rw [mem_sphere]
      change dist (coordinateToEuclidean (a • s.position q)) c = R
      rw [map_smul]
      have hd : dist (a • coordinateToEuclidean (s.position q)) c =
          a * dist (coordinateToEuclidean (s.position q)) c₀ := by
        rw [dist_eq_norm, dist_eq_norm, show c = a • c₀ by simp [c₀, smul_smul, ha.ne'],
          ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      rw [hd, hq₀]
    · rw [hV_eq]; exact ⟨D, hD⟩

/-- Openness of a smooth shifted rotated graph section in a regular immersed surface. -/
private lemma smooth_shifted_rotated_graph_isOpen_9g {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M] {Y : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (b₀ : Fin 3 → ℝ)
    {U : Set ℂ} (hU : IsOpen U) {Φ : ℂ → M} {g : ℂ → ℝ}
    (hcont : ContinuousOn Φ U) (hsm : ∀ w ∈ U, ContDiffAt ℝ ∞ g w)
    (hgraph : ∀ w ∈ U, T (Y (Φ w) - b₀) = ![w.re, w.im, g w]) :
    IsOpen (Φ '' U) := by
  rw [isOpen_iff_forall_mem_open]
  rintro p ⟨w₀, hw₀, rfl⟩
  let e := chartAt ℂ (Φ w₀)
  have hp_src : Φ w₀ ∈ e.source := mem_chart_source ℂ (Φ w₀)
  set z₀ : ℂ := e (Φ w₀)
  have hz₀_tgt : z₀ ∈ e.target := e.map_source hp_src
  obtain ⟨hf_sm0, hf_inj0⟩ := regular (Φ w₀) z₀ hz₀_tgt
  let f : ℂ → Fin 3 → ℝ := fun τ => T (Y (e.symm τ) - b₀)
  have hf_sm : ContDiffAt ℝ ∞ f z₀ := T.contDiff.contDiffAt.comp _ (hf_sm0.sub contDiffAt_const)
  have hf_inj : Injective (fderiv ℝ f z₀) := by
    have hfd : fderiv ℝ f z₀ = T.toContinuousLinearMap.comp (fderiv ℝ (Y ∘ e.symm) z₀) :=
      (T.hasFDerivAt.comp _ ((hf_sm0.differentiableAt (by simp)).hasFDerivAt.sub_const b₀)).fderiv
    rw [hfd]; exact T.injective.comp hf_inj0
  let ψ : ℂ → ℂ := e ∘ Φ
  have hΦ_cont : ContinuousAt Φ w₀ := hcont.continuousAt (hU.mem_nhds hw₀)
  have hψ_cont : ContinuousAt ψ w₀ := (e.continuousAt hp_src).comp hΦ_cont
  have hfψ_eq : f ∘ ψ =ᶠ[𝓝 w₀] euclideanGraph g := by
    filter_upwards [hU.mem_nhds hw₀, hΦ_cont.eventually (e.open_source.mem_nhds hp_src)] with w hwU hwsrc
    change T (Y (e.symm (e (Φ w))) - b₀) = euclideanGraph g w
    rw [e.left_inv hwsrc, hgraph w hwU]; rfl
  have hfψ_sm : ContDiffAt ℝ ∞ (f ∘ ψ) w₀ :=
    (euclideanGraph_contDiffAt (hsm w₀ hw₀)).congr_of_eventuallyEq hfψ_eq
  have hψ_sm : ContDiffAt ℝ ∞ ψ w₀ :=
    contDiffAt_of_comp_immersion hf_sm hf_inj hψ_cont hfψ_sm
  let F : ℂ → ℂ := spatialGraphProjection 0 1 ∘ f
  have hF_sm : ContDiffAt ℝ ∞ F z₀ := (spatialGraphProjection 0 1).contDiff.contDiffAt.comp z₀ hf_sm
  have hFψ_eq : F ∘ ψ =ᶠ[𝓝 w₀] id := by
    filter_upwards [hfψ_eq] with w hw
    change spatialGraphProjection 0 1 ((f ∘ ψ) w) = w
    rw [hw]; apply Complex.ext <;> simp [spatialGraphProjection, euclideanGraph]
  have hcomp_deriv : (fderiv ℝ F z₀).comp (fderiv ℝ ψ w₀) = ContinuousLinearMap.id ℝ ℂ := by
    have h1 := ((hF_sm.differentiableAt (by simp)).hasFDerivAt.comp w₀
      (hψ_sm.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hFψ_eq.symm
    exact h1.unique (hasFDerivAt_id w₀)
  have hψ_inj : Injective (fderiv ℝ ψ w₀) := fun u v huv => by
    have h1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L u) hcomp_deriv
    have h2 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hcomp_deriv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, ← h2, huv]
  have hψ_bij : Bijective (fderiv ℝ ψ w₀) :=
    ⟨hψ_inj, LinearMap.surjective_of_injective (f := (fderiv ℝ ψ w₀).toLinearMap) hψ_inj⟩
  let eL : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (fderiv ℝ ψ w₀).toLinearMap hψ_bij).toContinuousLinearEquiv
  have hStrict : HasStrictFDerivAt ψ eL.toContinuousLinearMap w₀ :=
    hψ_sm.hasStrictFDerivAt (by simp)
  have hopen_ψ := hStrict.map_nhds_eq_of_equiv
  have hU_nb : U ∩ Φ ⁻¹' e.source ∈ 𝓝 w₀ :=
    inter_mem (hU.mem_nhds hw₀) (hΦ_cont.eventually (e.open_source.mem_nhds hp_src))
  have himg_nb : ψ '' (U ∩ Φ ⁻¹' e.source) ∈ 𝓝 z₀ := by
    change ψ '' (U ∩ Φ ⁻¹' e.source) ∈ 𝓝 (ψ w₀)
    rw [← hopen_ψ]; exact Filter.image_mem_map hU_nb
  obtain ⟨W, hW_sub, hWo, hz₀W⟩ := _root_.mem_nhds_iff.mp himg_nb
  let O := e.source ∩ e ⁻¹' W
  refine ⟨O, ?_, e.continuousOn.isOpen_inter_preimage e.open_source hWo, ⟨hp_src, hz₀W⟩⟩
  rintro q ⟨hq_src, hqW⟩
  obtain ⟨w, ⟨hwU, hw_src⟩, hψw⟩ := hW_sub hqW
  exact ⟨w, hwU, e.injOn hw_src hq_src hψw⟩

/-- Two strictly ordered smooth graphs over an open ball covering the projection of `ball c R`
necessarily lie in **disjoint** connected components of `X ⁻¹' ball c R`! -/
private lemma two_ordered_graphs_disjoint_components_9g {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M] {Y : M → Fin 3 → ℝ}
    (hY_emb : IsClosedEmbedding Y) (hY_reg : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (b₀ : Fin 3 → ℝ)
    {z : ℂ} {ρ : ℝ} (hρ_pos : 0 < ρ)
    {Φ₁ Φ₂ : ℂ → M} {h₁ h₂ : ℂ → ℝ}
    (hΦ₁_cont : ContinuousOn Φ₁ (ball z ρ))
    (hh₁_sm : ∀ w ∈ ball z ρ, ContDiffAt ℝ ∞ h₁ w)
    (hsep : h₁ z < h₂ z)
    (hgr₁ : ∀ w ∈ ball z ρ, T (Y (Φ₁ w) - b₀) = ![w.re, w.im, h₁ w])
    (hgr₂z : T (Y (Φ₂ z) - b₀) = ![z.re, z.im, h₂ z])
    {c : E3} {R : ℝ}
    (hproj_in : ∀ m : M, dist (coordinateToEuclidean (Y m)) c < R →
      spatialGraphProjection 0 1 (T (Y m - b₀)) ∈ ball z ρ) :
    Φ₂ z ∉ connectedComponentIn ((coordinateToEuclidean ∘ Y) ⁻¹' ball c R) (Φ₁ z) := by
  let X : M → E3 := coordinateToEuclidean ∘ Y
  let V : Set M := connectedComponentIn (X ⁻¹' ball c R) (Φ₁ z)
  by_cases h1_in : Φ₁ z ∈ X ⁻¹' ball c R
  · have hV_conn : IsPreconnected V := isPreconnected_connectedComponentIn
    have h1V : Φ₁ z ∈ V := mem_connectedComponentIn h1_in
    let π : (Fin 3 → ℝ) → ℂ := fun v => spatialGraphProjection 0 1 (T (v - b₀))
    let zc : (Fin 3 → ℝ) → ℝ := fun v => T (v - b₀) 2
    have hsheet_open : IsOpen (Φ₁ '' ball z ρ) :=
      smooth_shifted_rotated_graph_isOpen_9g hY_reg T b₀ isOpen_ball hΦ₁_cont hh₁_sm hgr₁
    have hV_proj : ∀ m ∈ V, π (Y m) ∈ ball z ρ := fun m hm => by
      have hm_ball : X m ∈ ball c R := connectedComponentIn_subset (X ⁻¹' ball c R) (Φ₁ z) hm
      exact hproj_in m (mem_ball.mp hm_ball)
    have hG_iff : ∀ m ∈ V, m ∈ Φ₁ '' ball z ρ ↔ zc (Y m) = h₁ (π (Y m)) := fun m hm => by
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hπw : π (Y (Φ₁ w)) = w := by
          dsimp only [π]; rw [hgr₁ w hw]
          apply Complex.ext <;> simp [spatialGraphProjection]
        rw [hπw]; dsimp only [zc]; rw [hgr₁ w hw]; rfl
      · intro heq
        let w := π (Y m)
        have hw : w ∈ ball z ρ := hV_proj m hm
        have hTY : T (Y m - b₀) = T (Y (Φ₁ w) - b₀) := by
          rw [hgr₁ w hw]
          ext j; fin_cases j
          · rfl
          · rfl
          · exact heq
        have hYeq : Y m = Y (Φ₁ w) := sub_left_inj.mp (T.injective hTY)
        exact ⟨w, hw, (hY_emb.injective hYeq).symm⟩
    have hh₁_cont : ContinuousOn h₁ (ball z ρ) := fun w hw => (hh₁_sm w hw).continuousAt.continuousWithinAt
    have hcont_diff : ContinuousOn (fun m => zc (Y m) - h₁ (π (Y m))) V := by
      have hsub_cont : Continuous (fun m : M => T (Y m - b₀)) :=
        T.continuous.comp (hY_emb.continuous.sub continuous_const)
      have h_zc : ContinuousOn (fun m : M => zc (Y m)) V :=
        ((continuous_apply 2).comp hsub_cont).continuousOn
      have h_h1 : ContinuousOn (fun m : M => h₁ (π (Y m))) V :=
        hh₁_cont.comp ((spatialGraphProjection 0 1).continuous.comp hsub_cont).continuousOn hV_proj
      exact h_zc.sub h_h1
    have hopen_sub : IsOpen {m : V | (m : M) ∈ Φ₁ '' ball z ρ} :=
      hsheet_open.preimage continuous_subtype_val
    have hclosed_sub : IsClosed {m : V | (m : M) ∈ Φ₁ '' ball z ρ} := by
      have heq : {m : V | (m : M) ∈ Φ₁ '' ball z ρ} =
          (fun m : V => zc (Y m.1) - h₁ (π (Y m.1))) ⁻¹' {0} := by
        ext ⟨m, hm⟩
        change m ∈ Φ₁ '' ball z ρ ↔ zc (Y m) - h₁ (π (Y m)) = 0
        rw [sub_eq_zero, hG_iff m hm]
      rw [heq]
      exact isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.mp hcont_diff)
    have : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp hV_conn
    have hclopen := isClopen_iff.mp ⟨hclosed_sub, hopen_sub⟩
    have h1_mem : (⟨Φ₁ z, h1V⟩ : V) ∈ {m : V | (m : M) ∈ Φ₁ '' ball z ρ} :=
      ⟨z, mem_ball_self hρ_pos, rfl⟩
    have huniv : {m : V | (m : M) ∈ Φ₁ '' ball z ρ} = univ := by
      rcases hclopen with hempty | huniv
      · exfalso; rw [hempty] at h1_mem; exact h1_mem
      · exact huniv
    intro h2V
    have h2_mem : (⟨Φ₂ z, h2V⟩ : V) ∈ {m : V | (m : M) ∈ Φ₁ '' ball z ρ} := by
      rw [huniv]; trivial
    have h2_eq : zc (Y (Φ₂ z)) = h₁ (π (Y (Φ₂ z))) := (hG_iff (Φ₂ z) h2V).mp h2_mem
    have hπ2 : π (Y (Φ₂ z)) = z := by
      dsimp only [π]; rw [hgr₂z]
      apply Complex.ext <;> simp [spatialGraphProjection]
    have hzc2 : zc (Y (Φ₂ z)) = h₂ z := by dsimp only [zc]; rw [hgr₂z]; rfl
    rw [hπ2, hzc2] at h2_eq
    linarith
  · change Φ₂ z ∉ connectedComponentIn (X ⁻¹' ball c R) (Φ₁ z)
    simp [connectedComponentIn, h1_in]

private lemma clm_apply_tendsto_9g {l : Filter ℕ}
    {A : ℕ → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)} {A₀ : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)}
    {v : ℕ → Fin 3 → ℝ} {v₀ : Fin 3 → ℝ}
    (hA : Tendsto A l (𝓝 A₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun n => A n (v n)) l (𝓝 (A₀ v₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hA_dist : ∀ᶠ n in l, ‖A n - A₀‖ < ε / (2 * (‖v₀‖ + 2)) := by
    have h1 := Metric.tendsto_nhds.mp hA (ε / (2 * (‖v₀‖ + 2))) (by positivity)
    exact h1.mono fun n hn => by simpa [dist_eq_norm] using hn
  have hv_dist : ∀ᶠ n in l, ‖v n - v₀‖ < min 1 (ε / (2 * (‖A₀‖ + 1))) := by
    have h1 := Metric.tendsto_nhds.mp hv (min 1 (ε / (2 * (‖A₀‖ + 1)))) (lt_min one_pos (by positivity))
    exact h1.mono fun n hn => by simpa [dist_eq_norm] using hn
  filter_upwards [hA_dist, hv_dist] with n hAn hvn
  rw [dist_eq_norm]
  have hsplit : A n (v n) - A₀ v₀ = (A n - A₀) (v n) + A₀ (v n - v₀) := by
    simp [map_sub, sub_add_sub_cancel]
  have hvn_bdd : ‖v n‖ ≤ ‖v₀‖ + 1 := by
    have htri := norm_sub_le (v n) v₀
    have hlt1 : ‖v n - v₀‖ < 1 := lt_of_lt_of_le hvn (min_le_left _ _)
    linarith [norm_sub_norm_le (v n) v₀]
  have h1 : ‖(A n - A₀) (v n)‖ < ε / 2 := by
    calc ‖(A n - A₀) (v n)‖ ≤ ‖A n - A₀‖ * ‖v n‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖A n - A₀‖ * (‖v₀‖ + 1) := mul_le_mul_of_nonneg_left hvn_bdd (norm_nonneg _)
      _ < (ε / (2 * (‖v₀‖ + 2))) * (‖v₀‖ + 2) := by
          have hpos : 0 < ‖v₀‖ + 2 := by positivity
          calc ‖A n - A₀‖ * (‖v₀‖ + 1) ≤ ‖A n - A₀‖ * (‖v₀‖ + 2) :=
                mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
            _ < (ε / (2 * (‖v₀‖ + 2))) * (‖v₀‖ + 2) := mul_lt_mul_of_pos_right hAn hpos
      _ = ε / 2 := by field_simp [(by positivity : (‖v₀‖ + 2) ≠ 0)]
  have h2 : ‖A₀ (v n - v₀)‖ < ε / 2 := by
    have hlt2 : ‖v n - v₀‖ < ε / (2 * (‖A₀‖ + 1)) := lt_of_lt_of_le hvn (min_le_right _ _)
    calc ‖A₀ (v n - v₀)‖ ≤ ‖A₀‖ * ‖v n - v₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖A₀‖ + 1) * ‖v n - v₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖A₀‖ + 1) * (ε / (2 * (‖A₀‖ + 1))) := mul_lt_mul_of_pos_left hlt2 (by positivity)
      _ = ε / 2 := by field_simp [(by positivity : (‖A₀‖ + 1) ≠ 0)]
  rw [hsplit]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-! ### Part 2: Main Theorem — Conical Regularity Wedge Around Every `x₀ ∈ S \ {0}` -/

set_option maxHeartbeats 1200000 in
/-- **Conical Regularity Wedge Around Every Nonzero Singular Blowdown Point `x₀ ∈ S \ {0}`**:
returns the smooth extended minimal disk `D(x₀) = {x₀ + T_lim⁻¹(z, u_ext z) | ‖z‖ < r₀}`
(`D(x₀) \ {x₀} ⊆ A.leaf y₀`, every point of `A.leaf y₀` having `HasDoubleNormalSheets`),
together with universal constants `α_cone > 0`, `C_cone > 0` such that for every
`z ∈ ball 0 r₀ \ {0}` and `y_z := x₀ + T_lim⁻¹(z, u_ext z)`:
1. `ball y_z (α_cone * ‖z‖)` is **completely disjoint from `S`**, and
2. along the blowdown ultrafilter `l`, every dilated surface point in `ball y_z (α_cone * ‖z‖)`
   satisfies `surfaceCurvatureScale (fun w => a n • s.position w) q ≤ C_cone / ‖z‖`! -/
theorem paper_uniform_singular_conical_wedges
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
    : ∃ (c α_cone C_cone : ℝ), 0<c ∧ 0<α_cone ∧ 0<C_cone ∧ ∀ {x₀:E3},x₀∈S → x₀≠0 →
    ∃ (r₀ : ℝ) (T_lim : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (u_ext : ℂ → ℝ) (y₀ : E3),
      0 < r₀ ∧ c*‖x₀‖≤r₀ ∧ r₀ ≤ ‖x₀‖ / 32 ∧
      (∀ u v, T_lim u ⬝ᵥ T_lim v = u ⬝ᵥ v) ∧
      u_ext 0 = 0 ∧
      (∀ w ∈ ball (0 : ℂ) r₀, ContDiffAt ℝ ∞ u_ext w ∧ MinimalGraphEquation u_ext w) ∧
      (∀ w ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)}, |u_ext w| ≤ 4 * ‖w‖ ∧ ‖fderiv ℝ u_ext w‖ ≤ 1 / 100) ∧
      y₀ ∈ L \ S ∧
      (∀ w ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)},
        x₀ + coordinateToEuclidean (T_lim.symm ![w.re, w.im, u_ext w]) ∈ A.leaf y₀) ∧
      (∀ y ∈ A.leaf y₀, HasDoubleNormalSheets s N a l S L y) ∧
      (∀ z ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)},
        let y_z : E3 := x₀ + coordinateToEuclidean (T_lim.symm ![z.re, z.im, u_ext z])
        (∀ y ∈ ball y_z (α_cone * ‖z‖), y ∉ S) ∧
        (∀ᶠ n in (l : Filter ℕ), ∀ q : s.carrier,
          a n • coordinateToEuclidean (s.position q) ∈ ball y_z (α_cone * ‖z‖) →
            surfaceCurvatureScale (fun w => a n • s.position w) q ≤ C_cone / ‖z‖)) := by
  classical
  -- Unconditional CM IV Corollary 0.4 (`TwoNearSheetsCurvatureEstimate`)
  obtain ⟨k, A_cm, hk_pos, hk_le, hA_gt1, hcm2⟩ := paper_unconditional_two_near_sheets_estimate
  have hA_pos : 0 < A_cm := lt_trans zero_lt_one hA_gt1
  let α_cone : ℝ := k / (32 * A_cm)
  let C_cone : ℝ := 32 * A_cm
  obtain ⟨c,cp,disks⟩ := paper_uniform_singular_smooth_extended_disks cm s a shrinks hfiner A blowup regular hits outside
  refine ⟨c,α_cone,C_cone,cp,by positivity,by positivity,?_⟩
  intro x₀ hx₀_S hx₀_ne
  obtain ⟨r₀, T_lim, u_ext, y₀, T_n, p_n, hr₀_pos, scaleLower, hr₀_x₀, hT_lim_orth, hT_orth_all,
      hT_norm_lim, hp_lim, hu_ext0, hu_ext_sm, hu_ext_bdd, hy₀_reg, hall_leaf, hsheets⟩ := disks hx₀_S hx₀_ne
  have hdouble_all : ∀ y ∈ A.leaf y₀, HasDoubleNormalSheets s N a l S L y := by
    let w_half : ℂ := ((r₀ / 2 : ℝ) : ℂ)
    have hw_half_ne : w_half ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hw_half_in : w_half ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)} := by
      refine ⟨?_, hw_half_ne⟩
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    let y₁ : E3 := x₀ + coordinateToEuclidean (T_lim.symm ![w_half.re, w_half.im, u_ext w_half])
    have hy₁_leaf : y₁ ∈ A.leaf y₀ := hall_leaf w_half hw_half_in
    have hy₁_reg : y₁ ∈ L \ S := A.leaf_subset_regular hy₀_reg hy₁_leaf
    obtain ⟨Φ₁, Φ₂, h₁, h₂, hsh, hunif⟩ := hsheets w_half hw_half_in
    have hdouble₁ : HasDoubleNormalSheets s N a l S L y₁ :=
      hasDoubleNormalSheets_of_two_ordered_sheets hN_cont hN_unit hN_perp A hfiner
        regular hits outside hT_lim_orth hT_orth_all hT_norm_lim hp_lim hw_half_ne hy₁_reg hsh hunif
    have hrel_iff : ∀ u v, A.leafRel u v →
        (HasDoubleNormalSheets s N a l S L u ↔ HasDoubleNormalSheets s N a l S L v) := by
      intro u v huv
      induction huv with
      | rel u v hst =>
          exact double_normal_sheets_iff_of_directStep hN_cont hN_unit hN_perp
            A hfiner regular hits outside hst
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    have hdouble₀ : HasDoubleNormalSheets s N a l S L y₀ := (hrel_iff y₀ y₁ hy₁_leaf).mpr hdouble₁
    exact fun y hy => (hrel_iff y₀ y hy).mp hdouble₀
  -- Dilated transverse disk cuts helper
  obtain ⟨B_cut, hB_cut_pos, hcuts_ioo⟩ := paper_dilated_transverseDiskCutAt_Ioo_9g s
  have hT_symm_lim := orth_equiv_symm_tendsto_9g hT_orth_all hT_lim_orth hT_norm_lim
  refine ⟨r₀, T_lim, u_ext, y₀, hr₀_pos, scaleLower, hr₀_x₀,
    hT_lim_orth, hu_ext0, hu_ext_sm, hu_ext_bdd, hy₀_reg, hall_leaf, hdouble_all, ?_⟩
  intro z hz
  dsimp only
  let y_z : E3 := x₀ + coordinateToEuclidean (T_lim.symm ![z.re, z.im, u_ext z])
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz.2
  have hz_lt : ‖z‖ < r₀ := mem_ball_zero_iff.mp hz.1
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
  let r : ℝ := ‖z‖ / (32 * A_cm)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hkr_eq : k * r = α_cone * ‖z‖ := by dsimp [r, α_cone]; ring
  have hrinv_eq : r⁻¹ = C_cone / ‖z‖ := by
    dsimp [r, C_cone]; field_simp [hz_pos.ne', hA_pos.ne']
  -- Lower bound `‖y_z‖ ≥ (27 / 32) * ‖x₀‖`
  have hyz_dist_x₀ : dist y_z x₀ ≤ 5 * ‖z‖ := by
    rw [dist_eq_norm, show y_z - x₀ = coordinateToEuclidean (T_lim.symm ![z.re, z.im, u_ext z]) by
      dsimp [y_z]; abel]
    rw [orth_equiv_symm_norm_eq_9g T_lim hT_lim_orth]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [← real_inner_self_eq_norm_sq, inner_eq_dot]
    simp only [dotProduct, Fin.sum_univ_three]
    change z.re * z.re + z.im * z.im + u_ext z * u_ext z ≤ (5 * ‖z‖) ^ 2
    have hu_sq : u_ext z * u_ext z ≤ (4 * ‖z‖) ^ 2 := by
      rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu_ext_bdd z hz).1 2
    have hre_im : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [sq_nonneg ‖z‖]
  have hyz_norm_ge : 27 / 32 * ‖x₀‖ ≤ ‖y_z‖ := by
    have htri := norm_sub_norm_le x₀ y_z
    rw [norm_sub_rev, ← dist_eq_norm] at htri
    linarith [hyz_dist_x₀, hz_lt, hr₀_x₀]
  -- Extract the two smooth ordered sheets on `ball z (‖z‖ / 3)`
  obtain ⟨Φ₁, Φ₂, h₁, h₂, hev_sh, hunif⟩ := hsheets z hz
  -- Convergence of `a n • X (Φ₁ n z)` and `a n • X (Φ₂ n z)` to `y_z` along `l`
  have hh1_lim : Tendsto (fun n => h₁ n z) (l : Filter ℕ) (𝓝 (u_ext z)) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [hunif δ hδ] with n hn
    rw [Real.dist_eq]; exact (hn z (mem_closedBall_self (by positivity))).1
  have hh2_lim : Tendsto (fun n => h₂ n z) (l : Filter ℕ) (𝓝 (u_ext z)) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [hunif δ hδ] with n hn
    rw [Real.dist_eq]; exact (hn z (mem_closedBall_self (by positivity))).2
  have hΦ_lim (Φ : ℕ → ℂ → s.carrier) (h : ℕ → ℂ → ℝ)
      (hgr : ∀ᶠ n in (l : Filter ℕ),
        T_n n (a n • s.position (Φ n z) - a n • s.position (p_n n)) = ![z.re, z.im, h n z])
      (hh_lim : Tendsto (fun n => h n z) (l : Filter ℕ) (𝓝 (u_ext z))) :
      Tendsto (fun n => a n • coordinateToEuclidean (s.position (Φ n z))) (l : Filter ℕ) (𝓝 y_z) := by
    have hvec_lim : Tendsto (fun n => (![z.re, z.im, h n z] : Fin 3 → ℝ))
        (l : Filter ℕ) (𝓝 ![z.re, z.im, u_ext z]) := by
      rw [tendsto_pi_nhds]; intro j; fin_cases j
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · exact hh_lim
    have hshift_lim : Tendsto (fun n => a n • coordinateToEuclidean (s.position (p_n n)) +
        coordinateToEuclidean ((T_n n).symm ![z.re, z.im, h n z]))
        (l : Filter ℕ) (𝓝 y_z) :=
      hp_lim.add (coordinateToEuclidean.continuous.continuousAt.tendsto.comp
        (clm_apply_tendsto_9g hT_symm_lim hvec_lim))
    refine hshift_lim.congr' (hgr.mono fun n hgn => ?_)
    have h1 := congrArg (T_n n).symm hgn
    rw [(T_n n).symm_apply_apply] at h1
    have h2 : a n • s.position (p_n n) + (T_n n).symm ![z.re, z.im, h n z] =
        a n • s.position (Φ n z) := by
      rw [← h1]; abel
    have h3 := congrArg coordinateToEuclidean h2
    simpa [map_add, map_smul] using h3
  have hev_sh_l : ∀ᶠ n in (l : Filter ℕ),
      ContinuousOn (Φ₁ n) (ball z (‖z‖ / 3)) ∧
      ContinuousOn (Φ₂ n) (ball z (‖z‖ / 3)) ∧
      ∀ w ∈ ball z (‖z‖ / 3),
        ContDiffAt ℝ ∞ (h₁ n) w ∧ ContDiffAt ℝ ∞ (h₂ n) w ∧
        h₁ n w < h₂ n w ∧
        T_n n (a n • s.position (Φ₁ n w) - a n • s.position (p_n n)) = ![w.re, w.im, h₁ n w] ∧
        T_n n (a n • s.position (Φ₂ n w) - a n • s.position (p_n n)) = ![w.re, w.im, h₂ n w] :=
    hfiner hev_sh
  have hΦ₁_lim := hΦ_lim Φ₁ h₁
    (hev_sh_l.mono fun n hn => (hn.2.2 z (mem_ball_self (by positivity))).2.2.2.1) hh1_lim
  have hΦ₂_lim := hΦ_lim Φ₂ h₂
    (hev_sh_l.mono fun n hn => (hn.2.2 z (mem_ball_self (by positivity))).2.2.2.2) hh2_lim
  -- Convergence of the projected center `w_z_n → z` along `l`
  have hwz_lim : Tendsto (fun n => spatialGraphProjection 0 1
      (T_n n (y_z.ofLp - a n • s.position (p_n n)))) (l : Filter ℕ) (𝓝 z) := by
    have hpos_lim : Tendsto (fun n => a n • s.position (p_n n)) (l : Filter ℕ) (𝓝 x₀.ofLp) := by
      have h1 : Tendsto (fun n => surfaceCartesianEquiv (a n • coordinateToEuclidean (s.position (p_n n))))
          (l : Filter ℕ) (𝓝 (surfaceCartesianEquiv x₀)) :=
        surfaceCartesianEquiv.continuous.continuousAt.tendsto.comp hp_lim
      refine h1.congr fun n => ?_
      change (a n • coordinateToEuclidean (s.position (p_n n))).ofLp = a n • s.position (p_n n)
      ext j; rfl
    have hdiff_lim : Tendsto (fun n => y_z.ofLp - a n • s.position (p_n n)) (l : Filter ℕ)
        (𝓝 (y_z.ofLp - x₀.ofLp)) :=
      tendsto_const_nhds.sub hpos_lim
    have hT_app := clm_apply_tendsto_9g hT_norm_lim hdiff_lim
    have hval : T_lim.toContinuousLinearMap (y_z.ofLp - x₀.ofLp) = ![z.re, z.im, u_ext z] := by
      change T_lim (y_z.ofLp - x₀.ofLp) = _
      have : y_z.ofLp - x₀.ofLp = T_lim.symm ![z.re, z.im, u_ext z] := by dsimp [y_z]; abel
      rw [this, T_lim.apply_symm_apply]
    have hproj_val : spatialGraphProjection 0 1 ![z.re, z.im, u_ext z] = z := by
      apply Complex.ext <;> simp [spatialGraphProjection]
    have hcomp := (spatialGraphProjection 0 1).continuous.continuousAt.tendsto.comp hT_app
    rw [hval, hproj_val] at hcomp
    exact hcomp
  -- Prove the quantitative curvature bound along `l` on `ball y_z (α_cone * ‖z‖)`!
  have hcurv_l : ∀ᶠ n in (l : Filter ℕ), ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ ball y_z (α_cone * ‖z‖) →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ C_cone / ‖z‖ := by
    have ha_zero : Tendsto (fun n => a n * B_cut) atTop (𝓝 0) := by
      simpa [zero_mul] using shrinks.mul_const B_cut
    have ha_at : ∀ᶠ n in atTop, a n * B_cut < ‖x₀‖ / 4 :=
      ha_zero.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ‖x₀‖ / 4))
    have ha_small : ∀ᶠ n in (l : Filter ℕ), a n * B_cut < ‖x₀‖ / 4 := hfiner ha_at
    have hΦ₁_in : ∀ᶠ n in (l : Filter ℕ), a n • coordinateToEuclidean (s.position (Φ₁ n z)) ∈ ball y_z (k * r) :=
      hΦ₁_lim.eventually (ball_mem_nhds y_z (by positivity))
    have hΦ₂_in : ∀ᶠ n in (l : Filter ℕ), a n • coordinateToEuclidean (s.position (Φ₂ n z)) ∈ ball y_z (k * r) :=
      hΦ₂_lim.eventually (ball_mem_nhds y_z (by positivity))
    have hwz_near : ∀ᶠ n in (l : Filter ℕ),
        dist (spatialGraphProjection 0 1 (T_n n (y_z.ofLp - a n • s.position (p_n n)))) z < ‖z‖ / 16 :=
      hwz_lim.eventually (ball_mem_nhds z (by positivity))
    filter_upwards [hfiner hev_sh, ha_small, hΦ₁_in, hΦ₂_in, hwz_near] with
      n hsh hB_n h1_ball h2_ball hwz_n q hq_ball
    let Y_n : s.carrier → Fin 3 → ℝ := fun w => a n • s.position w
    let X_n : s.carrier → E3 := coordinateToEuclidean ∘ Y_n
    have hX_n_eq : ∀ w : s.carrier, X_n w = a n • coordinateToEuclidean (s.position w) := fun w =>
      map_smul coordinateToEuclidean (a n) (s.position w)
    have hfar_R : a n * B_cut + 2 * A_cm * r ≤ ‖y_z‖ := by
      have h2Ar : 2 * A_cm * r = ‖z‖ / 16 := by dsimp [r]; field_simp [hA_pos.ne']; ring
      linarith [hB_n, hyz_norm_ge, hz_lt, hr₀_x₀]
    obtain ⟨R, hR_in, hcutR⟩ := hcuts_ioo (a n) (A.positive n) (A_cm * r) (2 * A_cm * r)
      (by positivity) (by linarith [mul_pos hA_pos hr_pos]) y_z hfar_R
    have hR_lt : R < ‖z‖ / 16 := by
      have h2Ar : 2 * A_cm * r = ‖z‖ / 16 := by dsimp [r]; field_simp [hA_pos.ne']; ring
      linarith [hR_in.2]
    let _ : T2Space s.carrier := s.closedEmbedding.isEmbedding.t2Space
    let _ := punctured_torus_is_path_connected s.modelTorus
    let _ : PathConnectedSpace s.carrier := s.topologicalType.symm.pathConnectedSpace
    have hemb_n : IsClosedEmbedding Y_n :=
      (Homeomorph.smulOfNeZero (a n) (A.positive n).ne').isClosedEmbedding.comp s.closedEmbedding
    have hreg_n : ∀ w, RegularImmersionChart Y_n (chartAt ℂ w) := fun w => by
      simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts w) (A.positive n) 0
    have hmin_n : ∀ w, coordinateMeanCurvature (Y_n ∘ (chartAt ℂ w).symm) ((chartAt ℂ w) w) = 0 := fun w => by
      simpa only [Y_n, Function.comp_def, sub_zero] using
        coordinate_minimal_dilation_translation (A.positive n).ne' 0 (s.minimal w)
    -- `Φ₁ n z` and `Φ₂ n z` lie in DISJOINT connected components of `X_n ⁻¹' ball y_z R`!
    have hdisj_comp : Φ₂ n z ∉ connectedComponentIn (X_n ⁻¹' ball y_z R) (Φ₁ n z) := by
      refine two_ordered_graphs_disjoint_components_9g hemb_n hreg_n (T_n n) (Y_n (p_n n))
        (by positivity : 0 < ‖z‖ / 3) hsh.1
        (fun w hw => (hsh.2.2 w hw).1)
        (hsh.2.2 z (mem_ball_self (by positivity))).2.2.1
        (fun w hw => (hsh.2.2 w hw).2.2.2.1)
        (hsh.2.2 z (mem_ball_self (by positivity))).2.2.2.2
        fun m hm => ?_
      rw [mem_ball]
      have hpr := orth_equiv_proj_dist_le_9g (T_n n) (hT_orth_all n) (Y_n m - Y_n (p_n n)) (y_z.ofLp - Y_n (p_n n))
      have hdist_sub : dist (coordinateToEuclidean (Y_n m - Y_n (p_n n)))
          (coordinateToEuclidean (y_z.ofLp - Y_n (p_n n))) = dist (coordinateToEuclidean (Y_n m)) y_z := by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub]
        congr 1; ext j; simp
      rw [hdist_sub] at hpr
      linarith [dist_triangle (spatialGraphProjection 0 1 (T_n n (Y_n m - Y_n (p_n n))))
        (spatialGraphProjection 0 1 (T_n n (y_z.ofLp - Y_n (p_n n)))) z, hpr, hm, hR_lt, hwz_n]
    have hsubcuts : ∀ d ∈ ball y_z r, ∃ ρ ∈ Ioo (2 * r) (3 * r), TransverseDiskCutAt Y_n d ρ := by
      intro d hd
      apply hcuts_ioo (a n) (A.positive n) (2 * r) (3 * r) (by positivity) (by linarith) d
      have htri : ‖y_z‖ ≤ ‖d‖ + dist d y_z := by
        have := dist_triangle y_z d 0; simpa [dist_comm y_z d, add_comm] using this
      have hr_le_z : r ≤ ‖z‖ / 32 := by
        dsimp [r]; exact div_le_div_of_nonneg_left hz_pos.le (by norm_num) (by linarith)
      linarith [mem_ball.mp hd, hB_n, hyz_norm_ge, hz_lt, hr₀_x₀, hr_le_z]
    have hq_in_kr : X_n q ∈ ball y_z (k * r) := by
      rw [hX_n_eq, hkr_eq]; exact hq_ball
    rw [← hrinv_eq]
    by_cases hsame : Φ₁ n z ∈ connectedComponentIn (X_n ⁻¹' ball y_z R) q
    · have hcomp_eq : connectedComponentIn (X_n ⁻¹' ball y_z R) q =
          connectedComponentIn (X_n ⁻¹' ball y_z R) (Φ₁ n z) := connectedComponentIn_eq hsame
      have h2_not : Φ₂ n z ∉ connectedComponentIn (X_n ⁻¹' ball y_z R) q := by
        rw [hcomp_eq]; exact hdisj_comp
      exact hcm2 hemb_n hreg_n hmin_n hr_pos hR_in.1 hcutR hq_in_kr
        (by change X_n (Φ₂ n z) ∈ ball y_z (k * r); rw [hX_n_eq]; exact h2_ball)
        h2_not (fun m _ => PathConnectedSpace.joined (Φ₂ n z) m) hsubcuts
    · exact hcm2 hemb_n hreg_n hmin_n hr_pos hR_in.1 hcutR hq_in_kr
        (by change X_n (Φ₁ n z) ∈ ball y_z (k * r); rw [hX_n_eq]; exact h1_ball)
        hsame (fun m _ => PathConnectedSpace.joined (Φ₁ n z) m) hsubcuts
  refine ⟨fun y hy hyS => ?_, hcurv_l⟩
  have hbl : ∀ᶠ n in (l : Filter ℕ),
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ ball y_z (α_cone * ‖z‖) ∧
        C_cone / ‖z‖ < surfaceCurvatureScale (fun q => a n • s.position q) p :=
    hfiner (blowup y hyS (ball y_z (α_cone * ‖z‖)) (isOpen_ball.mem_nhds hy) (C_cone / ‖z‖))
  obtain ⟨n, ⟨q, hq_in, hq_hi⟩, hq_le⟩ := (hbl.and hcurv_l).exists
  exact hq_hi.not_ge (hq_le q hq_in)

/-- The conical wedge around an individual singular center. -/
theorem paper_singular_blowdown_conical_wedge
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
    {x₀ : E3} (hx₀_S : x₀ ∈ S) (hx₀_ne : x₀ ≠ 0) :
    ∃ (r₀ : ℝ) (T_lim : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (u_ext : ℂ → ℝ) (y₀ : E3)
      (α_cone C_cone : ℝ),
      0 < r₀ ∧ r₀ ≤ ‖x₀‖ / 32 ∧ 0 < α_cone ∧ 0 < C_cone ∧
      (∀ u v, T_lim u ⬝ᵥ T_lim v = u ⬝ᵥ v) ∧
      u_ext 0 = 0 ∧
      (∀ w ∈ ball (0 : ℂ) r₀, ContDiffAt ℝ ∞ u_ext w ∧ MinimalGraphEquation u_ext w) ∧
      (∀ w ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)}, |u_ext w| ≤ 4 * ‖w‖ ∧ ‖fderiv ℝ u_ext w‖ ≤ 1 / 100) ∧
      y₀ ∈ L \ S ∧
      (∀ w ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)},
        x₀ + coordinateToEuclidean (T_lim.symm ![w.re, w.im, u_ext w]) ∈ A.leaf y₀) ∧
      (∀ y ∈ A.leaf y₀, HasDoubleNormalSheets s N a l S L y) ∧
      (∀ z ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)},
        let y_z : E3 := x₀ + coordinateToEuclidean (T_lim.symm ![z.re, z.im, u_ext z])
        (∀ y ∈ ball y_z (α_cone * ‖z‖), y ∉ S) ∧
        (∀ᶠ n in (l : Filter ℕ), ∀ q : s.carrier,
          a n • coordinateToEuclidean (s.position q) ∈ ball y_z (α_cone * ‖z‖) →
            surfaceCurvatureScale (fun w => a n • s.position w) q ≤ C_cone / ‖z‖)) := by
  obtain ⟨_,α,C,_,ap,cp,points⟩ := paper_uniform_singular_conical_wedges cm s hN_cont hN_unit hN_perp
    a shrinks hfiner A blowup regular hits outside
  obtain ⟨r,T,u,y,rp,_,upper,data⟩ := points hx₀_S hx₀_ne
  exact ⟨r,T,u,y,α,C,rp,upper,ap,cp,data⟩

/-- Direct geometric corollary: around every `x₀ ∈ S \ {0}`, the singular set `S` avoids the
open normal conical wedge `{x₀ + T_lim⁻¹(z, u_ext z + t) | 0 < ‖z‖ < r₀, |t| < α_cone * ‖z‖}`! -/
theorem singular_set_avoids_conical_wedge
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
    {x₀ : E3} (hx₀_S : x₀ ∈ S) (hx₀_ne : x₀ ≠ 0) :
    ∃ (r₀ : ℝ) (T_lim : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (u_ext : ℂ → ℝ) (y₀ : E3) (α_cone : ℝ),
      0 < r₀ ∧ r₀ ≤ ‖x₀‖ / 32 ∧ 0 < α_cone ∧
      (∀ u v, T_lim u ⬝ᵥ T_lim v = u ⬝ᵥ v) ∧
      u_ext 0 = 0 ∧
      (∀ w ∈ ball (0 : ℂ) r₀, ContDiffAt ℝ ∞ u_ext w ∧ MinimalGraphEquation u_ext w) ∧
      y₀ ∈ L \ S ∧
      (∀ w ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)},
        x₀ + coordinateToEuclidean (T_lim.symm ![w.re, w.im, u_ext w]) ∈ A.leaf y₀) ∧
      (∀ y ∈ A.leaf y₀, HasDoubleNormalSheets s N a l S L y) ∧
      (∀ z ∈ ball (0 : ℂ) r₀ \ {(0 : ℂ)}, ∀ t : ℝ, |t| < α_cone * ‖z‖ →
        x₀ + coordinateToEuclidean (T_lim.symm ![z.re, z.im, u_ext z + t]) ∉ S) := by
  obtain ⟨r₀, T_lim, u_ext, y₀, α_cone, C_cone, hr₀_pos, hr₀_x₀, hα_pos, _, hT_orth,
      hu0, hu_sm, _, hy₀_reg, hall_leaf, hdouble_all, hwedge⟩ :=
    paper_singular_blowdown_conical_wedge cm s hN_cont hN_unit hN_perp a shrinks hfiner A
      blowup regular hits outside hx₀_S hx₀_ne
  refine ⟨r₀, T_lim, u_ext, y₀, α_cone, hr₀_pos, hr₀_x₀, hα_pos, hT_orth, hu0, hu_sm,
    hy₀_reg, hall_leaf, hdouble_all, fun z hz t ht => ?_⟩
  apply (hwedge z hz).1
  rw [mem_ball, dist_eq_norm]
  have hsub : (x₀ + coordinateToEuclidean (T_lim.symm ![z.re, z.im, u_ext z + t])) -
      (x₀ + coordinateToEuclidean (T_lim.symm ![z.re, z.im, u_ext z])) =
      coordinateToEuclidean (T_lim.symm ![0, 0, t]) := by
    rw [add_sub_add_left_eq_sub, ← map_sub, ← map_sub]
    congr 2; ext j; fin_cases j <;> simp
  rw [hsub, orth_equiv_symm_norm_eq_9g T_lim hT_orth]
  have hnorm_t : ‖coordinateToEuclidean ![0, 0, t]‖ = |t| := by
    apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, inner_eq_dot, sq_abs]
    simp only [dotProduct, Fin.sum_univ_three]
    change (0 : ℝ) * 0 + 0 * 0 + t * t = t ^ 2
    ring
  rw [hnorm_t]; exact ht

end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.paper_uniform_singular_conical_wedges
