import TwoAxisHelicoid.CM1PropI016NBA
import TwoAxisHelicoid.MinimalSurfaceGenericRadii

/-!
# Node H2 (Slab-NBA): Non-Circular `(NBA)` Discharge for `CM1ThmIII24` via `CM1PropI016Slab`

Discharges the between-sheets nodal-avoidance hypothesis `hNBA_between` on the large generic
sub-disk `U_S` of `CM1ThmIII24` using ONLY the thin-slab specialization `CM1PropI016Slab` (zero
circularity with `CM1TheoremIII24Statement`):

1. `cm1_thmIII24_slab_local_horiz_graph`: given a local thin-slab disk family `U_q ⊆ U_S` at
   radius `R_slab` around every between-sheets point `q ∈ U_S ∩ otherHalfBandSpace` and the
   thin-slab graph theorem `hSlab`, establishes `OtherHalfLocalHorizGraph Y_sh U_S ...` AND
   non-vertical unit normal `N_V q 2 ≠ 0` on `U_S ∩ otherHalfBandSpace`.
2. `cm1_thmIII24_local_slab_disks`: applies `thin_slab_transverse_subball_closed_disk_generic`
   on `((11/10) r₀, (12/10) r₀)` to produce a single generic radius `R_slab` whose component
   `U_q := connectedComponentIn (U_S ∩ X_sh⁻¹(ball 0 R_slab)) q` is a closed minimal disk confined
   strictly between `u₁` and `u₂` (`|Y_sh m 2| ≤ 14 * d₂ * r₀`) for EVERY `q ∈ U_S` lying strictly
   between `u₁` and `u₂` inside `ball 0 R_slab`.
3. `cm1_thmIII24_nba_of_slab`: combines (1), (2), `cm1_nodal_avoids_between_sheets_caseA`, and
   `cm1_nodal_avoids_between_sheets_caseB` to discharge `hNBA_between` on `U_S`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Filter Metric Topology InnerProductSpace Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Local horizontal graph + non-vertical normal on `U_S` from thin-slab disks `U_q` -/

private lemma cm1_thmIII24_ball_3_5_arg_bound {y₀ w : ℂ} (hy₀ : y₀ ≠ 0)
    (hw : ‖w - y₀‖ < (3 / 5 : ℝ) * ‖y₀‖) :
    w / y₀ ∈ slitPlane ∧ |Complex.arg (w / y₀)| < 1 ∧
      (2 / 5 : ℝ) * ‖y₀‖ < ‖w‖ ∧ ‖w‖ < (8 / 5 : ℝ) * ‖y₀‖ := by
  have hy_pos : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀
  set ζ : ℂ := w / y₀
  have hζ_dist : ‖ζ - 1‖ < 3 / 5 := by
    have hsub : ζ - 1 = (w - y₀) / y₀ := by dsimp [ζ]; field_simp [hy₀]
    rw [hsub, norm_div, div_lt_iff₀ hy_pos]; exact hw
  have hslit : ζ ∈ slitPlane := by
    have h1 : 1 + (ζ - 1) ∈ slitPlane := mem_slitPlane_of_norm_lt_one (by linarith only [hζ_dist])
    simpa using h1
  have hre_pos : 0 < ζ.re := by
    have h1 : |ζ.re - 1| ≤ ‖ζ - 1‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (ζ - 1)
    linarith only [(abs_le.mp h1).1, hζ_dist]
  have hζ_ne : ζ ≠ 0 := slitPlane_ne_zero hslit
  have hsin_sq : Real.sin (Complex.arg ζ) ^ 2 < (3 / 5 : ℝ) ^ 2 := by
    rw [Complex.sin_arg, div_pow]
    have hnorm_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ_ne
    rw [div_lt_iff₀ (sq_pos_of_pos hnorm_pos)]
    have hnorm_sq : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hdist_sq : (ζ.re - 1) ^ 2 + ζ.im ^ 2 < (3 / 5 : ℝ) ^ 2 := by
      have h1 : ‖ζ - 1‖ ^ 2 = (ζ.re - 1) ^ 2 + ζ.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
      rw [← h1]; nlinarith only [hζ_dist, norm_nonneg (ζ - 1)]
    have hid : (ζ.re ^ 2 + ζ.im ^ 2) * ((ζ.re - 1) ^ 2 + ζ.im ^ 2) - ζ.im ^ 2 =
        (ζ.re ^ 2 + ζ.im ^ 2 - ζ.re) ^ 2 := by ring
    have hle : ζ.im ^ 2 ≤ ‖ζ‖ ^ 2 * ((ζ.re - 1) ^ 2 + ζ.im ^ 2) := by
      rw [hnorm_sq]; nlinarith only [hid, sq_nonneg (ζ.re ^ 2 + ζ.im ^ 2 - ζ.re)]
    nlinarith only [hle, hdist_sq, sq_pos_of_pos hnorm_pos]
  have harg_lt : |Complex.arg ζ| < 1 := by
    have hsin_abs : |Real.sin (Complex.arg ζ)| < 3 / 5 := by
      nlinarith only [hsin_sq, sq_abs (Real.sin (Complex.arg ζ)), abs_nonneg (Real.sin (Complex.arg ζ))]
    have hpi2 : |Complex.arg ζ| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)
    have hsin_eq : Real.sin |Complex.arg ζ| = |Real.sin (Complex.arg ζ)| := by
      rcases le_total 0 (Complex.arg ζ) with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith only [(abs_lt.mp hpi2).2, Real.pi_pos]))]
      · rw [abs_of_nonpos h0, Real.sin_neg, abs_of_nonpos (by
          have := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h0)
            (by linarith only [(abs_lt.mp hpi2).1, Real.pi_pos])
          rw [Real.sin_neg] at this; linarith only [this])]
    by_contra hge; push Not at hge
    have hsin1_gt : (3 / 5 : ℝ) < Real.sin 1 := by
      have := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1); linarith only [this]
    have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [Real.pi_pos]) hpi2.le hge
    linarith only [hsin_eq, hsin_abs, hsin1_gt, hmono]
  have hw_lo : (2 / 5 : ℝ) * ‖y₀‖ < ‖w‖ := by
    have htri := norm_sub_norm_le y₀ w; rw [norm_sub_rev] at htri; linarith only [htri, hw]
  have hw_hi : ‖w‖ < (8 / 5 : ℝ) * ‖y₀‖ := by
    have htri : ‖w‖ ≤ ‖w - y₀‖ + ‖y₀‖ := by simpa using norm_add_le (w - y₀) y₀
    linarith only [htri, hw]
  exact ⟨hslit, harg_lt, hw_lo, hw_hi⟩

/-- Specializes `thinSlab_local_horiz_graph_of_cm1_thmIII24` to the thin-slab setting where only
the local sub-disk `U_q := connectedComponentIn (U_S ∩ X⁻¹(ball 0 R_slab)) q` around each
`q ∈ U_S ∩ otherHalfBandSpace` lies in `{|Y m 2| ≤ h_slab}`, while `σ₁, σ₂, γ_conn` lie in `U_S`. -/
theorem cm1_thmIII24_slab_local_horiz_graph
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {V : Set M} (openV : IsOpen V)
    (H : closedBall (0 : ℂ) 1 ≃ₜ closure V)
    (_hH : ∀ z : closedBall (0 : ℂ) 1, z.1 ∈ ball (0 : ℂ) 1 ↔ (H z).1 ∈ V)
    {N_V : M → 𝔼} (hNV_unit : ∀ q ∈ V, TubeUnitNormalAt Y q (N_V q))
    {Ψ₁ : ℂ → M} {u₁ : ℂ → ℝ} {r_g_in r_g_out α₁ : ℝ} {N₁ : ℕ} {ε : ℝ}
    (hrg_pos : 0 < r_g_in)
    (mg₁ : AlmostFlatMultigraph Y (surfaceCurvatureScale Y)
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ₁ u₁ r_g_in r_g_out α₁ N₁ ε)
    (hΨ₁_in_V : ∀ w ∈ almostFlatLogRegion r_g_in r_g_out α₁ N₁, Ψ₁ w ∈ V)
    (hsep₁ : ∀ w ∈ almostFlatLogRegion r_g_in r_g_out α₁ N₁,
      w + logarithmicGraphStep ∈ almostFlatLogRegion r_g_in r_g_out α₁ N₁ →
      u₁ (w + logarithmicGraphStep) < u₁ w)
    {r_in r_out φ_a φ_b : ℝ}
    (hr_in : 0 < r_in)
    (hmargin_in : r_g_in < (2 / 5 : ℝ) * r_in)
    (hmargin_out : (8 / 5 : ℝ) * r_out < r_g_out)
    (hmargin_lo : α₁ + 1 ≤ φ_a)
    (hmargin_hi : φ_b + 2 * Real.pi + 1 ≤ α₁ + 2 * Real.pi * (N₁ : ℝ))
    {d₁ d₂ β_slab h_slab R_slab : ℝ}
    (hd₁ : 8 ≤ d₁) (hd₂_pos : 0 < d₂) (_hβ_pos : 0 < β_slab) (hh_nonneg : 0 ≤ h_slab)
    (hε_pos : 0 < ε) (hε_d₂ : ε ≤ d₂ / 100) (hε_milli : ε ≤ 1 / 1000)
    (hu₁_slab : ∀ w ∈ almostFlatLogRegion r_g_in r_g_out α₁ N₁, |u₁ w| ≤ h_slab)
    (hRslab_in : (6 / 5 : ℝ) * r_out + 2 * h_slab < R_slab)
    (hRslab_fr : (d₁ / 5 : ℝ) * r_out + h_slab ≤ R_slab)
    (hh_beta : 2 * h_slab ≤ β_slab * (r_in / 5))
    (hFr_V : ∀ m ∈ frontier V, (d₁ / 5 : ℝ) * r_out + h_slab ≤ dist (coordinateToEuclidean (Y m)) 0)
    (hLocal_disk :
      let u : ℝ × ℝ → ℝ := fun x => u₁ ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)
      ∀ q ∈ V, Y q ∈ otherHalfBandSpace r_in r_out φ_a φ_b u →
        let U_q := connectedComponentIn (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) R_slab) q
        IsOpen U_q ∧
        (∃ D_q : closedBall (0 : ℂ) 1 ≃ₜ closure U_q, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D_q z).1 ∈ U_q) ∧
        (∀ m ∈ frontier U_q, R_slab ≤ dist (coordinateToEuclidean (Y m)) 0) ∧
        (∀ m ∈ U_q, |Y m 2| ≤ h_slab))
    (hSlab : ∀ (M' : Type) [TopologicalSpace M'] [T2Space M'] [ChartedSpace ℂ M']
      [IsManifold 𝓘(ℝ,ℂ) ∞ M'] (Y' : M' → Fin 3 → ℝ),
      IsClosedEmbedding Y' →
      (∀ q, RegularImmersionChart Y' (chartAt ℂ q)) →
      (∀ q, coordinateMeanCurvature (Y' ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0) →
      ∀ (U : Set M') (r₀ : ℝ) (y₀ : ℂ),
        IsOpen U → 0 < r₀ → ‖y₀‖ = 5 * r₀ →
        (∃ D : closedBall (0 : ℂ) 1 ≃ₜ closure U, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D z).1 ∈ U) →
        (∀ q ∈ frontier U, d₁ * r₀ ≤ dist (coordinateToEuclidean (Y' q)) 0) →
        (∀ q ∈ U, |Y' q 2| ≤ β_slab * r₀) →
        ∀ (σ₁ σ₂ : ℂ → M') (v₁ v₂ : ℂ → ℝ),
          ContinuousOn σ₁ (ball y₀ (3 * r₀)) → ContinuousOn σ₂ (ball y₀ (3 * r₀)) →
          (∀ w ∈ ball y₀ (3 * r₀),
            Y' (σ₁ w) = euclideanGraph v₁ w ∧ Y' (σ₂ w) = euclideanGraph v₂ w ∧
            v₁ w < v₂ w ∧
            ContDiffAt ℝ ∞ v₁ w ∧ ContDiffAt ℝ ∞ v₂ w ∧
            ‖fderiv ℝ v₁ w‖ ≤ d₂ ∧ ‖fderiv ℝ v₂ w‖ ≤ d₂) →
          (∃ w₁ ∈ ball y₀ (3 * r₀),
            dist (coordinateToEuclidean (Y' (σ₁ w₁))) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < d₂ * r₀) →
          (∃ w₂ ∈ ball y₀ (3 * r₀),
            dist (coordinateToEuclidean (Y' (σ₂ w₂))) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < d₂ * r₀) →
          (∃ p₁ ∈ σ₁ '' ball y₀ (3 * r₀), ∃ p₂ ∈ σ₂ '' ball y₀ (3 * r₀),
            JoinedIn ((coordinateToEuclidean ∘ Y') ⁻¹' ball (0 : 𝔼) (3 * r₀)) p₁ p₂) →
          ∀ q ∈ U,
            dist (coordinateToEuclidean (Y' q)) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < r₀ →
            v₁ (spatialGraphProjection 0 1 (Y' q)) < Y' q 2 →
            Y' q 2 < v₂ (spatialGraphProjection 0 1 (Y' q)) →
            let K := connectedComponentIn
              (U ∩ (coordinateToEuclidean ∘ Y') ⁻¹'
                ball (coordinateToEuclidean ![y₀.re, y₀.im, 0]) r₀) q
            InjOn (spatialGraphProjection 0 1 ∘ Y') K ∧
            ∀ p ∈ K, Function.Injective
              (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y') ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p))) :
    let u : ℝ × ℝ → ℝ := fun x => u₁ ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)
    OtherHalfLocalHorizGraph Y V r_in r_out φ_a φ_b u ∧
    ∀ q ∈ V, Y q ∈ otherHalfBandSpace r_in r_out φ_a φ_b u → N_V q 2 ≠ 0 := by
  classical
  intro u
  have hV_comp : IsCompact (closure V) := by
    have hc : IsCompact (univ : Set (closedBall (0 : ℂ) 1)) :=
      isCompact_iff_isCompact_univ.mp (isCompact_closedBall (0 : ℂ) 1)
    have himg : IsCompact (Subtype.val '' (H '' (univ : Set (closedBall (0 : ℂ) 1)))) :=
      (hc.image H.continuous).image continuous_subtype_val
    have heq : Subtype.val '' (H '' (univ : Set (closedBall (0 : ℂ) 1))) = closure V := by
      ext m; constructor
      · rintro ⟨⟨_, hm⟩, _, rfl⟩; exact hm
      · intro hm; exact ⟨⟨m, hm⟩, ⟨H.symm ⟨m, hm⟩, trivial, H.apply_symm_apply _⟩, rfl⟩
    rwa [heq] at himg
  have hstep_gap : ∀ z : ℂ, z ∈ almostFlatLogRegion r_g_in r_g_out α₁ N₁ →
      z + logarithmicGraphStep ∈ almostFlatLogRegion r_g_in r_g_out α₁ N₁ →
      ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
        |u₁ (z + (t : ℂ) * I) - u₁ z| ≤ t * (ε * Real.exp z.re) := by
    intro z hz0 hz1 t ht
    let γ : ℝ → ℂ := fun τ => z + (τ : ℂ) * I
    have hdom : ∀ τ ∈ Icc (0 : ℝ) t, γ τ ∈ almostFlatLogRegion r_g_in r_g_out α₁ N₁ := by
      intro τ hτ
      refine ⟨by simpa [γ] using hz0.1, by simpa [γ] using hz0.2.1, ?_, ?_⟩
      · simp only [γ, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]
        linarith only [hz0.2.2.1, hτ.1]
      · simp only [γ, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]
        have h1 := hz1.2.2.2
        simp only [logarithmicGraphStep, add_im, mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im,
          re_ofNat, im_ofNat, mul_one, mul_zero, add_zero, sub_zero] at h1
        linarith only [h1, hτ.2, ht.2]
    have hder : ∀ τ ∈ Icc (0 : ℝ) t, HasDerivAt (u₁ ∘ γ) (fderiv ℝ u₁ (γ τ) I) τ := fun τ hτ =>
      ((mg₁.smooth (γ τ) (hdom τ hτ)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt τ
        (by simpa [γ] using ((Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const I).const_add z)
    have hbd : ∀ τ ∈ Icc (0 : ℝ) t, ‖deriv (u₁ ∘ γ) τ‖ ≤ ε * Real.exp z.re := fun τ hτ => by
      rw [(hder τ hτ).deriv, Real.norm_eq_abs]
      have hgr := mg₁.gradient (γ τ) (hdom τ hτ)
      rw [show (γ τ).re = z.re by simp [γ]] at hgr
      apply le_of_sq_le_sq _ (mul_nonneg hε_pos.le (Real.exp_pos _).le)
      rw [sq_abs, mul_pow, ← Real.exp_nat_mul]
      have h2 : ((2 : ℕ) : ℝ) * z.re = 2 * z.re := by norm_num
      rw [h2]; nlinarith only [hgr, sq_nonneg (fderiv ℝ u₁ (γ τ) 1)]
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (fun τ hτ => (hder τ hτ).differentiableAt)
      hbd (convex_Icc 0 t) (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
    have hγ0 : γ 0 = z := by simp [γ]
    rw [Function.comp_apply, Function.comp_apply, hγ0, Real.norm_eq_abs, Real.norm_eq_abs,
      sub_zero, abs_of_nonneg ht.1] at hmvt
    linarith only [hmvt]
  have hpoint : ∀ q ∈ V, Y q ∈ otherHalfBandSpace r_in r_out φ_a φ_b u →
      (∃ σ : ℂ → M,
        σ (spatialGraphProjection 0 1 (Y q)) = q ∧
        ContinuousOn σ (ball (spatialGraphProjection 0 1 (Y q))
          ((1 / 10 : ℝ) * ‖spatialGraphProjection 0 1 (Y q)‖)) ∧
        ∀ w ∈ ball (spatialGraphProjection 0 1 (Y q))
            ((1 / 10 : ℝ) * ‖spatialGraphProjection 0 1 (Y q)‖),
          σ w ∈ V ∧ spatialGraphProjection 0 1 (Y (σ w)) = w ∧
          LocallyInjectiveAt (fun m => spatialGraphProjection 0 1 (Y m)) (σ w)) ∧
      N_V q 2 ≠ 0 := by
    intro q hqV hqE
    have hqE_orig : Y q ∈ otherHalfBandSpace r_in r_out φ_a φ_b u := hqE
    obtain ⟨⟨ρ, φ, z⟩, ⟨hρ_Ioo, hφ_Ioo, hlo_z, hhi_z⟩, hYq_eq_raw⟩ := hqE
    have hYq_eq : Y q = otherHalfBandMap (ρ, φ, z) := hYq_eq_raw.symm
    have hρ_pos : 0 < ρ := hr_in.trans hρ_Ioo.1
    set r₀ : ℝ := ρ / 5
    have hr₀_pos : 0 < r₀ := by positivity
    set y₀ : ℂ := (ρ : ℂ) * Complex.exp ((φ : ℂ) * I)
    have hy₀_norm : ‖y₀‖ = 5 * r₀ := by
      dsimp [y₀, r₀]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]; ring
    have hy₀_ne : y₀ ≠ 0 := by rw [← norm_ne_zero_iff, hy₀_norm]; positivity
    have hπq : spatialGraphProjection 0 1 (Y q) = y₀ := by
      rw [hYq_eq, spatialGraphProjection_otherHalfBandMap]
    let a : ℂ := (Real.log ρ : ℂ) + (φ : ℂ) * I
    have ha_exp : Complex.exp a = y₀ := by
      dsimp [a, y₀]; rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ_pos]
    let z_mid : ℝ := (u (ρ, φ) + u (ρ, φ + 2 * Real.pi)) / 2
    let shift : Fin 3 → ℝ := ![0, 0, z_mid]
    let Y' : M → Fin 3 → ℝ := fun m => Y m - shift
    have hY'_emb : IsClosedEmbedding Y' := (Homeomorph.subRight shift).isClosedEmbedding.comp embedded
    have hY'_reg : ∀ m, RegularImmersionChart Y' (chartAt ℂ m) := fun m w hw => by
      refine ⟨(regular m w hw).1.sub contDiffAt_const, ?_⟩
      have hd := (((regular m w hw).1.differentiableAt (by simp)).hasFDerivAt.sub_const shift).fderiv
      change Function.Injective (fderiv ℝ (fun t => (Y ∘ (chartAt ℂ m).symm) t - shift) w)
      rw [hd]; exact (regular m w hw).2
    have hY'_min : ∀ m, coordinateMeanCurvature (Y' ∘ (chartAt ℂ m).symm) ((chartAt ℂ m) m) = 0 := fun m => by
      simpa only [one_smul, Function.comp_def] using
        coordinate_minimal_dilation_translation (a := 1) one_ne_zero shift (minimal m)
    have hY'_π : ∀ m, spatialGraphProjection 0 1 (Y' m) = spatialGraphProjection 0 1 (Y m) := fun m => by
      have h0 : Y' m 0 = Y m 0 := by change Y m 0 - (![0, 0, z_mid] : Fin 3 → ℝ) 0 = Y m 0; simp
      have h1 : Y' m 1 = Y m 1 := by change Y m 1 - (![0, 0, z_mid] : Fin 3 → ℝ) 1 = Y m 1; simp
      simp [spatialGraphProjection, h0, h1]
    -- Lift `ball y₀ (3 * r₀)` into log-polar coordinates
    let liftLog : ℂ → ℂ := fun w => a + Complex.log (w / y₀)
    have hlift_ctrl : ∀ w ∈ ball y₀ (3 * r₀),
        liftLog w ∈ almostFlatLogRegion r_g_in r_g_out α₁ N₁ ∧
        liftLog w + logarithmicGraphStep ∈ almostFlatLogRegion r_g_in r_g_out α₁ N₁ ∧
        Complex.exp (liftLog w) = w ∧
        HasDerivAt liftLog w⁻¹ w ∧
        ContDiffAt ℝ ∞ liftLog w ∧
        w ≠ 0 := by
      intro w hw
      have hw_dist : ‖w - y₀‖ < (3 / 5 : ℝ) * ‖y₀‖ := by
        rw [hy₀_norm]; have h := mem_ball.mp hw; rw [dist_eq_norm] at h; linarith only [h]
      obtain ⟨hslit, harg, hw_lo, hw_hi⟩ := cm1_thmIII24_ball_3_5_arg_bound hy₀_ne hw_dist
      have hw_pos : 0 < ‖w‖ := lt_trans (by rw [hy₀_norm]; positivity) hw_lo
      have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
      have hexp : Complex.exp (liftLog w) = w := by
        dsimp [liftLog]; rw [Complex.exp_add, ha_exp, Complex.exp_log (slitPlane_ne_zero hslit)]
        field_simp [hy₀_ne]
      have hre : (liftLog w).re = Real.log ‖w‖ := by
        have h1 : Real.exp (liftLog w).re = ‖w‖ := by rw [← Complex.norm_exp, hexp]
        rw [← Real.log_exp (liftLog w).re, h1]
      have him : (liftLog w).im = φ + Complex.arg (w / y₀) := by simp [liftLog, a, Complex.log_im]
      have hlo_rg : r_g_in < ‖w‖ := by
        rw [hy₀_norm] at hw_lo; dsimp [r₀] at hw_lo; linarith only [hmargin_in, hρ_Ioo.1, hw_lo]
      have hhi_rg : ‖w‖ < r_g_out := by
        rw [hy₀_norm] at hw_hi; dsimp [r₀] at hw_hi; linarith only [hmargin_out, hρ_Ioo.2, hw_hi]
      have harg_b := abs_lt.mp harg
      have hdom0 : liftLog w ∈ almostFlatLogRegion r_g_in r_g_out α₁ N₁ :=
        ⟨by rw [hre]; exact Real.log_lt_log hrg_pos hlo_rg,
         by rw [hre]; exact Real.log_lt_log hw_pos hhi_rg,
         by rw [him]; linarith only [hmargin_lo, hφ_Ioo.1, harg_b.1],
         by rw [him]; linarith only [hmargin_hi, hφ_Ioo.2, harg_b.2, Real.pi_pos]⟩
      have hdom1 : liftLog w + logarithmicGraphStep ∈ almostFlatLogRegion r_g_in r_g_out α₁ N₁ := by
        have hre1 : (liftLog w + logarithmicGraphStep).re = Real.log ‖w‖ := by simp [logarithmicGraphStep, hre]
        have him1 : (liftLog w + logarithmicGraphStep).im = φ + Complex.arg (w / y₀) + 2 * Real.pi := by
          simp [logarithmicGraphStep, him]
        exact ⟨by rw [hre1]; exact Real.log_lt_log hrg_pos hlo_rg,
          by rw [hre1]; exact Real.log_lt_log hw_pos hhi_rg,
          by rw [him1]; linarith only [hmargin_lo, hφ_Ioo.1, harg_b.1, Real.pi_pos],
          by rw [him1]; linarith only [hmargin_hi, hφ_Ioo.2, harg_b.2]⟩
      have hderiv : HasDerivAt liftLog w⁻¹ w := by
        have h1 : HasDerivAt (fun t : ℂ => t / y₀) (1 / y₀) w := (hasDerivAt_id w).div_const y₀
        have h2 := (h1.clog hslit).const_add a
        have hval : (1 / y₀) / (w / y₀) = w⁻¹ := by field_simp [hy₀_ne, hw_ne]
        rwa [hval] at h2
      have hana : AnalyticAt ℂ liftLog w := analyticAt_const.add ((analyticAt_id.div_const).clog hslit)
      exact ⟨hdom0, hdom1, hexp, hderiv, hana.contDiffAt.restrict_scalars ℝ, hw_ne⟩
    have hlift_y₀ : liftLog y₀ = a := by dsimp [liftLog]; rw [div_self hy₀_ne, Complex.log_one, add_zero]
    have hy₀_mem3 : y₀ ∈ ball y₀ (3 * r₀) := mem_ball_self (by positivity)
    have hzmid_le : |z_mid| ≤ h_slab := by
      have ha0 := (hlift_ctrl y₀ hy₀_mem3).1
      have ha1 := (hlift_ctrl y₀ hy₀_mem3).2.1
      rw [hlift_y₀] at ha0 ha1
      have h1 := abs_le.mp (hu₁_slab a ha0)
      have h2 := abs_le.mp (hu₁_slab (a + logarithmicGraphStep) ha1)
      have heq : a + logarithmicGraphStep = (Real.log ρ : ℂ) + ((φ + 2 * Real.pi : ℝ) : ℂ) * I := by
        dsimp [a, logarithmicGraphStep]; push_cast; ring
      rw [heq] at h2
      exact abs_le.mpr ⟨by dsimp [z_mid, u]; linarith only [h1.1, h2.1],
        by dsimp [z_mid, u]; linarith only [h1.2, h2.2]⟩
    have hshift_norm : dist (coordinateToEuclidean shift) (0 : 𝔼) = |z_mid| := by
      rw [dist_zero_right, EuclideanSpace.norm_eq]; simp [shift, Fin.sum_univ_three, Real.sqrt_sq_eq_abs]
    have hY'_fr_V : ∀ m ∈ frontier V, d₁ * r₀ ≤ dist (coordinateToEuclidean (Y' m)) 0 := fun m hm => by
      have hdist_eq : dist (coordinateToEuclidean (Y' m)) 0 =
          dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean shift) := by
        rw [dist_zero_right, dist_eq_norm, ← map_sub]
      rw [hdist_eq]
      have htri := dist_triangle (coordinateToEuclidean (Y m)) (coordinateToEuclidean shift) 0
      have hfm := hFr_V m hm
      have hρ_le : (d₁ / 5 : ℝ) * ρ ≤ (d₁ / 5 : ℝ) * r_out :=
        mul_le_mul_of_nonneg_left hρ_Ioo.2.le (by linarith only [hd₁])
      have hrew : d₁ * r₀ = (d₁ / 5 : ℝ) * ρ := by dsimp [r₀]; ring
      rw [hrew]; linarith only [htri, hshift_norm, hzmid_le, hfm, hρ_le]
    -- Local thin-slab sub-disk `U_q` around `q`
    have hq_in_Bslab : coordinateToEuclidean (Y q) ∈ ball (0 : 𝔼) R_slab := by
      rw [mem_ball, dist_zero_right]
      have hYq2 : |Y q 2| ≤ h_slab := by
        have ha0 := (hlift_ctrl y₀ hy₀_mem3).1
        have ha1 := (hlift_ctrl y₀ hy₀_mem3).2.1
        rw [hlift_y₀] at ha0 ha1
        have h1 := abs_le.mp (hu₁_slab a ha0)
        have h2 := abs_le.mp (hu₁_slab (a + logarithmicGraphStep) ha1)
        have heq : a + logarithmicGraphStep = (Real.log ρ : ℂ) + ((φ + 2 * Real.pi : ℝ) : ℂ) * I := by
          dsimp [a, logarithmicGraphStep]; push_cast; ring
        rw [heq] at h2
        have hq2_eq : Y q 2 = z := by simp [hYq_eq, otherHalfBandMap]
        rw [hq2_eq, abs_le]; exact ⟨by dsimp [u] at hlo_z; linarith only [h2.1, hlo_z],
          by dsimp [u] at hhi_z; linarith only [h1.2, hhi_z]⟩
      have hsq : ‖coordinateToEuclidean (Y q)‖ ^ 2 = ρ ^ 2 + (Y q 2) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, star_trivial]
        have hre : (spatialGraphProjection 0 1 (Y q)).re = Y q 0 := by
          simp [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
        have him : (spatialGraphProjection 0 1 (Y q)).im = Y q 1 := by
          simp [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
        have hpn : (Y q 0) ^ 2 + (Y q 1) ^ 2 = ρ ^ 2 := by
          have := congrArg (fun c : ℂ => ‖c‖ ^ 2) hπq
          rw [hy₀_norm, Complex.sq_norm, Complex.normSq_apply, hre, him] at this
          dsimp [r₀] at this; nlinarith only [this]
        simp only [dotProduct, Fin.sum_univ_three]; nlinarith only [hpn]
      have hRpos : 0 < R_slab := by linarith only [hRslab_in, hρ_pos, hρ_Ioo.2, hh_nonneg]
      have hlt2 : ‖coordinateToEuclidean (Y q)‖ ^ 2 < R_slab ^ 2 := by
        rw [hsq, ← sq_abs (Y q 2)]
        have hsum : ρ + |Y q 2| < R_slab := by linarith only [hρ_Ioo.2, hYq2, hRslab_in, hh_nonneg, hρ_pos]
        nlinarith only [hsum, hρ_pos, abs_nonneg (Y q 2), hRpos]
      nlinarith only [hlt2, norm_nonneg (coordinateToEuclidean (Y q)), hRpos]
    set U_q : Set M := connectedComponentIn (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) R_slab) q
    obtain ⟨hUq_open, hUq_disk, hUq_fr, hUq_slab⟩ := hLocal_disk q hqV hqE_orig
    have hq_Uq : q ∈ U_q := mem_connectedComponentIn ⟨hqV, hq_in_Bslab⟩
    have hUq_sub_V : U_q ⊆ V := (connectedComponentIn_subset _ _).trans inter_subset_left
    have hY'_fr_Uq : ∀ m ∈ frontier U_q, d₁ * r₀ ≤ dist (coordinateToEuclidean (Y' m)) 0 := fun m hm => by
      have hdist_eq : dist (coordinateToEuclidean (Y' m)) 0 =
          dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean shift) := by
        rw [dist_zero_right, dist_eq_norm, ← map_sub]
      rw [hdist_eq]
      have htri := dist_triangle (coordinateToEuclidean (Y m)) (coordinateToEuclidean shift) 0
      have hfm := hUq_fr m hm
      have hρ_le : (d₁ / 5 : ℝ) * ρ ≤ (d₁ / 5 : ℝ) * r_out :=
        mul_le_mul_of_nonneg_left hρ_Ioo.2.le (by linarith only [hd₁])
      have hrew : d₁ * r₀ = (d₁ / 5 : ℝ) * ρ := by dsimp [r₀]; ring
      rw [hrew]; linarith only [htri, hshift_norm, hzmid_le, hfm, hRslab_fr, hρ_le]
    have hY'_slab_Uq : ∀ m ∈ U_q, |Y' m 2| ≤ β_slab * r₀ := fun m hm => by
      have h1 := hUq_slab m hm
      have htri : |Y' m 2| ≤ |Y m 2| + |z_mid| := by
        change |Y m 2 - z_mid| ≤ _; exact abs_sub (Y m 2) z_mid
      have hr0_ge : r_in / 5 < r₀ := by dsimp [r₀]; linarith only [hρ_Ioo.1]
      have hmul : β_slab * (r_in / 5) < β_slab * r₀ := mul_lt_mul_of_pos_left hr0_ge _hβ_pos
      linarith only [htri, h1, hzmid_le, hh_beta, hmul]
    -- Define the two shifted Cartesian sheets `σ₁ < σ₂`
    let σ₁ : ℂ → M := fun w => Ψ₁ (liftLog w + logarithmicGraphStep)
    let σ₂ : ℂ → M := fun w => Ψ₁ (liftLog w)
    let v₁ : ℂ → ℝ := fun w => u₁ (liftLog w + logarithmicGraphStep) - z_mid
    let v₂ : ℂ → ℝ := fun w => u₁ (liftLog w) - z_mid
    have hlift_cont : ContinuousOn liftLog (ball y₀ (3 * r₀)) := fun w hw =>
      (hlift_ctrl w hw).2.2.2.2.1.continuousAt.continuousWithinAt
    have hσ₁_cont : ContinuousOn σ₁ (ball y₀ (3 * r₀)) :=
      mg₁.continuous.comp (hlift_cont.add continuousOn_const) fun w hw => (hlift_ctrl w hw).2.1
    have hσ₂_cont : ContinuousOn σ₂ (ball y₀ (3 * r₀)) :=
      mg₁.continuous.comp hlift_cont fun w hw => (hlift_ctrl w hw).1
    have hfderiv_lift : ∀ (f : ℂ → ℝ) (w : ℂ), w ∈ ball y₀ (3 * r₀) →
        DifferentiableAt ℝ f (liftLog w) →
        fderiv ℝ f (liftLog w) 1 ^ 2 + fderiv ℝ f (liftLog w) I ^ 2 ≤
          ε ^ 2 * Real.exp (2 * (liftLog w).re) →
        ‖fderiv ℝ (fun t => f (liftLog t) - z_mid) w‖ ≤ ε := by
      intro f w hw hdiff hgrad
      obtain ⟨_, _, hexp, hderiv, _, _⟩ := hlift_ctrl w hw
      have hfd : HasFDerivAt (fun t => f (liftLog t) - z_mid)
          ((fderiv ℝ f (liftLog w)).comp
            ((ContinuousLinearMap.toSpanSingleton ℂ w⁻¹).restrictScalars ℝ)) w :=
        (hdiff.hasFDerivAt.comp w (hderiv.hasFDerivAt.restrictScalars ℝ)).sub_const z_mid
      rw [hfd.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ hε_pos.le fun v => ?_
      set zc : ℂ := w⁻¹ * v
      have hval : ((fderiv ℝ f (liftLog w)).comp
          ((ContinuousLinearMap.toSpanSingleton ℂ w⁻¹).restrictScalars ℝ)) v =
          fderiv ℝ f (liftLog w) zc := by simp [zc, mul_comm]
      rw [hval, Real.norm_eq_abs, real_linear_complex_expansion (fderiv ℝ f (liftLog w)) zc]
      simp only [smul_eq_mul]
      have hcs : (zc.re * fderiv ℝ f (liftLog w) 1 + zc.im * fderiv ℝ f (liftLog w) I) ^ 2 ≤
          (zc.re ^ 2 + zc.im ^ 2) * (fderiv ℝ f (liftLog w) 1 ^ 2 + fderiv ℝ f (liftLog w) I ^ 2) := by
        nlinarith only [sq_nonneg (zc.re * fderiv ℝ f (liftLog w) I - zc.im * fderiv ℝ f (liftLog w) 1)]
      have hzc_sq : zc.re ^ 2 + zc.im ^ 2 = ‖zc‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hzn : ‖zc‖ = ‖w‖⁻¹ * ‖v‖ := by dsimp [zc]; rw [norm_mul, norm_inv]
      have hnorm_w : ‖w‖ = Real.exp (liftLog w).re := by
        calc ‖w‖ = ‖Complex.exp (liftLog w)‖ := by rw [hexp]
          _ = Real.exp (liftLog w).re := Complex.norm_exp _
      have hexp_sq : (Real.exp (liftLog w).re)⁻¹ ^ 2 * Real.exp (2 * (liftLog w).re) = 1 := by
        rw [inv_pow, ← Real.exp_nat_mul]
        have h2 : ((2 : ℕ) : ℝ) * (liftLog w).re = 2 * (liftLog w).re := by norm_num
        rw [h2, inv_mul_cancel₀ (Real.exp_pos _).ne']
      apply le_of_sq_le_sq _ (mul_nonneg hε_pos.le (norm_nonneg v))
      rw [sq_abs]
      calc (zc.re * fderiv ℝ f (liftLog w) 1 + zc.im * fderiv ℝ f (liftLog w) I) ^ 2
          ≤ ‖zc‖ ^ 2 * (fderiv ℝ f (liftLog w) 1 ^ 2 + fderiv ℝ f (liftLog w) I ^ 2) := by rwa [hzc_sq] at hcs
        _ ≤ ‖zc‖ ^ 2 * (ε ^ 2 * Real.exp (2 * (liftLog w).re)) := mul_le_mul_of_nonneg_left hgrad (sq_nonneg _)
        _ = (ε * ‖v‖) ^ 2 * ((Real.exp (liftLog w).re)⁻¹ ^ 2 * Real.exp (2 * (liftLog w).re)) := by
            rw [hzn, hnorm_w, mul_pow]; ring
        _ = (ε * ‖v‖) ^ 2 := by rw [hexp_sq, mul_one]
    have hσ_spec : ∀ w ∈ ball y₀ (3 * r₀),
        σ₁ w ∈ V ∧ σ₂ w ∈ V ∧
        Y' (σ₁ w) = euclideanGraph v₁ w ∧ Y' (σ₂ w) = euclideanGraph v₂ w ∧
        v₁ w < v₂ w ∧
        ContDiffAt ℝ ∞ v₁ w ∧ ContDiffAt ℝ ∞ v₂ w ∧
        ‖fderiv ℝ v₁ w‖ ≤ ε ∧ ‖fderiv ℝ v₂ w‖ ≤ ε := by
      intro w hw
      obtain ⟨hdom0, hdom1, hexp, _, hsm_l, _⟩ := hlift_ctrl w hw
      have hY1 : Y' (σ₁ w) = euclideanGraph v₁ w := by
        have hg := mg₁.graph (liftLog w + logarithmicGraphStep) hdom1
        change Y (σ₁ w) = logarithmicGraph u₁ (liftLog w + logarithmicGraphStep) at hg
        ext j; fin_cases j
        · simp [Y', shift, hg, logarithmicGraph, euclideanGraph, logarithmicGraph_horizontal_period, hexp]
        · simp [Y', shift, hg, logarithmicGraph, euclideanGraph, logarithmicGraph_horizontal_period, hexp]
        · simp [Y', shift, hg, logarithmicGraph, euclideanGraph, v₁]
      have hY2 : Y' (σ₂ w) = euclideanGraph v₂ w := by
        have hg := mg₁.graph (liftLog w) hdom0
        change Y (σ₂ w) = logarithmicGraph u₁ (liftLog w) at hg
        ext j; fin_cases j
        · simp [Y', shift, hg, logarithmicGraph, euclideanGraph, hexp]
        · simp [Y', shift, hg, logarithmicGraph, euclideanGraph, hexp]
        · simp [Y', shift, hg, logarithmicGraph, euclideanGraph, v₂]
      have hv_lt : v₁ w < v₂ w := sub_lt_sub_right (hsep₁ (liftLog w) hdom0 hdom1) z_mid
      have hv1_sm : ContDiffAt ℝ ∞ v₁ w :=
        ((mg₁.smooth _ hdom1).comp w (hsm_l.add contDiffAt_const)).sub contDiffAt_const
      have hv2_sm : ContDiffAt ℝ ∞ v₂ w :=
        ((mg₁.smooth _ hdom0).comp w hsm_l).sub contDiffAt_const
      have hv1_fd : ‖fderiv ℝ v₁ w‖ ≤ ε := by
        have hsh_diff : DifferentiableAt ℝ (fun t => u₁ (t + logarithmicGraphStep)) (liftLog w) :=
          ((mg₁.smooth _ hdom1).differentiableAt (by simp)).comp (liftLog w)
            (differentiableAt_id.add (differentiableAt_const _))
        have hsh_fd : fderiv ℝ (fun t => u₁ (t + logarithmicGraphStep)) (liftLog w) =
            fderiv ℝ u₁ (liftLog w + logarithmicGraphStep) := fderiv_comp_add_right logarithmicGraphStep
        have hsh_re : (liftLog w + logarithmicGraphStep).re = (liftLog w).re := by simp [logarithmicGraphStep]
        exact hfderiv_lift (fun t => u₁ (t + logarithmicGraphStep)) w hw hsh_diff
          (by rw [hsh_fd, ← hsh_re]; exact mg₁.gradient _ hdom1)
      have hv2_fd : ‖fderiv ℝ v₂ w‖ ≤ ε :=
        hfderiv_lift u₁ w hw ((mg₁.smooth _ hdom0).differentiableAt (by simp)) (mg₁.gradient _ hdom0)
      exact ⟨hΨ₁_in_V _ hdom1, hΨ₁_in_V _ hdom0, hY1, hY2, hv_lt, hv1_sm, hv2_sm, hv1_fd, hv2_fd⟩
    have hgap_a : u (ρ, φ) - u (ρ, φ + 2 * Real.pi) ≤ 2 * Real.pi * (ε * ρ) := by
      have ha0 := (hlift_ctrl y₀ hy₀_mem3).1
      have ha1 := (hlift_ctrl y₀ hy₀_mem3).2.1
      rw [hlift_y₀] at ha0 ha1
      have hg := hstep_gap a ha0 ha1 (2 * Real.pi) (right_mem_Icc.mpr (by positivity))
      have heq1 : a + ((2 * Real.pi : ℝ) : ℂ) * I = (Real.log ρ : ℂ) + ((φ + 2 * Real.pi : ℝ) : ℂ) * I := by
        dsimp [a]; push_cast; ring
      have hare : a.re = Real.log ρ := by simp [a]
      rw [heq1, hare, Real.exp_log hρ_pos] at hg
      have h1 := (abs_le.mp hg).1
      change u₁ ((Real.log ρ : ℂ) + (φ : ℂ) * I) - u₁ ((Real.log ρ : ℂ) + ((φ + 2 * Real.pi : ℝ) : ℂ) * I) ≤ _
      linarith only [h1]
    have hv1_y₀ : v₁ y₀ = -(u (ρ, φ) - u (ρ, φ + 2 * Real.pi)) / 2 := by
      dsimp [v₁, z_mid, u]; rw [hlift_y₀]
      have heq : a + logarithmicGraphStep = (Real.log ρ : ℂ) + ((φ + 2 * Real.pi : ℝ) : ℂ) * I := by
        dsimp [a, logarithmicGraphStep]; push_cast; ring
      rw [heq]; ring
    have hv2_y₀ : v₂ y₀ = (u (ρ, φ) - u (ρ, φ + 2 * Real.pi)) / 2 := by
      dsimp [v₂, z_mid, u]; rw [hlift_y₀]; ring
    have hgap_pos : 0 < u (ρ, φ) - u (ρ, φ + 2 * Real.pi) := by linarith only [hlo_z, hhi_z]
    have hv_y₀_abs : |v₁ y₀| ≤ 5 * Real.pi * ε * r₀ ∧ |v₂ y₀| ≤ 5 * Real.pi * ε * r₀ := by
      have hhalf : (u (ρ, φ) - u (ρ, φ + 2 * Real.pi)) / 2 ≤ 5 * Real.pi * ε * r₀ := by
        dsimp [r₀]; linarith only [hgap_a]
      exact ⟨by rw [hv1_y₀, abs_div, abs_neg, abs_of_pos hgap_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; exact hhalf,
        by rw [hv2_y₀, abs_div, abs_of_pos hgap_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; exact hhalf⟩
    have hv_y₀_d₂ : |v₁ y₀| < d₂ * r₀ ∧ |v₂ y₀| < d₂ * r₀ := by
      have h5pi : 5 * Real.pi * ε < d₂ := by nlinarith only [Real.pi_lt_four, hε_d₂, hε_pos, hd₂_pos]
      have hmul : 5 * Real.pi * ε * r₀ < d₂ * r₀ := mul_lt_mul_of_pos_right h5pi hr₀_pos
      exact ⟨hv_y₀_abs.1.trans_lt hmul, hv_y₀_abs.2.trans_lt hmul⟩
    have hmeet₁ : ∃ w₁ ∈ ball y₀ (3 * r₀),
        dist (coordinateToEuclidean (Y' (σ₁ w₁))) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < d₂ * r₀ := by
      refine ⟨y₀, hy₀_mem3, ?_⟩
      rw [(hσ_spec y₀ hy₀_mem3).2.2.1, dist_eq_norm, ← map_sub]
      have hsq : ‖coordinateToEuclidean (euclideanGraph v₁ y₀ - ![y₀.re, y₀.im, 0])‖ ^ 2 = |v₁ y₀| ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
          star_trivial, sq_abs]
        simp [dotProduct, Fin.sum_univ_three, euclideanGraph, sq]
      have hnorm : ‖coordinateToEuclidean (euclideanGraph v₁ y₀ - ![y₀.re, y₀.im, 0])‖ = |v₁ y₀| := by
        nlinarith only [hsq, norm_nonneg (coordinateToEuclidean (euclideanGraph v₁ y₀ - ![y₀.re, y₀.im, 0])), abs_nonneg (v₁ y₀)]
      rw [hnorm]; exact hv_y₀_d₂.1
    have hmeet₂ : ∃ w₂ ∈ ball y₀ (3 * r₀),
        dist (coordinateToEuclidean (Y' (σ₂ w₂))) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < d₂ * r₀ := by
      refine ⟨y₀, hy₀_mem3, ?_⟩
      rw [(hσ_spec y₀ hy₀_mem3).2.2.2.1, dist_eq_norm, ← map_sub]
      have hsq : ‖coordinateToEuclidean (euclideanGraph v₂ y₀ - ![y₀.re, y₀.im, 0])‖ ^ 2 = |v₂ y₀| ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
          star_trivial, sq_abs]
        simp [dotProduct, Fin.sum_univ_three, euclideanGraph, sq]
      have hnorm : ‖coordinateToEuclidean (euclideanGraph v₂ y₀ - ![y₀.re, y₀.im, 0])‖ = |v₂ y₀| := by
        nlinarith only [hsq, norm_nonneg (coordinateToEuclidean (euclideanGraph v₂ y₀ - ![y₀.re, y₀.im, 0])), abs_nonneg (v₂ y₀)]
      rw [hnorm]; exact hv_y₀_d₂.2
    have hconn : ∃ p₁ ∈ σ₁ '' ball y₀ (3 * r₀), ∃ p₂ ∈ σ₂ '' ball y₀ (3 * r₀),
        JoinedIn ((coordinateToEuclidean ∘ Y') ⁻¹' ball (0 : 𝔼) (3 * r₀)) p₁ p₂ := by
      let w_c : ℂ := ((11 / 25 : ℝ) : ℂ) * y₀
      have hw_c_mem : w_c ∈ ball y₀ (3 * r₀) := by
        rw [mem_ball, dist_eq_norm]
        have hsub : w_c - y₀ = (((11 / 25 - 1 : ℝ)) : ℂ) * y₀ := by dsimp [w_c]; push_cast; ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, hy₀_norm]; norm_num; linarith only [hr₀_pos]
      have hwc_lift : liftLog w_c = (Real.log ((11 / 5 : ℝ) * r₀) : ℂ) + (φ : ℂ) * I := by
        dsimp [liftLog, w_c]
        have hdiv : (((11 / 25 : ℝ) : ℂ) * y₀) / y₀ = ((11 / 25 : ℝ) : ℂ) := mul_div_cancel_right₀ _ hy₀_ne
        rw [hdiv, ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 11 / 25)]
        apply Complex.ext
        · simp only [a, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
            Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
          rw [← Real.log_mul hρ_pos.ne' (by norm_num)]; congr 1; dsimp [r₀]; ring
        · simp [a]
      have hv2_wc : |v₂ w_c| ≤ (5 * Real.pi + 3) * ε * r₀ := by
        have hlip : |v₂ w_c - v₂ y₀| ≤ ε * ‖w_c - y₀‖ := by
          simpa only [Real.norm_eq_abs] using (convex_ball y₀ (3 * r₀)).norm_image_sub_le_of_norm_fderiv_le
            (fun w hw => (hσ_spec w hw).2.2.2.2.2.2.1.differentiableAt (by simp))
            (fun w hw => (hσ_spec w hw).2.2.2.2.2.2.2.2) hy₀_mem3 hw_c_mem
        have hwd : ‖w_c - y₀‖ < 3 * r₀ := by simpa only [mem_ball, dist_eq_norm] using hw_c_mem
        have h1 := abs_sub_abs_le_abs_sub (v₂ w_c) (v₂ y₀)
        nlinarith only [h1, hlip, hwd, hv_y₀_abs.2, hε_pos]
      let arc : unitInterval → M := fun t => Ψ₁ (liftLog w_c + (((2 * Real.pi * t.1 : ℝ) : ℂ) * I))
      have harc_dom : ∀ t : unitInterval,
          liftLog w_c + (((2 * Real.pi * t.1 : ℝ) : ℂ) * I) ∈ almostFlatLogRegion r_g_in r_g_out α₁ N₁ := by
        intro t
        have h0 := (hlift_ctrl w_c hw_c_mem).1
        have h1 := (hlift_ctrl w_c hw_c_mem).2.1
        refine ⟨by simpa using h0.1, by simpa using h0.2.1, ?_, ?_⟩
        · simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]
          have ht0 : 0 ≤ 2 * Real.pi * t.1 := mul_nonneg (by positivity) t.2.1
          linarith only [h0.2.2.1, ht0]
        · simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]
          have h1i := h1.2.2.2
          simp only [logarithmicGraphStep, add_im, mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im,
            re_ofNat, im_ofNat, mul_one, mul_zero, add_zero, sub_zero] at h1i
          have ht1 : 2 * Real.pi * t.1 ≤ 2 * Real.pi := by nlinarith only [Real.pi_pos, t.2.2]
          linarith only [h1i, ht1]
      have harc_cont : Continuous arc :=
        mg₁.continuous.comp_continuous
          (continuous_const.add ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_subtype_val)).mul continuous_const))
          harc_dom
      have harc_mem : ∀ t : unitInterval,
          arc t ∈ (coordinateToEuclidean ∘ Y') ⁻¹' ball (0 : 𝔼) (3 * r₀) := by
        intro t
        rw [mem_preimage, Function.comp_apply, mem_ball, dist_zero_right]
        set zt : ℂ := liftLog w_c + (((2 * Real.pi * t.1 : ℝ) : ℂ) * I)
        have hYg := mg₁.graph zt (harc_dom t)
        change Y (arc t) = logarithmicGraph u₁ zt at hYg
        have hzt_re : zt.re = Real.log ((11 / 5 : ℝ) * r₀) := by simp [zt, hwc_lift]
        have hgap_t : |u₁ zt - u₁ (liftLog w_c)| ≤ 2 * Real.pi * (ε * ((11 / 5 : ℝ) * r₀)) := by
          have hg := hstep_gap (liftLog w_c) (hlift_ctrl w_c hw_c_mem).1 (hlift_ctrl w_c hw_c_mem).2.1
            (2 * Real.pi * t.1) ⟨mul_nonneg (by positivity) t.2.1, by nlinarith only [Real.pi_pos, t.2.2]⟩
          have hre0 : (liftLog w_c).re = Real.log ((11 / 5 : ℝ) * r₀) := by simp [hwc_lift]
          rw [hre0, Real.exp_log (by positivity)] at hg
          exact hg.trans (mul_le_mul_of_nonneg_right (by nlinarith only [Real.pi_pos, t.2.2]) (by positivity))
        have hheight_t : |u₁ zt - z_mid| < r₀ / 2 := by
          have htri : |u₁ zt - z_mid| ≤ |u₁ zt - u₁ (liftLog w_c)| + |v₂ w_c| := by
            simpa [v₂] using abs_add_le (u₁ zt - u₁ (liftLog w_c)) (u₁ (liftLog w_c) - z_mid)
          have hcoeff : (2 * Real.pi * (11 / 5 : ℝ) + (5 * Real.pi + 3)) * ε < 1 / 2 := by
            nlinarith only [Real.pi_lt_four, hε_milli, hε_pos]
          linarith only [htri, hgap_t, hv2_wc, mul_lt_mul_of_pos_right hcoeff hr₀_pos]
        have hsq : ‖coordinateToEuclidean (Y' (arc t))‖ ^ 2 =
            ((11 / 5 : ℝ) * r₀) ^ 2 + (u₁ zt - z_mid) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, star_trivial]
          simp only [Y', shift, hYg, logarithmicGraph, Pi.sub_apply, dotProduct, Fin.sum_univ_three,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons, sub_zero]
          have hexp_sq : (Complex.exp zt).re ^ 2 + (Complex.exp zt).im ^ 2 = ((11 / 5 : ℝ) * r₀) ^ 2 := by
            have h1 : (Complex.exp zt).re ^ 2 + (Complex.exp zt).im ^ 2 = ‖Complex.exp zt‖ ^ 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply]; ring
            rw [h1, Complex.norm_exp, hzt_re, Real.exp_log (by positivity)]
          nlinarith only [hexp_sq]
        have hlt2 : ‖coordinateToEuclidean (Y' (arc t))‖ ^ 2 < (3 * r₀) ^ 2 := by
          rw [hsq, ← sq_abs (u₁ zt - z_mid)]
          nlinarith only [hheight_t, abs_nonneg (u₁ zt - z_mid), hr₀_pos]
        nlinarith only [hlt2, norm_nonneg (coordinateToEuclidean (Y' (arc t))), hr₀_pos]
      refine ⟨σ₁ w_c, ⟨w_c, hw_c_mem, rfl⟩, σ₂ w_c, ⟨w_c, hw_c_mem, rfl⟩, ?_⟩
      let γ_path : Path (σ₂ w_c) (σ₁ w_c) :=
        { toFun := arc, continuous_toFun := harc_cont,
          source' := by simp [arc, σ₂], target' := by simp [arc, σ₁, logarithmicGraphStep] }
      exact JoinedIn.symm ⟨γ_path, harc_mem⟩
    have hq_Y'_π : spatialGraphProjection 0 1 (Y' q) = y₀ := (hY'_π q).trans hπq
    have hq_bet : v₁ y₀ < Y' q 2 ∧ Y' q 2 < v₂ y₀ := by
      have hYq2 : Y' q 2 = z - z_mid := by simp [Y', shift, hYq_eq, otherHalfBandMap]
      rw [hYq2, hv1_y₀, hv2_y₀]; dsimp [z_mid]; constructor <;> linarith only [hlo_z, hhi_z]
    have hq_dist : dist (coordinateToEuclidean (Y' q)) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < r₀ := by
      have hsq : dist (coordinateToEuclidean (Y' q)) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) ^ 2 = (z - z_mid) ^ 2 := by
        rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, ← map_sub, coordinateToEuclidean_apply,
          EuclideanSpace.inner_toLp_toLp, star_trivial]
        have h0 : Y' q 0 = y₀.re := by
          simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using congrArg Complex.re hq_Y'_π
        have h1 : Y' q 1 = y₀.im := by
          simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using congrArg Complex.im hq_Y'_π
        have h2 : Y' q 2 = z - z_mid := by simp [Y', shift, hYq_eq, otherHalfBandMap]
        simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          h0, h1, h2, sub_self, sub_zero, zero_mul, zero_add]; ring
      have hz_abs : |z - z_mid| < r₀ / 2 := by
        have h1 : |z - z_mid| < 5 * Real.pi * ε * r₀ := by
          dsimp [z_mid, r₀] at hgap_a ⊢; rw [abs_lt]; constructor <;> linarith only [hlo_z, hhi_z, hgap_a]
        have hcoeff : 5 * Real.pi * ε < 1 / 2 := by nlinarith only [Real.pi_lt_four, hε_milli, hε_pos]
        linarith only [h1, mul_lt_mul_of_pos_right hcoeff hr₀_pos]
      have hlt2 : dist (coordinateToEuclidean (Y' q)) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) ^ 2 < r₀ ^ 2 := by
        rw [hsq, ← sq_abs]; nlinarith only [hz_abs, abs_nonneg (z - z_mid), hr₀_pos]
      nlinarith only [hlt2, dist_nonneg (x := coordinateToEuclidean (Y' q)) (y := coordinateToEuclidean ![y₀.re, y₀.im, 0]), hr₀_pos]
    -- Apply `hSlab` to the thin-slab local disk `U_q`!
    obtain ⟨hKq_inj, hKq_reg⟩ := hSlab M Y' hY'_emb hY'_reg hY'_min U_q r₀ y₀ hUq_open hr₀_pos hy₀_norm
      hUq_disk hY'_fr_Uq hY'_slab_Uq σ₁ σ₂ v₁ v₂ hσ₁_cont hσ₂_cont
      (fun w hw =>
        let hs := hσ_spec w hw
        ⟨hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
         hs.2.2.2.2.2.2.2.1.trans (by linarith only [hε_d₂, hd₂_pos]),
         hs.2.2.2.2.2.2.2.2.trans (by linarith only [hε_d₂, hd₂_pos])⟩)
      hmeet₁ hmeet₂ hconn q hq_Uq hq_dist (hq_Y'_π.symm ▸ hq_bet.1) (hq_Y'_π.symm ▸ hq_bet.2)
    -- Show `K_q = K_V` (since `ball (y₀, 0) r₀` in `Y'` lies strictly inside `ball 0 R_slab` in `Y`)!
    set K_q := connectedComponentIn (U_q ∩ (coordinateToEuclidean ∘ Y') ⁻¹'
      ball (coordinateToEuclidean ![y₀.re, y₀.im, 0]) r₀) q
    set K_V := connectedComponentIn (V ∩ (coordinateToEuclidean ∘ Y') ⁻¹'
      ball (coordinateToEuclidean ![y₀.re, y₀.im, 0]) r₀) q
    have hK_eq : K_q = K_V := by
      apply Subset.antisymm
      · exact connectedComponentIn_mono q (inter_subset_inter_left _ hUq_sub_V)
      · have hKV_conn : IsPreconnected K_V := isPreconnected_connectedComponentIn
        have hqKV : q ∈ K_V := mem_connectedComponentIn ⟨hqV, hq_dist⟩
        have hKV_in_Bslab : K_V ⊆ V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) R_slab := by
          intro m hm
          have hmV := (connectedComponentIn_subset _ _ hm).1
          have hmB : dist (coordinateToEuclidean (Y' m)) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < r₀ :=
            (connectedComponentIn_subset _ _ hm).2
          refine ⟨hmV, ?_⟩
          rw [mem_preimage, Function.comp_apply, mem_ball, dist_zero_right]
          have hnorm_y0 : ‖coordinateToEuclidean ![y₀.re, y₀.im, 0]‖ = ρ := by
            have hsq : ‖coordinateToEuclidean ![y₀.re, y₀.im, 0]‖ ^ 2 = ρ ^ 2 := by
              rw [← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, star_trivial]
              have hyn := congrArg (fun x : ℝ => x ^ 2) hy₀_norm
              rw [Complex.sq_norm, Complex.normSq_apply] at hyn
              simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
              dsimp [r₀] at hyn; nlinarith only [hyn]
            nlinarith only [hsq, norm_nonneg (coordinateToEuclidean ![y₀.re, y₀.im, 0]), hρ_pos]
          have hY_eq : coordinateToEuclidean (Y m) = coordinateToEuclidean (Y' m) + coordinateToEuclidean shift := by
            rw [← map_add]; congr 1; ext j; simp [Y']
          have htri1 := norm_add_le (coordinateToEuclidean (Y' m)) (coordinateToEuclidean shift)
          have htri2 := norm_add_le (coordinateToEuclidean (Y' m) - coordinateToEuclidean ![y₀.re, y₀.im, 0])
            (coordinateToEuclidean ![y₀.re, y₀.im, 0])
          rw [sub_add_cancel] at htri2
          rw [dist_eq_norm] at hmB
          rw [dist_zero_right] at hshift_norm
          rw [hY_eq]
          have hr0_eq : r₀ = ρ / 5 := rfl
          linarith only [htri1, htri2, hmB, hr0_eq, hnorm_y0, hshift_norm, hzmid_le, hρ_Ioo.2, hRslab_in, hh_nonneg]
        have hKV_sub_Uq : K_V ⊆ U_q := hKV_conn.subset_connectedComponentIn hqKV hKV_in_Bslab
        exact hKV_conn.subset_connectedComponentIn hqKV
          (fun m hm => ⟨hKV_sub_Uq hm, (connectedComponentIn_subset _ _ hm).2⟩)
    have hKV_inj : InjOn (spatialGraphProjection 0 1 ∘ Y') K_V := hK_eq ▸ hKq_inj
    have hKV_reg : ∀ p ∈ K_V, Function.Injective
        (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y') ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)) :=
      hK_eq ▸ hKq_reg
    -- Apply `thinSlab_cm1_thmIII24_component_covers_ball` on `V`!
    have hv_small : ∀ w ∈ ball y₀ (r₀ / 2), |v₁ w| < r₀ / 2 ∧ |v₂ w| < r₀ / 2 := by
      intro w hw
      have hw3 : w ∈ ball y₀ (3 * r₀) := ball_subset_ball (by linarith only [hr₀_pos]) hw
      have hlip₁ : |v₁ w - v₁ y₀| ≤ ε * ‖w - y₀‖ := by
        simpa only [Real.norm_eq_abs] using (convex_ball y₀ (3 * r₀)).norm_image_sub_le_of_norm_fderiv_le
          (fun t ht => (hσ_spec t ht).2.2.2.2.2.1.differentiableAt (by simp))
          (fun t ht => (hσ_spec t ht).2.2.2.2.2.2.2.1) hy₀_mem3 hw3
      have hlip₂ : |v₂ w - v₂ y₀| ≤ ε * ‖w - y₀‖ := by
        simpa only [Real.norm_eq_abs] using (convex_ball y₀ (3 * r₀)).norm_image_sub_le_of_norm_fderiv_le
          (fun t ht => (hσ_spec t ht).2.2.2.2.2.2.1.differentiableAt (by simp))
          (fun t ht => (hσ_spec t ht).2.2.2.2.2.2.2.2) hy₀_mem3 hw3
      have hwd : ‖w - y₀‖ < r₀ / 2 := by simpa only [mem_ball, dist_eq_norm] using hw
      have hcoeff : (5 * Real.pi + 1 / 2) * ε < 1 / 2 := by nlinarith only [Real.pi_lt_four, hε_milli, hε_pos]
      have hmul := mul_lt_mul_of_pos_right hcoeff hr₀_pos
      have hεw : ε * ‖w - y₀‖ < (1 / 2) * ε * r₀ := by nlinarith only [hwd, hε_pos]
      exact ⟨by linarith only [abs_sub_abs_le_abs_sub (v₁ w) (v₁ y₀), hlip₁, hεw, hv_y₀_abs.1, hmul],
        by linarith only [abs_sub_abs_le_abs_sub (v₂ w) (v₂ y₀), hlip₂, hεw, hv_y₀_abs.2, hmul]⟩
    obtain ⟨σ, hσ0, hσ_cont, hσ_w⟩ := thinSlab_cm1_thmIII24_component_covers_ball
      hY'_emb hY'_reg openV hV_comp hd₁ hr₀_pos hy₀_norm hY'_fr_V hσ₁_cont hσ₂_cont
      (fun w hw =>
        let hs := hσ_spec w hw
        ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1⟩)
      hv_small hqV hq_Y'_π hq_bet hKV_inj hKV_reg
    have hrad_eq : (1 / 10 : ℝ) * ‖spatialGraphProjection 0 1 (Y q)‖ = r₀ / 2 := by rw [hπq, hy₀_norm]; ring
    have hK_sub_V : K_V ⊆ V := (connectedComponentIn_subset _ _).trans inter_subset_left
    have hloc_part : ∃ σ : ℂ → M,
        σ (spatialGraphProjection 0 1 (Y q)) = q ∧
        ContinuousOn σ (ball (spatialGraphProjection 0 1 (Y q))
          ((1 / 10 : ℝ) * ‖spatialGraphProjection 0 1 (Y q)‖)) ∧
        ∀ w ∈ ball (spatialGraphProjection 0 1 (Y q))
            ((1 / 10 : ℝ) * ‖spatialGraphProjection 0 1 (Y q)‖),
          σ w ∈ V ∧ spatialGraphProjection 0 1 (Y (σ w)) = w ∧
          LocallyInjectiveAt (fun m => spatialGraphProjection 0 1 (Y m)) (σ w) := by
      refine ⟨σ, hπq.symm ▸ hσ0, by rw [hrad_eq, hπq]; exact hσ_cont, fun w hw => ?_⟩
      rw [hrad_eq, hπq] at hw
      obtain ⟨hwK, hwπ, hwloc⟩ := hσ_w w hw
      refine ⟨hK_sub_V hwK, (hY'_π (σ w)).symm.trans hwπ, ?_⟩
      have hfun_eq : (fun m => spatialGraphProjection 0 1 (Y m)) = (fun m => spatialGraphProjection 0 1 (Y' m)) :=
        funext fun m => (hY'_π m).symm
      rwa [hfun_eq]
    have hNV_ne : N_V q 2 ≠ 0 := by
      intro hN2
      have hπq_inj := hKV_reg q (mem_connectedComponentIn ⟨hqV, hq_dist⟩)
      have hπq_surj : Function.Surjective
          (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y') ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)) :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
          (f := (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y') ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)).toLinearMap)).mp hπq_inj
      obtain ⟨hN_norm, d_c, hd_reg, hq_src, hd_orth⟩ := hNV_unit q hqV
      let w_n : ℂ := ⟨N_V q 0, N_V q 1⟩
      have hwn_ne : w_n ≠ 0 := by
        intro hw0
        have h0 : N_V q 0 = 0 := congrArg Complex.re hw0
        have h1 : N_V q 1 = 0 := congrArg Complex.im hw0
        have hsq : ‖N_V q‖ ^ 2 = 0 := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
          simp [star_trivial, dotProduct, Fin.sum_univ_three, h0, h1, hN2]
        rw [hN_norm] at hsq; norm_num at hsq
      obtain ⟨v, hv⟩ := hπq_surj w_n
      let c := chartAt ℂ q
      let z_c := c q
      have hqc : q ∈ c.source := mem_chart_source ℂ q
      have hzc : z_c ∈ c.target := c.map_source hqc
      let k := c.symm.trans d_c
      have hzc_k : z_c ∈ k.source := ⟨hzc, by change c.symm (c q) ∈ d_c.source; rwa [c.left_inv hqc]⟩
      have hk_diff : DifferentiableAt ℝ k z_c :=
        (regularImmersionChart_transition (regular q) hd_reg hzc_k).differentiableAt (by simp)
      have hgerm : Y ∘ c.symm =ᶠ[𝓝 z_c] (Y ∘ d_c.symm) ∘ k := by
        filter_upwards [k.open_source.mem_nhds hzc_k] with w hw
        exact (congrArg Y (d_c.left_inv hw.2)).symm
      have hk_val : k z_c = d_c q := congrArg d_c (c.left_inv hqc)
      have hYc_fd : fderiv ℝ (Y ∘ c.symm) z_c v = fderiv ℝ (Y ∘ d_c.symm) (d_c q) (fderiv ℝ k z_c v) := by
        have h1 : HasFDerivAt (Y ∘ c.symm) ((fderiv ℝ (Y ∘ d_c.symm) (k z_c)).comp (fderiv ℝ k z_c)) z_c :=
          (((hd_reg (k z_c) (hk_val.symm ▸ d_c.map_source hq_src)).1.differentiableAt (by simp)).hasFDerivAt.comp
            z_c hk_diff.hasFDerivAt).congr_of_eventuallyEq hgerm
        rw [h1.fderiv, ContinuousLinearMap.comp_apply, hk_val]
      have horth := hd_orth (fderiv ℝ k z_c v)
      have hcomp_euc : fderiv ℝ (coordinateToEuclidean ∘ Y ∘ d_c.symm) (d_c q) (fderiv ℝ k z_c v) =
          coordinateToEuclidean (fderiv ℝ (Y ∘ c.symm) z_c v) := by
        rw [hYc_fd]
        have hd := (coordinateToEuclidean.hasFDerivAt.comp (d_c q)
          ((hd_reg (d_c q) (d_c.map_source hq_src)).1.differentiableAt (by simp)).hasFDerivAt).fderiv
        change fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ d_c.symm)) (d_c q) _ = _
        rw [hd]; rfl
      rw [hcomp_euc] at horth
      have hπ_same : (spatialGraphProjection 0 1 ∘ Y') ∘ c.symm = spatialGraphProjection 0 1 ∘ (Y ∘ c.symm) :=
        funext fun w => hY'_π (c.symm w)
      rw [hπ_same] at hv
      have hπ_fd : fderiv ℝ (spatialGraphProjection 0 1 ∘ (Y ∘ c.symm)) z_c v =
          spatialGraphProjection 0 1 (fderiv ℝ (Y ∘ c.symm) z_c v) := by
        have hd := ((spatialGraphProjection 0 1).hasFDerivAt.comp z_c
          ((regular q z_c hzc).1.differentiableAt (by simp)).hasFDerivAt).fderiv
        rw [hd]; rfl
      rw [hπ_fd] at hv
      have hv0 : fderiv ℝ (Y ∘ c.symm) z_c v 0 = N_V q 0 := by
        simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, w_n] using congrArg Complex.re hv
      have hv1 : fderiv ℝ (Y ∘ c.symm) z_c v 1 = N_V q 1 := by
        simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, w_n] using congrArg Complex.im hv
      rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
      simp only [star_trivial, dotProduct, Fin.sum_univ_three, coordinateToEuclidean_apply,
        hv0, hv1, hN2, mul_zero, add_zero] at horth
      have hsum_sq : N_V q 0 * N_V q 0 + N_V q 1 * N_V q 1 = 0 := horth
      exact hwn_ne (Complex.ext
        (show w_n.re = 0 by dsimp [w_n]; nlinarith only [hsum_sq, sq_nonneg (N_V q 0), sq_nonneg (N_V q 1)])
        (show w_n.im = 0 by dsimp [w_n]; nlinarith only [hsum_sq, sq_nonneg (N_V q 0), sq_nonneg (N_V q 1)]))
    exact ⟨hloc_part, hNV_ne⟩
  exact ⟨OtherHalfLocalHorizGraph.of_proportional hr_in (by norm_num : (0 : ℝ) < 1 / 10)
    (fun q hqV hqE => (hpoint q hqV hqE).1),
    fun q hqV hqE => (hpoint q hqV hqE).2⟩

/-! ## 2. Uniform local thin-slab sub-disk family & full `(NBA)` discharge on `U_S` -/

/-- Produces a single generic radius `R_slab ∈ ((11/10) r₀, (12/10) r₀)` such that for EVERY
`q ∈ U_S` lying inside `ball 0 R_slab` (in `Y_sh = Y - Y p*` coordinates) and strictly between
`u₁` and `u₂`, the component `U_q := connectedComponentIn (U_S ∩ X_sh⁻¹(ball 0 R_slab)) q` is a
closed minimal disk confined strictly between `u₁` and `u₂` (`|Y_sh m 2| ≤ 14 * d₂ * r₀`). -/
theorem cm1_thmIII24_local_slab_disks
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {pstar : M} {r₀ d₂ : ℝ} (hr₀ : 0 < r₀)
    {y₀ : ℂ} {σ₁ σ₂ : ℂ → M} {u₁ u₂ : ℂ → ℝ}
    (hσ₁_cont : ContinuousOn σ₁ (ball y₀ (3 * r₀)))
    (hσ₂_cont : ContinuousOn σ₂ (ball y₀ (3 * r₀)))
    (hσ_spec : ∀ w ∈ ball y₀ (3 * r₀),
      Y (σ₁ w) = euclideanGraph u₁ w ∧ Y (σ₂ w) = euclideanGraph u₂ w ∧
      u₁ w < u₂ w ∧ ContDiffAt ℝ ∞ u₁ w ∧ ContDiffAt ℝ ∞ u₂ w)
    (hu_bd : ∀ w ∈ ball y₀ (3 * r₀), |u₁ w| < 7 * d₂ * r₀ ∧ |u₂ w| < 7 * d₂ * r₀)
    (hp_rad : ‖spatialGraphProjection 0 1 (Y pstar) - y₀‖ < (3 / 2 : ℝ) * r₀)
    (hp_lo : u₁ (spatialGraphProjection 0 1 (Y pstar)) < Y pstar 2)
    (hp_hi : Y pstar 2 < u₂ (spatialGraphProjection 0 1 (Y pstar)))
    {U_S : Set M} (hUS_open : IsOpen U_S)
    (hUS_disk : ∃ D_S : closedBall (0 : ℂ) 1 ≃ₜ closure U_S, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D_S z).1 ∈ U_S)
    (hUS_fr : ∀ m ∈ frontier U_S, (12 / 10 : ℝ) * r₀ < dist (coordinateToEuclidean (Y m - Y pstar)) (0 : 𝔼)) :
    let Y_sh : M → Fin 3 → ℝ := fun m => Y m - Y pstar
    ∃ R_slab ∈ Ioo ((11 / 10 : ℝ) * r₀) ((12 / 10 : ℝ) * r₀),
      ∀ q ∈ U_S, coordinateToEuclidean (Y_sh q) ∈ ball (0 : 𝔼) R_slab →
        u₁ (spatialGraphProjection 0 1 (Y q)) < Y q 2 →
        Y q 2 < u₂ (spatialGraphProjection 0 1 (Y q)) →
        let U_q := connectedComponentIn (U_S ∩ (coordinateToEuclidean ∘ Y_sh) ⁻¹' ball (0 : 𝔼) R_slab) q
        IsOpen U_q ∧
        (∃ D_q : closedBall (0 : ℂ) 1 ≃ₜ closure U_q, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D_q z).1 ∈ U_q) ∧
        (∀ m ∈ frontier U_q, R_slab ≤ dist (coordinateToEuclidean (Y_sh m)) 0) ∧
        (∀ m ∈ U_q, |Y_sh m 2| ≤ 14 * d₂ * r₀) := by
  classical
  let Y_sh : M → Fin 3 → ℝ := fun m => Y m - Y pstar
  have instSC : SecondCountableTopology M := embedded.isEmbedding.secondCountableTopology
  have hYsh_dil : Y_sh = fun q => (1 : ℝ) • (Y q - Y pstar) := by funext q; simp [Y_sh]
  have hYsh_emb : IsClosedEmbedding Y_sh := (Homeomorph.subRight (Y pstar)).isClosedEmbedding.comp embedded
  have hYsh_reg : ∀ q, RegularImmersionChart Y_sh (chartAt ℂ q) := fun q => by
    rw [hYsh_dil]; exact regular_chart_positive_dilation (regular q) zero_lt_one (Y pstar)
  have hYsh_min : ∀ q, coordinateMeanCurvature (Y_sh ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0 := fun q => by
    have hcomp : Y_sh ∘ (chartAt ℂ q).symm = fun w => (1 : ℝ) • ((Y ∘ (chartAt ℂ q).symm) w - Y pstar) := by
      funext w; simp [Y_sh]
    rw [hcomp]; exact coordinate_minimal_dilation_translation one_ne_zero (Y pstar) (minimal q)
  have hp_z_abs : |Y pstar 2| < 7 * d₂ * r₀ := by
    have hmem : spatialGraphProjection 0 1 (Y pstar) ∈ ball y₀ (3 * r₀) := by
      rw [mem_ball, dist_eq_norm]; linarith only [hp_rad, hr₀]
    have hb := hu_bd _ hmem
    rw [abs_lt]; exact ⟨by linarith only [(abs_lt.mp hb.1).1, hp_lo], by linarith only [(abs_lt.mp hb.2).2, hp_hi]⟩
  obtain ⟨D_S, hDS⟩ := hUS_disk
  obtain ⟨R_slab, hRslab_Ioo, _, hRslab_comp⟩ :=
    @thin_slab_transverse_subball_closed_disk_generic M _ _ instSC _ Y_sh
      hYsh_emb.continuous hYsh_reg hYsh_min U_S hUS_open D_S hDS (0 : 𝔼)
      ((11 / 10 : ℝ) * r₀) ((12 / 10 : ℝ) * r₀) (by positivity) (by linarith only [hr₀]) hUS_fr
  refine ⟨R_slab, hRslab_Ioo, ?_⟩
  intro q hq_US hq_ball hq_lo hq_hi
  set U_q : Set M := connectedComponentIn (U_S ∩ (coordinateToEuclidean ∘ Y_sh) ⁻¹' ball (0 : 𝔼) R_slab) q
  obtain ⟨hUq_open, hq_Uq, _, _, hUq_maps, hUq_fr, hUq_disk⟩ := hRslab_comp q hq_US hq_ball
  refine ⟨hUq_open, hUq_disk, fun m hm => (mem_sphere.mp (hUq_fr m hm)).ge, ?_⟩
  have hUq_rad : ∀ m ∈ U_q, ‖spatialGraphProjection 0 1 (Y m) - y₀‖ < 3 * r₀ := by
    intro m hm
    have hball : ‖coordinateToEuclidean (Y_sh m)‖ < R_slab := by
      simpa [mem_ball, dist_zero_right] using hUq_maps hm
    have hproj : ‖spatialGraphProjection 0 1 (Y m) - spatialGraphProjection 0 1 (Y pstar)‖ ≤
        ‖coordinateToEuclidean (Y_sh m)‖ := by
      rw [← map_sub]; exact horizontal_complex_projection_norm_le (Y_sh m)
    have htri := norm_add_le (spatialGraphProjection 0 1 (Y m) - spatialGraphProjection 0 1 (Y pstar))
      (spatialGraphProjection 0 1 (Y pstar) - y₀)
    rw [sub_add_sub_cancel] at htri
    linarith only [htri, hproj, hball, hRslab_Ioo.2, hp_rad, hr₀]
  have hσ₁_open : IsOpen (σ₁ '' ball y₀ (3 * r₀)) :=
    thinSlab_smooth_graph_image_isOpen embedded regular hσ₁_cont
      (fun w hw => ⟨(hσ_spec w hw).1, (hσ_spec w hw).2.2.2.1⟩)
  have hσ₂_open : IsOpen (σ₂ '' ball y₀ (3 * r₀)) :=
    thinSlab_smooth_graph_image_isOpen embedded regular hσ₂_cont
      (fun w hw => ⟨(hσ_spec w hw).2.1, (hσ_spec w hw).2.2.2.2⟩)
  have hu₁_cont : ContinuousOn u₁ (ball y₀ (3 * r₀)) := fun w hw =>
    (hσ_spec w hw).2.2.2.1.continuousAt.continuousWithinAt
  have hu₂_cont : ContinuousOn u₂ (ball y₀ (3 * r₀)) := fun w hw =>
    (hσ_spec w hw).2.2.2.2.continuousAt.continuousWithinAt
  have hUq_conn : IsPreconnected U_q := isPreconnected_connectedComponentIn
  have hπY_cont : Continuous (spatialGraphProjection 0 1 ∘ Y) :=
    (spatialGraphProjection 0 1).continuous.comp embedded.continuous
  have hUq_maps3 : MapsTo (spatialGraphProjection 0 1 ∘ Y) U_q (ball y₀ (3 * r₀)) := fun m hm => by
    rw [mem_ball, dist_eq_norm]; exact hUq_rad m hm
  have hUq_disj1 : ∀ m ∈ U_q, Y m 2 ≠ u₁ (spatialGraphProjection 0 1 (Y m)) := by
    have hsub_open : IsOpen (U_q ∩ σ₁ '' ball y₀ (3 * r₀)) := hUq_open.inter hσ₁_open
    have hdiff_open : IsOpen (U_q \ σ₁ '' ball y₀ (3 * r₀)) := by
      have heq : U_q \ σ₁ '' ball y₀ (3 * r₀) =
          U_q ∩ (fun m => Y m 2 - u₁ (spatialGraphProjection 0 1 (Y m))) ⁻¹' {0}ᶜ := by
        ext m; constructor
        · rintro ⟨hmU, hmNot⟩
          refine ⟨hmU, fun h0 => hmNot ⟨spatialGraphProjection 0 1 (Y m), hUq_maps3 hmU, ?_⟩⟩
          apply embedded.injective
          have hY1 : Y (σ₁ (spatialGraphProjection 0 1 (Y m))) = euclideanGraph u₁ (spatialGraphProjection 0 1 (Y m)) :=
            (hσ_spec _ (hUq_maps3 hmU)).1
          rw [hY1]
          ext j; fin_cases j
          · simp [euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
          · simp [euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
          · exact (sub_eq_zero.mp h0).symm
        · rintro ⟨hmU, hne⟩
          refine ⟨hmU, ?_⟩
          rintro ⟨w, hw, rfl⟩
          have hY1 := (hσ_spec w hw).1
          have hπ1 : spatialGraphProjection 0 1 (Y (σ₁ w)) = w := by
            rw [hY1]; apply Complex.ext <;> simp [spatialGraphProjection, euclideanGraph, Complex.equivRealProdCLM_symm_apply]
          exact hne (by change Y (σ₁ w) 2 - u₁ (spatialGraphProjection 0 1 (Y (σ₁ w))) = 0; rw [hπ1, hY1]; simp [euclideanGraph])
      rw [heq]
      exact (((continuous_apply 2).comp embedded.continuous).continuousOn.sub
        (hu₁_cont.comp hπY_cont.continuousOn hUq_maps3)).isOpen_inter_preimage hUq_open isOpen_compl_singleton
    intro m hm hEq
    have hm1 : m ∈ σ₁ '' ball y₀ (3 * r₀) := by
      refine ⟨spatialGraphProjection 0 1 (Y m), hUq_maps3 hm, embedded.injective ?_⟩
      have hY1 : Y (σ₁ (spatialGraphProjection 0 1 (Y m))) = euclideanGraph u₁ (spatialGraphProjection 0 1 (Y m)) :=
        (hσ_spec _ (hUq_maps3 hm)).1
      rw [hY1]
      ext j; fin_cases j
      · simp [euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
      · simp [euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
      · exact hEq.symm
    have hqNot : q ∉ σ₁ '' ball y₀ (3 * r₀) := by
      rintro ⟨w, hw, hqw⟩
      have hY1 := (hσ_spec w hw).1
      have hπ1 : spatialGraphProjection 0 1 (Y q) = w := by
        rw [← hqw, hY1]; apply Complex.ext <;> simp [spatialGraphProjection, euclideanGraph, Complex.equivRealProdCLM_symm_apply]
      have hYq2 : Y q 2 = u₁ w := by rw [← hqw, hY1]; rfl
      rw [hπ1] at hq_lo; linarith only [hq_lo, hYq2]
    obtain ⟨z, _, hz1, hz2⟩ := hUq_conn _ _ hsub_open hdiff_open
      (fun x hx => by by_cases hx1 : x ∈ σ₁ '' ball y₀ (3 * r₀); exact Or.inl ⟨hx, hx1⟩; exact Or.inr ⟨hx, hx1⟩)
      ⟨m, hm, hm, hm1⟩ ⟨q, hq_Uq, hq_Uq, hqNot⟩
    exact hz2.2 hz1.2
  have hUq_disj2 : ∀ m ∈ U_q, Y m 2 ≠ u₂ (spatialGraphProjection 0 1 (Y m)) := by
    have hsub_open : IsOpen (U_q ∩ σ₂ '' ball y₀ (3 * r₀)) := hUq_open.inter hσ₂_open
    have hdiff_open : IsOpen (U_q \ σ₂ '' ball y₀ (3 * r₀)) := by
      have heq : U_q \ σ₂ '' ball y₀ (3 * r₀) =
          U_q ∩ (fun m => u₂ (spatialGraphProjection 0 1 (Y m)) - Y m 2) ⁻¹' {0}ᶜ := by
        ext m; constructor
        · rintro ⟨hmU, hmNot⟩
          refine ⟨hmU, fun h0 => hmNot ⟨spatialGraphProjection 0 1 (Y m), hUq_maps3 hmU, ?_⟩⟩
          apply embedded.injective
          have hY2 : Y (σ₂ (spatialGraphProjection 0 1 (Y m))) = euclideanGraph u₂ (spatialGraphProjection 0 1 (Y m)) :=
            (hσ_spec _ (hUq_maps3 hmU)).2.1
          rw [hY2]
          ext j; fin_cases j
          · simp [euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
          · simp [euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
          · exact sub_eq_zero.mp h0
        · rintro ⟨hmU, hne⟩
          refine ⟨hmU, ?_⟩
          rintro ⟨w, hw, rfl⟩
          have hY2 := (hσ_spec w hw).2.1
          have hπ2 : spatialGraphProjection 0 1 (Y (σ₂ w)) = w := by
            rw [hY2]; apply Complex.ext <;> simp [spatialGraphProjection, euclideanGraph, Complex.equivRealProdCLM_symm_apply]
          exact hne (by change u₂ (spatialGraphProjection 0 1 (Y (σ₂ w))) - Y (σ₂ w) 2 = 0; rw [hπ2, hY2]; simp [euclideanGraph])
      rw [heq]
      exact ((hu₂_cont.comp hπY_cont.continuousOn hUq_maps3).sub
        ((continuous_apply 2).comp embedded.continuous).continuousOn).isOpen_inter_preimage hUq_open isOpen_compl_singleton
    intro m hm hEq
    have hm2 : m ∈ σ₂ '' ball y₀ (3 * r₀) := by
      refine ⟨spatialGraphProjection 0 1 (Y m), hUq_maps3 hm, embedded.injective ?_⟩
      have hY2 : Y (σ₂ (spatialGraphProjection 0 1 (Y m))) = euclideanGraph u₂ (spatialGraphProjection 0 1 (Y m)) :=
        (hσ_spec _ (hUq_maps3 hm)).2.1
      rw [hY2]
      ext j; fin_cases j
      · simp [euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
      · simp [euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
      · exact hEq.symm
    have hqNot : q ∉ σ₂ '' ball y₀ (3 * r₀) := by
      rintro ⟨w, hw, hqw⟩
      have hY2 := (hσ_spec w hw).2.1
      have hπ2 : spatialGraphProjection 0 1 (Y q) = w := by
        rw [← hqw, hY2]; apply Complex.ext <;> simp [spatialGraphProjection, euclideanGraph, Complex.equivRealProdCLM_symm_apply]
      have hYq2 : Y q 2 = u₂ w := by rw [← hqw, hY2]; rfl
      rw [hπ2] at hq_hi; linarith only [hq_hi, hYq2]
    obtain ⟨z, _, hz1, hz2⟩ := hUq_conn _ _ hsub_open hdiff_open
      (fun x hx => by by_cases hx2 : x ∈ σ₂ '' ball y₀ (3 * r₀); exact Or.inl ⟨hx, hx2⟩; exact Or.inr ⟨hx, hx2⟩)
      ⟨m, hm, hm, hm2⟩ ⟨q, hq_Uq, hq_Uq, hqNot⟩
    exact hz2.2 hz1.2
  intro m hm
  have hm_bet : u₁ (spatialGraphProjection 0 1 (Y m)) < Y m 2 ∧ Y m 2 < u₂ (spatialGraphProjection 0 1 (Y m)) := by
    let f1 : M → ℝ := fun x => Y x 2 - u₁ (spatialGraphProjection 0 1 (Y x))
    let f2 : M → ℝ := fun x => u₂ (spatialGraphProjection 0 1 (Y x)) - Y x 2
    have hf1_c : ContinuousOn f1 U_q :=
      ((continuous_apply 2).comp embedded.continuous).continuousOn.sub (hu₁_cont.comp hπY_cont.continuousOn hUq_maps3)
    have hf2_c : ContinuousOn f2 U_q :=
      (hu₂_cont.comp hπY_cont.continuousOn hUq_maps3).sub ((continuous_apply 2).comp embedded.continuous).continuousOn
    constructor
    · by_contra hle; push Not at hle
      have hlt : f1 m < 0 := lt_of_le_of_ne (by dsimp [f1]; linarith only [hle])
        (fun h0 => hUq_disj1 m hm (sub_eq_zero.mp h0))
      obtain ⟨z, hz, hz0⟩ := (hUq_conn.image f1 hf1_c).Icc_subset ⟨m, hm, rfl⟩ ⟨q, hq_Uq, rfl⟩
        ⟨hlt.le, by dsimp [f1]; linarith only [hq_lo]⟩
      exact hUq_disj1 z hz (sub_eq_zero.mp hz0)
    · by_contra hle; push Not at hle
      have hlt : f2 m < 0 := lt_of_le_of_ne (by dsimp [f2]; linarith only [hle])
        (fun h0 => hUq_disj2 m hm (sub_eq_zero.mp h0).symm)
      obtain ⟨z, hz, hz0⟩ := (hUq_conn.image f2 hf2_c).Icc_subset ⟨m, hm, rfl⟩ ⟨q, hq_Uq, rfl⟩
        ⟨hlt.le, by dsimp [f2]; linarith only [hq_hi]⟩
      exact hUq_disj2 z hz (sub_eq_zero.mp hz0).symm
  have hb := hu_bd _ (hUq_maps3 hm)
  dsimp only [Function.comp_apply] at hb
  have hm_abs : |Y m 2| < 7 * d₂ * r₀ := by
    rw [abs_lt]; exact ⟨by linarith only [(abs_lt.mp hb.1).1, hm_bet.1], by linarith only [(abs_lt.mp hb.2).2, hm_bet.2]⟩
  change |Y m 2 - Y pstar 2| ≤ 14 * d₂ * r₀
  linarith only [abs_sub (Y m 2) (Y pstar 2), hm_abs, hp_z_abs]

private lemma cm1_thmIII24_sheet_dichotomy {s : ℕ → ℝ} {M : ℕ} (hM : 1 ≤ M)
    {z : ℝ} (hlo : s (M + 1) < z) (hhi : z < s 1) :
    (∃ k : ℕ, 2 ≤ k ∧ k ≤ M ∧ z = s k) ∨
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ M ∧ s (k + 1) < z ∧ z < s k) := by
  induction M with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; exact Or.inr ⟨1, le_rfl, le_rfl, hlo, hhi⟩
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      rcases lt_trichotomy z (s (m + 1)) with hlt | heq | hgt
      · exact Or.inr ⟨m + 1, by omega, le_rfl, hlo, hlt⟩
      · exact Or.inl ⟨m + 1, by omega, le_rfl, heq⟩
      · rcases ih hm1 hgt with ⟨k, hk1, hk2, hzk⟩ | ⟨k, hk1, hk2, h1, h2⟩
        · exact Or.inl ⟨k, hk1, by omega, hzk⟩
        · exact Or.inr ⟨k, hk1, by omega, h1, h2⟩

/-- **Full non-circular `(NBA)` discharge on `U_S` for `CM1ThmIII24`**:
combines `cm1_thmIII24_local_slab_disks`, `cm1_thmIII24_slab_local_horiz_graph`,
`cm1_nodal_avoids_between_sheets_caseA`, and `cm1_nodal_avoids_between_sheets_caseB` to discharge
the between-sheets nodal-avoidance hypothesis `hNBA_between` on `U_S` directly from `hSlab`. -/
theorem cm1_thmIII24_nba_of_slab
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {pstar : M} {r₀ d₂ : ℝ} (hr₀ : 0 < r₀) (hd₂_pos : 0 < d₂)
    {y₀ : ℂ} {σ₁ σ₂ : ℂ → M} {u₁ u₂ : ℂ → ℝ}
    (hσ₁_cont : ContinuousOn σ₁ (ball y₀ (3 * r₀)))
    (hσ₂_cont : ContinuousOn σ₂ (ball y₀ (3 * r₀)))
    (hσ_spec : ∀ w ∈ ball y₀ (3 * r₀),
      Y (σ₁ w) = euclideanGraph u₁ w ∧ Y (σ₂ w) = euclideanGraph u₂ w ∧
      u₁ w < u₂ w ∧ ContDiffAt ℝ ∞ u₁ w ∧ ContDiffAt ℝ ∞ u₂ w)
    (hu_bd : ∀ w ∈ ball y₀ (3 * r₀), |u₁ w| < 7 * d₂ * r₀ ∧ |u₂ w| < 7 * d₂ * r₀)
    (hp_rad : ‖spatialGraphProjection 0 1 (Y pstar) - y₀‖ < (3 / 2 : ℝ) * r₀)
    (hp_lo : u₁ (spatialGraphProjection 0 1 (Y pstar)) < Y pstar 2)
    (hp_hi : Y pstar 2 < u₂ (spatialGraphProjection 0 1 (Y pstar)))
    {U_S : Set M} (hUS_open : IsOpen U_S)
    (hUS_disk : ∃ D_S : closedBall (0 : ℂ) 1 ≃ₜ closure U_S, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D_S z).1 ∈ U_S)
    (hUS_fr : ∀ m ∈ frontier U_S, (12 / 10 : ℝ) * r₀ < dist (coordinateToEuclidean (Y m - Y pstar)) (0 : 𝔼))
    {Ψ_g : ℂ → M} {u_g : ℂ → ℝ} {r_g_in r_g_out : ℝ} {N₁ : ℕ} {ε_g : ℝ}
    (hN₁ : 1 ≤ N₁) (hrg_pos : 0 < r_g_in) (hε_pos : 0 < ε_g) (hε_epsS : ε_g ≤ otherHalfEpsS)
    (mg : AlmostFlatMultigraph (fun m => Y m - Y pstar) (surfaceCurvatureScale (fun m => Y m - Y pstar))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r_g_in r_g_out (-Real.pi) (N₁ + 8) ε_g)
    (hΨ_US : ∀ w ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N₁ + 8), Ψ_g w ∈ U_S)
    (hΨ_bet : ∀ w ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N₁ + 8),
      u₁ (spatialGraphProjection 0 1 (Y (Ψ_g w))) < Y (Ψ_g w) 2 ∧
      Y (Ψ_g w) 2 < u₂ (spatialGraphProjection 0 1 (Y (Ψ_g w))) ∧
      |u_g w| ≤ 14 * d₂ * r₀)
    (hΨ_inj : InjOn Ψ_g (almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N₁ + 8)))
    (hdec : ∀ w ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N₁ + 8),
      w + logarithmicGraphStep ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N₁ + 8) →
      u_g (w + logarithmicGraphStep) < u_g w)
    {r₀_nba r_box x_P r_out_nba : ℝ}
    (hr₀_margin : r_g_in < (2 / 5 : ℝ) * r₀_nba)
    (hr_conn_box : otherHalfCs * r₀_nba < r_box)
    (hx_P : r_box < x_P)
    (hrout_margin : (8 / 5 : ℝ) * r_out_nba < r_g_out)
    (hcone : ∀ w ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N₁ + 8), |u_g w| ≤ r₀_nba)
    {d₁_s d₂_s β_s : ℝ} (hd₁_s : 8 ≤ d₁_s) (hd₂_s : 0 < d₂_s) (hβ_s : 0 < β_s)
    (hε_d₂s : ε_g ≤ d₂_s / 100)
    (hSlab_rad : (6 / 5 : ℝ) * r_out_nba + 28 * d₂ * r₀ < (11 / 10 : ℝ) * r₀)
    (hSlab_fr : (d₁_s / 5 : ℝ) * r_out_nba + 14 * d₂ * r₀ ≤ (11 / 10 : ℝ) * r₀)
    (hSlab_beta : 28 * d₂ * r₀ ≤ β_s * (r₀_nba / 5))
    (hSlab : ∀ (M' : Type) [TopologicalSpace M'] [T2Space M'] [ChartedSpace ℂ M']
      [IsManifold 𝓘(ℝ,ℂ) ∞ M'] (Y' : M' → Fin 3 → ℝ),
      IsClosedEmbedding Y' →
      (∀ q, RegularImmersionChart Y' (chartAt ℂ q)) →
      (∀ q, coordinateMeanCurvature (Y' ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0) →
      ∀ (U : Set M') (r₀ : ℝ) (y₀ : ℂ),
        IsOpen U → 0 < r₀ → ‖y₀‖ = 5 * r₀ →
        (∃ D : closedBall (0 : ℂ) 1 ≃ₜ closure U, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D z).1 ∈ U) →
        (∀ q ∈ frontier U, d₁_s * r₀ ≤ dist (coordinateToEuclidean (Y' q)) 0) →
        (∀ q ∈ U, |Y' q 2| ≤ β_s * r₀) →
        ∀ (σ₁ σ₂ : ℂ → M') (v₁ v₂ : ℂ → ℝ),
          ContinuousOn σ₁ (ball y₀ (3 * r₀)) → ContinuousOn σ₂ (ball y₀ (3 * r₀)) →
          (∀ w ∈ ball y₀ (3 * r₀),
            Y' (σ₁ w) = euclideanGraph v₁ w ∧ Y' (σ₂ w) = euclideanGraph v₂ w ∧
            v₁ w < v₂ w ∧
            ContDiffAt ℝ ∞ v₁ w ∧ ContDiffAt ℝ ∞ v₂ w ∧
            ‖fderiv ℝ v₁ w‖ ≤ d₂_s ∧ ‖fderiv ℝ v₂ w‖ ≤ d₂_s) →
          (∃ w₁ ∈ ball y₀ (3 * r₀),
            dist (coordinateToEuclidean (Y' (σ₁ w₁))) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < d₂_s * r₀) →
          (∃ w₂ ∈ ball y₀ (3 * r₀),
            dist (coordinateToEuclidean (Y' (σ₂ w₂))) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < d₂_s * r₀) →
          (∃ p₁ ∈ σ₁ '' ball y₀ (3 * r₀), ∃ p₂ ∈ σ₂ '' ball y₀ (3 * r₀),
            JoinedIn ((coordinateToEuclidean ∘ Y') ⁻¹' ball (0 : 𝔼) (3 * r₀)) p₁ p₂) →
          ∀ q ∈ U,
            dist (coordinateToEuclidean (Y' q)) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < r₀ →
            v₁ (spatialGraphProjection 0 1 (Y' q)) < Y' q 2 →
            Y' q 2 < v₂ (spatialGraphProjection 0 1 (Y' q)) →
            let K := connectedComponentIn
              (U ∩ (coordinateToEuclidean ∘ Y') ⁻¹'
                ball (coordinateToEuclidean ![y₀.re, y₀.im, 0]) r₀) q
            InjOn (spatialGraphProjection 0 1 ∘ Y') K ∧
            ∀ p ∈ K, Function.Injective
              (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y') ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p))) :
    let Y_sh : M → Fin 3 → ℝ := fun m => Y m - Y pstar
    let y_t := Ψ_g ((Real.log x_P : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I)
    let y_b := Ψ_g ((Real.log x_P : ℂ) + ((2 * ((N₁ + 5 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) * I)
    let N_x := {m ∈ closure U_S | Y_sh m 0 = x_P}
    ∀ q ∈ connectedComponentIn N_x y_t ∪ connectedComponentIn N_x y_b,
      ‖spatialGraphProjection 0 1 (Y_sh q)‖ < r_out_nba →
      let ρ_q := ‖spatialGraphProjection 0 1 (Y_sh q)‖
      let α_q := Complex.arg (spatialGraphProjection 0 1 (Y_sh q))
      ¬ (u_g ((Real.log ρ_q : ℂ) + ((2 * ((N₁ + 5 : ℕ) : ℝ) * Real.pi + α_q : ℝ) : ℂ) * I) < Y_sh q 2 ∧
         Y_sh q 2 < u_g ((Real.log ρ_q : ℂ) + ((2 * Real.pi + α_q : ℝ) : ℂ) * I)) := by
  intro Y_sh y_t y_b N_x q hq_comp hq_rad ρ_q α_q ⟨hq_lo_all, hq_hi_all⟩
  have hYsh_dil : Y_sh = fun q => (1 : ℝ) • (Y q - Y pstar) := by funext q; simp [Y_sh]
  have hYsh_emb : IsClosedEmbedding Y_sh := (Homeomorph.subRight (Y pstar)).isClosedEmbedding.comp embedded
  have hYsh_reg : ∀ q, RegularImmersionChart Y_sh (chartAt ℂ q) := fun q => by
    rw [hYsh_dil]; exact regular_chart_positive_dilation (regular q) zero_lt_one (Y pstar)
  have hYsh_min : ∀ q, coordinateMeanCurvature (Y_sh ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0 := fun q => by
    have hcomp : Y_sh ∘ (chartAt ℂ q).symm = fun w => (1 : ℝ) • ((Y ∘ (chartAt ℂ q).symm) w - Y pstar) := by
      funext w; simp [Y_sh]
    rw [hcomp]; exact coordinate_minimal_dilation_translation one_ne_zero (Y pstar) (minimal q)
  have hr₀_pos : 0 < r₀_nba := by linarith only [hrg_pos, hr₀_margin]
  have hr₀_in : r_g_in < r₀_nba := by linarith only [hr₀_margin, hr₀_pos]
  have hCs_gt3 : 3 < otherHalfCs := by
    unfold otherHalfCs; have hC := universalStableCurvatureConstant_ge_one; linarith only [hC]
  have hr_box_pos : 0 < r_box := by nlinarith only [hCs_gt3, hr₀_pos, hr_conn_box]
  have hxP_pos : 0 < x_P := hr_box_pos.trans hx_P
  have hN1_r : (1 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN₁
  have hN18_cast : ((N₁ + 8 : ℕ) : ℝ) = (N₁ : ℝ) + 8 := by push_cast; ring
  have hq_Nx : q ∈ N_x := by
    rcases hq_comp with h | h
    · exact connectedComponentIn_subset N_x _ h
    · exact connectedComponentIn_subset N_x _ h
  have hxP_le_ρq : x_P ≤ ρ_q := by
    have hre : (spatialGraphProjection 0 1 (Y_sh q)).re = x_P := hq_Nx.2
    exact hre ▸ Complex.re_le_norm _
  have hrout_pos : 0 < r_out_nba := lt_of_lt_of_le hxP_pos (hxP_le_ρq.trans hq_rad.le)
  have hrout_lt : r_out_nba < r_g_out := by linarith only [hrout_margin, hrout_pos]
  let s : ℕ → ℝ := fun k => u_g ((Real.log ρ_q : ℂ) + ((2 * (k : ℝ) * Real.pi + α_q : ℝ) : ℂ) * I)
  have hhi1 : Y_sh q 2 < s 1 := by simpa [s] using hq_hi_all
  have hlo1 : s ((N₁ + 4) + 1) < Y_sh q 2 := by simpa [s, Nat.add_assoc] using hq_lo_all
  rcases cm1_thmIII24_sheet_dichotomy (s := s) (M := N₁ + 4) (by omega) hlo1 hhi1 with
    ⟨k, hk_lo, hk_hi, hzk⟩ | ⟨k, hk_lo, hk_hi, hzk_lo, hzk_hi⟩
  · exact cm1_nodal_avoids_between_sheets_caseA hYsh_emb hYsh_reg hYsh_min hUS_open hUS_disk hN₁ hrg_pos
      mg hΨ_US hΨ_inj (by nlinarith only [hr₀_in, hr_conn_box, hCs_gt3, hr₀_pos]) hx_P hrout_lt
      hq_comp hq_rad hk_lo hk_hi hzk
  · obtain ⟨R_slab, hRslab_Ioo, hRslab_disks⟩ := cm1_thmIII24_local_slab_disks embedded regular minimal hr₀
      hσ₁_cont hσ₂_cont hσ_spec hu_bd hp_rad hp_lo hp_hi hUS_open hUS_disk hUS_fr
    obtain ⟨D_S, hDS⟩ := hUS_disk
    let N_V : M → 𝔼 := fun m => euclideanUnitChartNormal (Y_sh ∘ (chartAt ℂ m).symm) ((chartAt ℂ m) m)
    have hNV_unit : ∀ m ∈ U_S, TubeUnitNormalAt Y_sh m (N_V m) := fun m _ =>
      tubeUnitNormalAt_chart (hYsh_reg m) (mem_chart_source ℂ m)
    have hε_milli : ε_g ≤ 1 / 1000 := hε_epsS.trans (by unfold otherHalfEpsS; norm_num)
    let u : ℝ × ℝ → ℝ := fun x => u_g ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)
    have hLocal_disk : ∀ m ∈ U_S, Y_sh m ∈ otherHalfBandSpace r₀_nba r_out_nba
          (Real.pi / 2) ((2 * (N₁ : ℝ) + 10) * Real.pi + Real.pi / 2) u →
        let U_q := connectedComponentIn (U_S ∩ (coordinateToEuclidean ∘ Y_sh) ⁻¹' ball (0 : 𝔼) R_slab) m
        IsOpen U_q ∧
        (∃ D_q : closedBall (0 : ℂ) 1 ≃ₜ closure U_q, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D_q z).1 ∈ U_q) ∧
        (∀ x ∈ frontier U_q, R_slab ≤ dist (coordinateToEuclidean (Y_sh x)) 0) ∧
        (∀ x ∈ U_q, |Y_sh x 2| ≤ 14 * d₂ * r₀) := by
      intro m hm_US hmE
      obtain ⟨⟨ρ_m, φ_m, z_m⟩, ⟨hρm_Ioo, hφm_Ioo, hzm_lo, hzm_hi⟩, hYm_eq⟩ := hmE
      have hρm_pos : 0 < ρ_m := hr₀_pos.trans hρm_Ioo.1
      set w_top : ℂ := (Real.log ρ_m : ℂ) + (φ_m : ℂ) * I
      set w_bot : ℂ := (Real.log ρ_m : ℂ) + ((φ_m + 2 * Real.pi : ℝ) : ℂ) * I
      have hwtop_in : w_top ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N₁ + 8) :=
        ⟨by simp only [w_top, add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, mul_zero, zero_mul, sub_zero, add_zero]
            exact Real.log_lt_log hrg_pos (hr₀_in.trans hρm_Ioo.1),
         by simp only [w_top, add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, mul_zero, zero_mul, sub_zero, add_zero]
            exact Real.log_lt_log hρm_pos (hρm_Ioo.2.trans hrout_lt),
         by simp [w_top]; linarith only [hφm_Ioo.1, Real.pi_pos],
         by simp [w_top]; nlinarith only [hφm_Ioo.2, Real.pi_pos]⟩
      have hwbot_in : w_bot ∈ almostFlatLogRegion r_g_in r_g_out (-Real.pi) (N₁ + 8) :=
        ⟨by simp only [w_bot, add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, mul_zero, zero_mul, sub_zero, add_zero]
            exact Real.log_lt_log hrg_pos (hr₀_in.trans hρm_Ioo.1),
         by simp only [w_bot, add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, mul_zero, zero_mul, sub_zero, add_zero]
            exact Real.log_lt_log hρm_pos (hρm_Ioo.2.trans hrout_lt),
         by simp [w_bot]; linarith only [hφm_Ioo.1, Real.pi_pos],
         by simp [w_bot]; nlinarith only [hφm_Ioo.2, Real.pi_pos]⟩
      have hgr_top : Y_sh (Ψ_g w_top) = logarithmicGraph u_g w_top := mg.graph w_top hwtop_in
      have hgr_bot : Y_sh (Ψ_g w_bot) = logarithmicGraph u_g w_bot := mg.graph w_bot hwbot_in
      have hπ_top : spatialGraphProjection 0 1 (Y (Ψ_g w_top)) = spatialGraphProjection 0 1 (Y m) := by
        have h1 : spatialGraphProjection 0 1 (Y_sh (Ψ_g w_top)) = spatialGraphProjection 0 1 (Y_sh m) := by
          rw [hgr_top, ← hYm_eq, spatialGraphProjection_otherHalfBandMap]
          have hexp : Complex.exp w_top = (ρ_m : ℂ) * Complex.exp ((φ_m : ℂ) * I) := by
            dsimp [w_top]; rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρm_pos]
          rw [← hexp]; apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph, Complex.equivRealProdCLM_symm_apply]
        have hsub : ∀ x : M, spatialGraphProjection 0 1 (Y_sh x) =
            spatialGraphProjection 0 1 (Y x) - spatialGraphProjection 0 1 (Y pstar) := fun x => map_sub _ _ _
        rw [hsub, hsub] at h1; exact sub_left_inj.mp h1
      have hπ_bot : spatialGraphProjection 0 1 (Y (Ψ_g w_bot)) = spatialGraphProjection 0 1 (Y m) := by
        have h1 : spatialGraphProjection 0 1 (Y_sh (Ψ_g w_bot)) = spatialGraphProjection 0 1 (Y_sh m) := by
          rw [hgr_bot, ← hYm_eq, spatialGraphProjection_otherHalfBandMap]
          have hexp : Complex.exp w_bot = (ρ_m : ℂ) * Complex.exp ((φ_m : ℂ) * I) := by
            dsimp [w_bot]; rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρm_pos]
            congr 1; rw [show ((φ_m + 2 * Real.pi : ℝ) : ℂ) * I = (φ_m : ℂ) * I + 2 * Real.pi * I by push_cast; ring,
              Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
          rw [← hexp]; apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph, Complex.equivRealProdCLM_symm_apply]
        have hsub : ∀ x : M, spatialGraphProjection 0 1 (Y_sh x) =
            spatialGraphProjection 0 1 (Y x) - spatialGraphProjection 0 1 (Y pstar) := fun x => map_sub _ _ _
        rw [hsub, hsub] at h1; exact sub_left_inj.mp h1
      have hm_lo : u₁ (spatialGraphProjection 0 1 (Y m)) < Y m 2 := by
        have hb1 := (hΨ_bet w_bot hwbot_in).1
        rw [hπ_bot] at hb1
        have hYbot2 : Y (Ψ_g w_bot) 2 - Y pstar 2 = u_g w_bot := by
          have := congrFun hgr_bot 2; exact this
        have hYm2 : Y m 2 - Y pstar 2 = z_m := by
          have := congrFun hYm_eq.symm 2; exact this
        dsimp [u] at hzm_lo; linarith only [hb1, hYbot2, hYm2, hzm_lo]
      have hm_hi : Y m 2 < u₂ (spatialGraphProjection 0 1 (Y m)) := by
        have hb2 := (hΨ_bet w_top hwtop_in).2.1
        rw [hπ_top] at hb2
        have hYtop2 : Y (Ψ_g w_top) 2 - Y pstar 2 = u_g w_top := by
          have := congrFun hgr_top 2; exact this
        have hYm2 : Y m 2 - Y pstar 2 = z_m := by
          have := congrFun hYm_eq.symm 2; exact this
        dsimp [u] at hzm_hi; linarith only [hb2, hYtop2, hYm2, hzm_hi]
      have hm_ball : coordinateToEuclidean (Y_sh m) ∈ ball (0 : 𝔼) R_slab := by
        rw [mem_ball, dist_zero_right]
        have hzm_abs : |z_m| ≤ 14 * d₂ * r₀ := by
          have hb_t := abs_le.mp (hΨ_bet w_top hwtop_in).2.2
          have hb_b := abs_le.mp (hΨ_bet w_bot hwbot_in).2.2
          rw [abs_le]; dsimp [u] at hzm_lo hzm_hi
          exact ⟨by linarith only [hb_b.1, hzm_lo], by linarith only [hb_t.2, hzm_hi]⟩
        have hsq : ‖coordinateToEuclidean (Y_sh m)‖ ^ 2 = ρ_m ^ 2 + z_m ^ 2 := by
          rw [← hYm_eq, ← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, star_trivial]
          simp only [dotProduct, Fin.sum_univ_three, otherHalfBandMap, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          have hcs := Real.cos_sq_add_sin_sq φ_m
          nlinarith only [hcs]
        have hRpos : 0 < R_slab := lt_trans (by positivity) hRslab_Ioo.1
        have hsum : ρ_m + |z_m| < R_slab := by nlinarith only [hρm_Ioo.2, hzm_abs, hSlab_rad, hRslab_Ioo.1, hd₂_pos, hr₀, hρm_pos]
        have hlt2 : ‖coordinateToEuclidean (Y_sh m)‖ ^ 2 < R_slab ^ 2 := by
          rw [hsq, ← sq_abs z_m]; nlinarith only [hsum, hρm_pos, abs_nonneg z_m, hRpos]
        nlinarith only [hlt2, norm_nonneg (coordinateToEuclidean (Y_sh m)), hRpos]
      exact hRslab_disks m hm_US hm_ball hm_lo hm_hi
    have hFr_S : ∀ m ∈ frontier U_S, (d₁_s / 5 : ℝ) * r_out_nba + 14 * d₂ * r₀ ≤
        dist (coordinateToEuclidean (Y_sh m)) 0 := fun m hm => by
      have h1 := hUS_fr m hm
      linarith only [h1, hSlab_fr, hr₀]
    obtain ⟨hLoc, hNV_ne⟩ := cm1_thmIII24_slab_local_horiz_graph hYsh_emb hYsh_reg hYsh_min
      hUS_open D_S hDS hNV_unit hrg_pos mg hΨ_US hdec hr₀_pos hr₀_margin hrout_margin
      (by linarith only [Real.pi_gt_three])
      (by rw [hN18_cast]; nlinarith only [Real.pi_gt_three])
      hd₁_s hd₂_s hβ_s (by positivity : (0 : ℝ) ≤ 14 * d₂ * r₀)
      hε_pos hε_d₂s hε_milli (fun w hw => (hΨ_bet w hw).2.2)
      (by linarith only [hSlab_rad, hRslab_Ioo.1])
      (by linarith only [hSlab_fr, hRslab_Ioo.1])
      (by linarith only [hSlab_beta])
      hFr_S hLocal_disk hSlab
    have haway_out : ∀ m ∈ frontier U_S, r_out_nba + r₀_nba ≤ dist (coordinateToEuclidean (Y_sh m)) 0 := fun m hm => by
      have hfm := hFr_S m hm
      have h5 : (8 / 5 : ℝ) * r_out_nba ≤ (d₁_s / 5 : ℝ) * r_out_nba := by nlinarith only [hd₁_s, hrout_pos]
      have h6 : 3 * r₀_nba < r_out_nba := by nlinarith only [hr_conn_box, hCs_gt3, hr₀_pos, hx_P, hxP_le_ρq, hq_rad]
      have hpos : 0 < 14 * d₂ * r₀ := by positivity
      linarith only [hfm, h5, h6, hrout_pos, hpos]
    exact cm1_nodal_avoids_between_sheets_caseB hYsh_emb hYsh_reg hYsh_min hUS_open ⟨D_S, hDS⟩
      hN₁ hrg_pos hε_pos hε_epsS mg hΨ_US hdec hr₀_in hr_conn_box hx_P hrout_lt hcone haway_out
      hLoc hNV_ne hq_comp hq_rad hk_lo hk_hi hzk_lo hzk_hi

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_thmIII24_slab_local_horiz_graph
#print axioms TwoAxisHelicoid.cm1_thmIII24_local_slab_disks
#print axioms TwoAxisHelicoid.cm1_thmIII24_nba_of_slab
