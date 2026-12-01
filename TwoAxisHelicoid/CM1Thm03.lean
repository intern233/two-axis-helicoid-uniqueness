import TwoAxisHelicoid.CM1Thm03Prep
import TwoAxisHelicoid.CM1Thm03Primary
import TwoAxisHelicoid.CM1Thm03P7
import TwoAxisHelicoid.CM1Thm03BandLift

/-!
# CM I Theorem 0.3 Assembly (`CM1Thm03`)

Wires the four strictly built CM I Theorem 0.3 pillars:
1. `TwoAxisHelicoid.CM1Thm03Prep` (`cm1_thm03_normalize_and_pullback`): rigid-motion normalization to
   `Y' p = 0`, `T = refl`, `α₀ = -π`, strictly decreasing sheets, and uniform height bound;
2. `TwoAxisHelicoid.CM1Thm03Primary` (`cm1_thm03_spacer_disk_of_multigraph`): primary `(N + 4)`-sheet
   `U`-avoiding spacer multigraph `u_G` extending out to `R₀ / Ω_out_G` with arbitrarily small
   slope `τ_G`;
3. `TwoAxisHelicoid.CM1Thm03P7` (`cm1_thm03_p7_band_nonvertical`): pointwise non-verticality of `U` everywhere
   inside the barrier band `u_G w < Y' q 2 < u_G (w - 2πi)`;
4. `TwoAxisHelicoid.CM1Thm03BandLift` (`cm1_band_lift_almostFlatMultigraph`): global band lifting + small-
   oscillation gradient & curvature upgrade + overlap agreement with `(Ψ_g, u_g)`;

to prove `cm1_theorem_0_3_of_inputs : CM1TheoremIII24Statement → hPropIII11 → CM1Theorem03Statement`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Function Filter Metric Topology InnerProductSpace Manifold Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace Matrix

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

private lemma cm1_thm03_almostFlatLogRegion_convex (r₁ r₂ α : ℝ) (N : ℕ) :
    Convex ℝ (almostFlatLogRegion r₁ r₂ α N) := by
  intro x hx y hy a b ha hb hab
  have hre : (a • x + b • y).re = a * x.re + b * y.re := by
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have him : (a • x + b • y).im = a * x.im + b * y.im := by
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hre]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp at hab; subst hab; simpa using hy.1
    · have h1 := mul_lt_mul_of_pos_left hx.1 ha'
      have h2 := mul_le_mul_of_nonneg_left hy.1.le hb
      have h3 : a * Real.log r₁ + b * Real.log r₁ = Real.log r₁ := by rw [← add_mul, hab, one_mul]
      linarith only [h1, h2, h3]
  · rw [hre]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp at hab; subst hab; simpa using hy.2.1
    · have h1 := mul_lt_mul_of_pos_left hx.2.1 ha'
      have h2 := mul_le_mul_of_nonneg_left hy.2.1.le hb
      have h3 : a * Real.log r₂ + b * Real.log r₂ = Real.log r₂ := by rw [← add_mul, hab, one_mul]
      linarith only [h1, h2, h3]
  · rw [him]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp at hab; subst hab; simpa using hy.2.2.1
    · have h1 := mul_lt_mul_of_pos_left hx.2.2.1 ha'
      have h2 := mul_le_mul_of_nonneg_left hy.2.2.1.le hb
      have h3 : a * α + b * α = α := by rw [← add_mul, hab, one_mul]
      linarith only [h1, h2, h3]
  · rw [him]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp at hab; subst hab; simpa using hy.2.2.2
    · have h1 := mul_lt_mul_of_pos_left hx.2.2.2 ha'
      have h2 := mul_le_mul_of_nonneg_left hy.2.2.2.le hb
      have h3 : a * (α + 2 * Real.pi * (N : ℝ)) + b * (α + 2 * Real.pi * (N : ℝ)) =
          α + 2 * Real.pi * (N : ℝ) := by rw [← add_mul, hab, one_mul]
      linarith only [h1, h2, h3]

/-- **CM I Theorem 0.3 (`CM1Thm03`)**:
assembles `CM1Thm03Prep`, `CM1Thm03Primary`, `CM1Thm03P7`, and `CM1Thm03BandLift` into
`CM1Theorem03Statement` from `CM1TheoremIII24Statement` and `hPropIII11`. -/
theorem cm1_theorem_0_3_of_inputs
    (hIII24 : CM1TheoremIII24Statement)
    (hPropIII11 : ∀ (N : ℕ), 1 ≤ N → ∀ (ω_r ε : ℝ), 1 < ω_r → 0 < ε →
      ∃ (δ c_in : ℝ), 0 < δ ∧ 0 < c_in ∧
        ∀ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
          [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ},
          IsClosedEmbedding Y →
          (∀ q, RegularImmersionChart Y (chartAt ℂ q)) →
          (∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0) →
          ∀ {U : Set M} {pstar : M} {R : ℝ},
            IsOpen U → 0 < R → pstar ∈ U → Y pstar = 0 →
            (∃ D : closedBall (0 : ℂ) 1 ≃ₜ closure U, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D z).1 ∈ U) →
            MapsTo (coordinateToEuclidean ∘ Y) U (ball (0 : 𝔼) R) →
            (∀ q ∈ frontier U, coordinateToEuclidean (Y q) ∈ sphere (0 : 𝔼) R) →
            (∀ q ∈ U, |Y q 2| ≤ δ * R) →
            ¬ Function.Injective
                (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ pstar).symm)
                  ((chartAt ℂ pstar) pstar)) →
            ∃ (r_in r_out : ℝ) (Ψ_g : ℂ → M) (u_g : ℂ → ℝ),
              c_in * R ≤ r_in ∧ ω_r * r_in ≤ r_out ∧ r_out ≤ (18 / 100 : ℝ) * R ∧
              AlmostFlatMultigraph Y (surfaceCurvatureScale Y)
                (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r_in r_out (-Real.pi) N ε ∧
              (∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) N, Ψ_g w ∈ U) ∧
              InjOn Ψ_g (almostFlatLogRegion r_in r_out (-Real.pi) N) ∧
              ((∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) N,
                w + logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out (-Real.pi) N →
                u_g (w + logarithmicGraphStep) < u_g w) ∨
               (∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) N,
                w + logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out (-Real.pi) N →
                u_g w < u_g (w + logarithmicGraphStep)))) :
    CM1Theorem03Statement := by
  intro N ε hN hε
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  -- Step 1: Universal constants in acyclic order: P7 → Primary spacer disk → Theorem 0.3 outputs.
  obtain ⟨τ_max, Ω_p7, hτ_max_pos, hτ_max_le1, hΩ_p7_ge20, hP7⟩ :=
    cm1_thm03_p7_band_nonvertical hIII24 hPropIII11
  let τ_G_req : ℝ := min τ_max (min ε (1 / 3) / (2 ^ 30 : ℝ))
  have hτG_req_pos : 0 < τ_G_req := lt_min hτ_max_pos (div_pos (lt_min hε (by norm_num)) (by positivity))
  obtain ⟨N_in, c_r1_G, ω_in_G, Ω_out_G, Ω_req_G, ε_in_G,
      hN_in_ge, hc_r1_G, hω_in_G, hΩ_out_G, hΩ_req_G, hε_in_G_pos, _, hPrimary_G⟩ :=
    cm1_thm03_spacer_disk_of_multigraph hIII24 (N_out := N + 4) (by omega) (τ := τ_G_req) hτG_req_pos
  let d_in : ℝ := 30 * c_r1_G
  have hd_in_ge1 : 1 ≤ d_in := by dsimp [d_in]; linarith only [hc_r1_G]
  let ω₁ : ℝ := max (6 * ω_in_G) (4 * d_in)
  have hω₁_ge : 4 * d_in ≤ ω₁ := le_max_right _ _
  have hω₁_gt5 : 5 * ω_in_G < ω₁ := by
    have h6 : 6 * ω_in_G ≤ ω₁ := le_max_left _ _
    linarith only [h6, hω_in_G, hc_r1_G]
  have hω₁_gt1 : 1 < ω₁ := by linarith only [hω₁_ge, hd_in_ge1]
  let ε_in : ℝ := min ε_in_G (1 / ((1 + 7 * (N_in : ℝ)) * ω₁))
  have hε_in_pos : 0 < ε_in := lt_min hε_in_G_pos (by positivity)
  let Ω : ℝ := max (max (2 * Ω_p7) (4 * Ω_out_G)) Ω_req_G
  have hΩ_ge40 : 40 ≤ Ω := le_trans (by linarith only [hΩ_p7_ge20]) ((le_max_left _ _).trans (le_max_left _ _))
  have hΩ_gt1 : 1 < Ω := by linarith only [hΩ_ge40]
  refine ⟨N_in, d_in, ω₁, ε_in, Ω, by omega, hd_in_ge1, hω₁_ge, hε_in_pos, hΩ_gt1, ?_⟩
  intro M _ _ _ _ Y embedded regular minimal U p R₀ r₀
    hUopen hpU hR₀ hr₀ hUdisk hUmaps hUfr hUtrans hscale T Ψ₀ u₀ α₀ mg₀ hΨ₀_U hΨ₀_inj hanchor
  -- Step 2: Rigid-motion normalization via `CM1Thm03Prep`.
  obtain ⟨Y', Ψ_g, u_g, hemb', hreg', hmin', _, hUmaps', hUfr', hUtrans',
      hmg_g, hΨg_U, hΨg_inj, hdec_g, hht_g, hPullback⟩ :=
    cm1_thm03_normalize_and_pullback embedded regular minimal hUmaps hUfr hUtrans hr₀
      (by nlinarith only [hω₁_gt1, hr₀]) (by omega) hε_in_pos mg₀ hΨ₀_U hΨ₀_inj hanchor
  -- Height bound `|u_g w| ≤ 5 * r₀` on the initial multigraph region.
  set r₀_prim : ℝ := 5 * r₀
  have hr₀p_pos : 0 < r₀_prim := by dsimp [r₀_prim]; linarith only [hr₀]
  have hu_g_le_5r0 : ∀ w ∈ almostFlatLogRegion r₀ (ω₁ * r₀) (-Real.pi) N_in, |u_g w| ≤ r₀_prim := by
    intro w hw
    have h1 := hht_g w hw
    have h2 : ω₁ * r₀ + 2 * Real.pi * (N_in : ℝ) * (ω₁ * r₀) ≤ (1 + 7 * (N_in : ℝ)) * ω₁ * r₀ := by
      have hNnn : (0 : ℝ) ≤ (N_in : ℝ) := Nat.cast_nonneg _
      have hωr_pos : 0 < ω₁ * r₀ := by positivity
      have h2pi : 2 * Real.pi ≤ 7 := by linarith only [hpi_lt]
      have hstep : 2 * Real.pi * (N_in : ℝ) ≤ 7 * (N_in : ℝ) := mul_le_mul_of_nonneg_right h2pi hNnn
      have hmul := mul_le_mul_of_nonneg_right hstep hωr_pos.le
      linarith only [hmul, show (1 + 7 * (N_in : ℝ)) * ω₁ * r₀ = ω₁ * r₀ + 7 * (N_in : ℝ) * (ω₁ * r₀) by ring]
    have hε_le : ε_in ≤ 1 / ((1 + 7 * (N_in : ℝ)) * ω₁) := min_le_right _ _
    have hdenom_pos : 0 < (1 + 7 * (N_in : ℝ)) * ω₁ := by positivity
    have h3 : ε_in * ((1 + 7 * (N_in : ℝ)) * ω₁ * r₀) ≤ r₀ := by
      have hm := mul_le_mul_of_nonneg_right hε_le (mul_nonneg hdenom_pos.le hr₀.le)
      have hsimp : 1 / ((1 + 7 * (N_in : ℝ)) * ω₁) * (((1 + 7 * (N_in : ℝ)) * ω₁) * r₀) = r₀ := by
        field_simp [hdenom_pos.ne']
      linarith only [hm, hsimp]
    have h4 := mul_le_mul_of_nonneg_left h2 hε_in_pos.le
    dsimp only [r₀_prim]; linarith only [h1, h3, h4]
  -- Step 3: Build primary `(N + 4)`-sheet `U`-avoiding spacer multigraph `u_G` via `CM1Thm03Primary`.
  have hΩ_req_G_le : Ω_req_G * r₀_prim ≤ R₀ := by
    have hleΩ : Ω_req_G ≤ Ω := le_max_right _ _
    have h5lt : 5 < 2 * ω₁ := by linarith only [hω₁_ge, hd_in_ge1]
    have hΩ_pos : 0 < Ω := by linarith only [hΩ_ge40]
    have h1 : Ω_req_G * r₀_prim ≤ Ω * (5 * r₀) :=
      mul_le_mul_of_nonneg_right hleΩ hr₀p_pos.le
    have h2 : Ω * (5 * r₀) ≤ 2 * ω₁ * Ω * r₀ := by
      have hmul := mul_le_mul_of_nonneg_right h5lt.le (mul_nonneg hΩ_pos.le hr₀.le)
      linarith only [hmul]
    linarith only [h1, h2, hscale]
  obtain ⟨α_G, u_G, hαG_lo, hαG_hi, hG_props, _, hG_sand⟩ :=
    hPrimary_G M Y' hemb' hreg' hmin' R₀ hR₀
      (fun q hq => by
        obtain ⟨a, ha, v, hv⟩ := hUtrans' q hq
        exact ⟨a, ha, v, by simpa only [zero_sub] using hv⟩)
      U hUopen hUdisk hUmaps' hUfr' Ψ_g u_g r₀_prim r₀ (ω₁ * r₀) ε_in
      hr₀p_pos hr₀ (by dsimp [r₀_prim]; linarith only [hr₀])
      (by dsimp [r₀_prim]; nlinarith only [hω₁_gt5, hr₀])
      hΩ_req_G_le hε_in_pos (min_le_left _ _) hmg_g hΨg_U hΨg_inj hdec_g hu_g_le_5r0
  -- Step 4: Shift `u_Γ w := u_G (w - 2πi)` and set barrier-band parameters for `CM1Thm03BandLift`.
  set τ_G : ℝ := min τ_G_req (1 / 10 ^ 6)
  have hτG_pos : 0 < τ_G := lt_min hτG_req_pos (by norm_num)
  have hτG_le_max : τ_G ≤ τ_max := (min_le_left _ _).trans (min_le_left _ _)
  have hτG_small : (2 ^ 30 : ℝ) * τ_G ≤ min ε (1 / 3) := by
    have h1 : τ_G ≤ min ε (1 / 3) / (2 ^ 30 : ℝ) := (min_le_left _ _).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < (2 ^ 30 : ℝ))).mp h1
    linarith only [h2]
  set r_G_in : ℝ := c_r1_G * r₀_prim
  set r_G_out : ℝ := R₀ / Ω_out_G
  have hrGin_pos : 0 < r_G_in := mul_pos (by linarith only [hc_r1_G]) hr₀p_pos
  set r_in_b : ℝ := 3 * r_G_in
  set r_out_b : ℝ := 2 * (R₀ / Ω)
  set α_Γ : ℝ := α_G + 3 * Real.pi
  let u_Γ : ℂ → ℝ := fun w => u_G (w - logarithmicGraphStep)
  have hr_in_b_pos : 0 < r_in_b := by dsimp [r_in_b]; linarith only [hrGin_pos]
  have h2rin_eq : 2 * r_in_b = d_in * r₀ := by dsimp [r_in_b, r_G_in, r₀_prim, d_in]; ring
  have hrout_half : r_out_b / 2 = R₀ / Ω := by dsimp [r_out_b]; ring
  have hω₁_lt_RΩ : ω₁ * r₀ < R₀ / Ω := by
    rw [lt_div_iff₀ (by linarith only [hΩ_ge40] : 0 < Ω)]
    have hpos : 0 < ω₁ * Ω * r₀ := by positivity
    linarith only [hscale, hpos]
  have h4rin_lt_rout : 4 * r_in_b < r_out_b := by
    have h1 : 4 * r_in_b = 2 * d_in * r₀ := by linarith only [h2rin_eq]
    have h2 : 2 * d_in * r₀ < ω₁ * r₀ := by nlinarith only [hω₁_ge, hd_in_ge1, hr₀]
    linarith only [h1, h2, hω₁_lt_RΩ, hrout_half, hr_in_b_pos]
  have hrout_b_le_G : r_out_b ≤ r_G_out := by
    dsimp only [r_out_b, r_G_out]
    have hΩG_pos : 0 < Ω_out_G := by linarith only [hΩ_out_G]
    have hΩ_pos : 0 < Ω := by linarith only [hΩ_ge40]
    have h4 : 4 * Ω_out_G ≤ Ω := (le_max_right _ _).trans (le_max_left _ _)
    rw [show 2 * (R₀ / Ω) = 2 * R₀ / Ω by ring, div_le_div_iff₀ hΩ_pos hΩG_pos]
    nlinarith only [h4, hR₀, hΩG_pos]
  have hshift_to_G : ∀ w ∈ almostFlatLogRegion r_in_b r_out_b α_Γ (N + 2),
      w - logarithmicGraphStep ∈ almostFlatLogRegion r_G_in r_G_out α_G (N + 4) := by
    intro w hw
    have hre : (w - logarithmicGraphStep).re = w.re := by simp [logarithmicGraphStep]
    have him : (w - logarithmicGraphStep).im = w.im - 2 * Real.pi := by simp [logarithmicGraphStep]
    have hr_out_b_pos : 0 < r_out_b := by linarith only [hr_in_b_pos, h4rin_lt_rout]
    have hN2 : ((N + 2 : ℕ) : ℝ) = (N : ℝ) + 2 := by push_cast; ring
    have hN4 : ((N + 4 : ℕ) : ℝ) = (N : ℝ) + 4 := by push_cast; ring
    have h2 := hw.2.2.2; rw [hN2] at h2
    exact ⟨by rw [hre]; exact (Real.log_lt_log hrGin_pos (by dsimp [r_in_b]; linarith only [hrGin_pos])).trans hw.1,
      by rw [hre]; exact hw.2.1.trans_le (Real.log_le_log hr_out_b_pos hrout_b_le_G),
      by rw [him]; dsimp [α_Γ] at hw; linarith only [hw.2.2.1, hpi],
      by rw [him, hN4]; dsimp [α_Γ] at h2; linarith only [h2, hpi]⟩
  have hUcomp : IsCompact (closure U) := by
    obtain ⟨D_U, _⟩ := hUdisk
    have hcb : IsCompact (univ : Set (closedBall (0 : ℂ) 1)) :=
      isCompact_iff_isCompact_univ.mp (isCompact_closedBall (0 : ℂ) 1)
    have himg : IsCompact (Subtype.val '' (D_U '' (univ : Set (closedBall (0 : ℂ) 1)))) :=
      (hcb.image D_U.continuous).image continuous_subtype_val
    have heq : Subtype.val '' (D_U '' (univ : Set (closedBall (0 : ℂ) 1))) = closure U := by
      ext m; constructor
      · rintro ⟨⟨_, hm⟩, _, rfl⟩; exact hm
      · intro hm; exact ⟨⟨m, hm⟩, ⟨D_U.symm ⟨m, hm⟩, trivial, D_U.apply_symm_apply _⟩, rfl⟩
    rwa [heq] at himg
  have huΓ_sm : ∀ w ∈ almostFlatLogRegion r_in_b r_out_b α_Γ (N + 2), ContDiffAt ℝ ∞ u_Γ w := fun w hw =>
    (hG_props _ (hshift_to_G w hw)).1.comp w (contDiff_id.sub contDiff_const |>.contDiffAt)
  have huΓ_grad : ∀ w ∈ almostFlatLogRegion r_in_b r_out_b α_Γ (N + 2),
      fderiv ℝ u_Γ w 1 ^ 2 + fderiv ℝ u_Γ w I ^ 2 ≤ τ_G ^ 2 * Real.exp (2 * w.re) := by
    intro w hw
    have hfd : fderiv ℝ u_Γ w = fderiv ℝ u_G (w - logarithmicGraphStep) := by
      have h1 := ((hG_props _ (hshift_to_G w hw)).1.differentiableAt (by simp)).hasFDerivAt.comp w
        ((hasFDerivAt_id w).sub_const logarithmicGraphStep)
      simpa only [u_Γ, Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using h1.fderiv
    rw [hfd]
    have hg := (hG_props _ (hshift_to_G w hw)).2.2.1
    have hre : (w - logarithmicGraphStep).re = w.re := by simp [logarithmicGraphStep]
    rwa [hre] at hg
  set M_Γ : ℝ := r_G_in / 2 + τ_G * r_out_b
  have huΓ_ht : ∀ w ∈ almostFlatLogRegion r_in_b r_out_b α_Γ (N + 2), |u_Γ w| ≤ M_Γ := by
    intro w hw
    have h1 := (hG_props _ (hshift_to_G w hw)).2.2.2.2
    have hre : (w - logarithmicGraphStep).re = w.re := by simp [logarithmicGraphStep]
    rw [hre] at h1
    have hexp_lt : Real.exp w.re < r_out_b := by
      calc Real.exp w.re < Real.exp (Real.log r_out_b) := Real.exp_lt_exp.mpr hw.2.1
        _ = r_out_b := Real.exp_log (by linarith only [hr_in_b_pos, h4rin_lt_rout])
    dsimp only [M_Γ]; nlinarith only [h1, hexp_lt, hτG_pos]
  have hR_fr_lt : r_out_b + M_Γ < R₀ := by
    have hτ1 : τ_G ≤ 1 / 10 ^ 6 := min_le_right _ _
    have hr_out_b_pos : 0 < r_out_b := by linarith only [hr_in_b_pos, h4rin_lt_rout]
    have hrout_small : r_out_b ≤ R₀ / 20 := by
      dsimp only [r_out_b]
      have hΩ_pos : 0 < Ω := by linarith only [hΩ_ge40]
      rw [show 2 * (R₀ / Ω) = 2 * R₀ / Ω by ring, div_le_div_iff₀ hΩ_pos (by norm_num : (0 : ℝ) < 20)]
      nlinarith only [hΩ_ge40, hR₀]
    dsimp only [M_Γ]
    nlinarith only [h4rin_lt_rout, hr_in_b_pos, hr_out_b_pos, hτ1, hrout_small, hR₀]
  have hU_avoids : ∀ q ∈ U, ∀ w ∈ almostFlatLogRegion r_in_b r_out_b α_Γ (N + 2),
      Y' q ≠ logarithmicGraph u_Γ w := by
    intro q hq w hw
    have hlg : logarithmicGraph u_Γ w = logarithmicGraph u_G (w - logarithmicGraphStep) := by
      have hexp : Complex.exp (w - logarithmicGraphStep) = Complex.exp w := by
        rw [Complex.exp_sub, show Complex.exp logarithmicGraphStep = 1 by simp [logarithmicGraphStep], div_one]
      ext j; fin_cases j
      · simp [logarithmicGraph, hexp]
      · simp [logarithmicGraph, hexp]
      · rfl
    rw [hlg]
    exact (hG_props _ (hshift_to_G w hw)).2.2.2.1 q hq
  -- Step 5: Pointwise non-verticality in the barrier band via `CM1Thm03P7`!
  have hNonVert : ∀ q ∈ U, ∀ w ∈ almostFlatLogRegion r_in_b r_out_b α_Γ (N + 1),
      spatialGraphProjection 0 1 (Y' q) = Complex.exp w →
      u_Γ (w + logarithmicGraphStep) < Y' q 2 → Y' q 2 < u_Γ w →
      Function.Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y') ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)) := by
    intro q hq w hw hproj hlo hhi
    set w_top : ℂ := w - logarithmicGraphStep
    have hw_re : w_top.re = w.re := by simp [w_top, logarithmicGraphStep]
    have hw_im : w_top.im = w.im - 2 * Real.pi := by simp [w_top, logarithmicGraphStep]
    have hexp_w : Complex.exp w_top = Complex.exp w := by
      dsimp only [w_top]; rw [Complex.exp_sub, show Complex.exp logarithmicGraphStep = 1 by simp [logarithmicGraphStep], div_one]
    have hstep_w : w_top + logarithmicGraphStep = w := sub_add_cancel w logarithmicGraphStep
    have hexp_lo : r_in_b < Real.exp w_top.re := by
      rw [hw_re]; calc r_in_b = Real.exp (Real.log r_in_b) := (Real.exp_log hr_in_b_pos).symm
        _ < Real.exp w.re := Real.exp_lt_exp.mpr hw.1
    have hexp_hi : Real.exp w_top.re < r_out_b := by
      rw [hw_re]; calc Real.exp w.re < Real.exp (Real.log r_out_b) := Real.exp_lt_exp.mpr hw.2.1
        _ = r_out_b := Real.exp_log (by linarith only [hr_in_b_pos, h4rin_lt_rout])
    have hrout_lt_p7 : r_out_b ≤ R₀ / Ω_p7 := by
      dsimp only [r_out_b]
      have hΩp7_pos : 0 < Ω_p7 := by linarith only [hΩ_p7_ge20]
      have hΩ_pos : 0 < Ω := by linarith only [hΩ_ge40]
      have h2 : 2 * Ω_p7 ≤ Ω := (le_max_left _ _).trans (le_max_left _ _)
      rw [show 2 * (R₀ / Ω) = 2 * R₀ / Ω by ring, div_le_div_iff₀ hΩ_pos hΩp7_pos]
      nlinarith only [h2, hR₀, hΩp7_pos]
    have h12_le_G : (12 / 10 : ℝ) * Real.exp w_top.re ≤ r_G_out := by
      have h4 : 4 * Ω_out_G ≤ Ω := (le_max_right _ _).trans (le_max_left _ _)
      have hΩG_pos : 0 < Ω_out_G := by linarith only [hΩ_out_G]
      have hΩ_pos : 0 < Ω := by linarith only [hΩ_ge40]
      have h1 : (12 / 10 : ℝ) * r_out_b ≤ r_G_out := by
        dsimp only [r_out_b, r_G_out]
        rw [show (12 / 10 : ℝ) * (2 * (R₀ / Ω)) = (24 / 10 : ℝ) * R₀ / Ω by ring,
          div_le_div_iff₀ hΩ_pos hΩG_pos]
        nlinarith only [h4, hR₀, hΩG_pos]
      linarith only [hexp_hi, h1]
    have hN1 : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    have hN4 : ((N + 4 : ℕ) : ℝ) = (N : ℝ) + 4 := by push_cast; ring
    have hw_ub := hw.2.2.2; rw [hN1] at hw_ub
    exact hP7 hemb' hreg' hmin' hUopen hR₀ hUdisk hUmaps' hUfr' hrGin_pos hτG_pos.le hτG_le_max
      (fun z hz => (hG_props z hz).1) (fun z hz => (hG_props z hz).2.2.1)
      (fun z hz m hm => (hG_props z hz).2.2.2.1 m hm) (fun z hz => (hG_props z hz).2.2.2.2)
      hq hexp_lo (lt_of_lt_of_le hexp_hi hrout_lt_p7) h12_le_G
      (by rw [hw_im]; dsimp [α_Γ] at hw; linarith only [hw.2.2.1, hpi])
      (by rw [hw_im, hN4]; dsimp [α_Γ] at hw_ub; linarith only [hw_ub, hpi])
      (by rw [hexp_w]; exact hproj)
      (by rw [hstep_w]; simpa only [u_Γ, add_sub_cancel_right] using hlo)
      (by exact hhi)
  -- Step 6: Seed `(q_seed, w_seed)` on `(2 * r_in_b, ω_in_G * r₀)` and lift via `CM1Thm03BandLift`!
  set r_seed : ℝ := 35 * c_r1_G * r₀
  set θ_seed : ℝ := α_Γ + Real.pi / 2 + Real.pi
  set w_seed : ℂ := (Real.log r_seed : ℂ) + (θ_seed : ℂ) * I
  set q_seed : M := Ψ_g w_seed
  have hr_seed_pos : 0 < r_seed := by dsimp [r_seed]; positivity
  have hr_seed_gt_2rin : 2 * r_in_b < r_seed := by
    rw [h2rin_eq]; dsimp [d_in, r_seed]; nlinarith only [hc_r1_G, hr₀]
  have hr_seed_lt_ov : r_seed < (ω_in_G / 5) * r₀_prim := by
    dsimp [r_seed, r₀_prim]; nlinarith only [hω_in_G, hc_r1_G, hr₀]
  have hr_seed_lt_ω1 : r_seed < ω₁ * r₀ := by
    have h1 : (ω_in_G / 5) * r₀_prim = ω_in_G * r₀ := by dsimp [r₀_prim]; ring
    nlinarith only [hr_seed_lt_ov, h1, hω₁_gt5, hω_in_G, hc_r1_G, hr₀]
  have hw_seed_ov : w_seed ∈ almostFlatLogRegion (2 * r_in_b) (ω₁ * r₀) (α_Γ + Real.pi / 2) N := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact ⟨by simp [w_seed, Real.log_lt_log (by linarith only [hr_in_b_pos]) hr_seed_gt_2rin],
      by simp [w_seed, Real.log_lt_log hr_seed_pos hr_seed_lt_ω1],
      by simp [w_seed, θ_seed, hpi],
      by simp [w_seed, θ_seed]; nlinarith only [hN1, hpi]⟩
  have hw_seed_band : w_seed ∈ almostFlatLogRegion r_in_b r_out_b α_Γ (N + 1) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hNcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    have hRΩ_pos : 0 < R₀ / Ω := div_pos hR₀ (by linarith only [hΩ_ge40])
    exact ⟨by simp [w_seed, Real.log_lt_log hr_in_b_pos (by linarith only [hr_seed_gt_2rin, hr_in_b_pos] : r_in_b < r_seed)],
      by simp [w_seed, Real.log_lt_log hr_seed_pos (by linarith only [hr_seed_lt_ω1, hω₁_lt_RΩ, hrout_half, hRΩ_pos] : r_seed < r_out_b)],
      by simp [w_seed, θ_seed]; linarith only [hpi],
      by simp [w_seed, θ_seed, hNcast]; nlinarith only [hN1, hpi]⟩
  have hw_seed_G : w_seed ∈ almostFlatLogRegion r_G_in ((ω_in_G / 5) * r₀_prim) α_G (N + 4) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN4 : ((N + 4 : ℕ) : ℝ) = (N : ℝ) + 4 := by push_cast; ring
    exact ⟨by simp [w_seed, Real.log_lt_log hrGin_pos (by dsimp [r_in_b] at hr_seed_gt_2rin; linarith only [hr_seed_gt_2rin, hrGin_pos] : r_G_in < r_seed)],
      by simp [w_seed, Real.log_lt_log hr_seed_pos hr_seed_lt_ov],
      by simp [w_seed, θ_seed, α_Γ]; linarith only [hpi],
      by simp [w_seed, θ_seed, α_Γ, hN4]; nlinarith only [hN1, hpi]⟩
  have hw_seed_Gsub : w_seed - logarithmicGraphStep ∈ almostFlatLogRegion r_G_in ((ω_in_G / 5) * r₀_prim) α_G (N + 4) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN4 : ((N + 4 : ℕ) : ℝ) = (N : ℝ) + 4 := by push_cast; ring
    exact ⟨by simpa [logarithmicGraphStep] using hw_seed_G.1,
      by simpa [logarithmicGraphStep] using hw_seed_G.2.1,
      by simp [logarithmicGraphStep, w_seed, θ_seed, α_Γ]; linarith only [hpi],
      by simp [logarithmicGraphStep, w_seed, θ_seed, α_Γ, hN4]; nlinarith only [hN1, hpi]⟩
  have hSov_sub_init : almostFlatLogRegion (2 * r_in_b) (ω₁ * r₀) (α_Γ + Real.pi / 2) N ⊆
      almostFlatLogRegion r₀ (ω₁ * r₀) (-Real.pi) N_in := by
    intro w hw
    have hNcast : ((N_in - 8 : ℕ) : ℝ) + 8 = (N_in : ℝ) := by exact_mod_cast (Nat.sub_add_cancel (by omega))
    have hN4 : ((N + 4 : ℕ) : ℝ) = (N : ℝ) + 4 := by push_cast; ring
    rw [hN4] at hαG_hi
    exact ⟨(Real.log_lt_log hr₀ (by rw [h2rin_eq]; dsimp [d_in]; nlinarith only [hc_r1_G, hr₀])).trans hw.1,
      hw.2.1, by dsimp [α_Γ] at hw; linarith only [hαG_lo, hw.2.2.1, hpi],
      by dsimp [α_Γ] at hw; nlinarith only [hw.2.2.2, hαG_hi, hNcast, hpi]⟩
  have hseed_init := hSov_sub_init hw_seed_ov
  have hq_seed_U : q_seed ∈ U := hΨg_U w_seed hseed_init
  have hseed_gr : Y' q_seed = logarithmicGraph u_g w_seed := hmg_g.graph w_seed hseed_init
  have hseed_proj : spatialGraphProjection 0 1 (Y' q_seed) = Complex.exp w_seed := by
    rw [hseed_gr]; apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
  have hseed_y2 : Y' q_seed 2 = u_g w_seed := congrFun hseed_gr 2
  have hseed_lo : u_Γ (w_seed + logarithmicGraphStep) < Y' q_seed 2 := by
    rw [hseed_y2]; simpa only [u_Γ, add_sub_cancel_right] using (hG_sand w_seed hw_seed_G).2
  have hseed_hi : Y' q_seed 2 < u_Γ w_seed := by
    rw [hseed_y2]
    have h1 := (hG_sand (w_seed - logarithmicGraphStep) hw_seed_Gsub).1
    rwa [sub_add_cancel] at h1
  obtain ⟨Ψ_ext, u_ext, hmg_ext, hΨext_U, hΨext_inj, _, hov_uniq⟩ :=
    cm1_band_lift_almostFlatMultigraph hemb' hreg' hmin' hUopen hUcomp
      (fun m hm => (mem_sphere_zero_iff_norm.mp (hUfr' m hm)).ge)
      hr_in_b_pos h4rin_lt_rout hτG_pos hτG_small huΓ_sm huΓ_grad huΓ_ht hR_fr_lt
      hU_avoids hNonVert hq_seed_U hw_seed_band hseed_proj hseed_lo hseed_hi
  -- Step 7: Extend `(u_Γ (w + 2πi) < u_g w < u_Γ w)` across ALL of `S_ov` by 1D IVT, then certify agreement!
  set S_ov : Set ℂ := almostFlatLogRegion (2 * r_in_b) (ω₁ * r₀) (α_Γ + Real.pi / 2) N
  have hSov_sub_band : S_ov ⊆ almostFlatLogRegion r_in_b r_out_b α_Γ (N + 1) := by
    intro w hw
    have hN1 : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    have hRΩ_pos : 0 < R₀ / Ω := div_pos hR₀ (by linarith only [hΩ_ge40])
    exact ⟨(Real.log_lt_log hr_in_b_pos (by linarith only [hr_in_b_pos])).trans hw.1,
      hw.2.1.trans (Real.log_lt_log (by positivity) (by linarith only [hω₁_lt_RΩ, hrout_half, hRΩ_pos] : ω₁ * r₀ < r_out_b)),
      by linarith only [hw.2.2.1, hpi], by rw [hN1]; linarith only [hw.2.2.2, hpi]⟩
  have hSov_sub_full : S_ov ⊆ almostFlatLogRegion r_in_b r_out_b α_Γ (N + 2) := fun w hw => by
    have h1 := hSov_sub_band hw
    have hN1 : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    have hN2 : ((N + 2 : ℕ) : ℝ) = (N : ℝ) + 2 := by push_cast; ring
    have hb := h1.2.2.2; rw [hN1] at hb
    exact ⟨h1.1, h1.2.1, h1.2.2.1, by rw [hN2]; linarith only [hb, hpi]⟩
  have hSov_step_full : ∀ w ∈ S_ov, w + logarithmicGraphStep ∈ almostFlatLogRegion r_in_b r_out_b α_Γ (N + 2) := by
    intro w hw
    have h1 := hSov_sub_band hw
    have hN1 : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    have hb := h1.2.2.2; rw [hN1] at hb
    exact ⟨by simpa [logarithmicGraphStep] using h1.1, by simpa [logarithmicGraphStep] using h1.2.1,
      by simp [logarithmicGraphStep]; linarith only [h1.2.2.1, hpi],
      by simp [logarithmicGraphStep]; linarith only [hb, hpi]⟩
  have hSov_conn : IsPreconnected S_ov := (cm1_thm03_almostFlatLogRegion_convex _ _ _ _).isPreconnected
  have hug_cont : ContinuousOn u_g S_ov := fun w hw =>
    (hmg_g.smooth w (hSov_sub_init hw)).continuousAt.continuousWithinAt
  have huΓ_cont_ov : ContinuousOn u_Γ S_ov := fun w hw =>
    (huΓ_sm w (hSov_sub_full hw)).continuousAt.continuousWithinAt
  have huΓ_step_cont_ov : ContinuousOn (fun w => u_Γ (w + logarithmicGraphStep)) S_ov := fun w hw => by
    simpa only [Function.comp_def, id_eq] using
      ((huΓ_sm _ (hSov_step_full w hw)).comp w (contDiff_id.add contDiff_const |>.contDiffAt)).continuousAt.continuousWithinAt
  have hSov_sand : ∀ w ∈ S_ov, u_Γ (w + logarithmicGraphStep) < u_g w ∧ u_g w < u_Γ w := by
    have hlo_all : ∀ w ∈ S_ov, u_Γ (w + logarithmicGraphStep) < u_g w := by
      let f : ℂ → ℝ := fun w => u_Γ (w + logarithmicGraphStep) - u_g w
      have hf_cont : ContinuousOn f S_ov := huΓ_step_cont_ov.sub hug_cont
      have hf_ne : ∀ w ∈ S_ov, f w ≠ 0 := by
        intro w hw h0
        have heq : u_g w = u_Γ (w + logarithmicGraphStep) := (sub_eq_zero.mp h0).symm
        apply hU_avoids (Ψ_g w) (hΨg_U w (hSov_sub_init hw)) (w + logarithmicGraphStep) (hSov_step_full w hw)
        have hgr : Y' (Ψ_g w) = logarithmicGraph u_g w := hmg_g.graph w (hSov_sub_init hw)
        rw [hgr]
        ext j; fin_cases j
        · simp [logarithmicGraph, Complex.exp_add, logarithmicGraphStep]
        · simp [logarithmicGraph, Complex.exp_add, logarithmicGraphStep]
        · exact heq
      have hf_seed : f w_seed < 0 := by dsimp [f]; rw [← hseed_y2]; linarith only [hseed_lo]
      intro w hw
      by_contra hnot; push Not at hnot
      have h0in : (0 : ℝ) ∈ Icc (f w_seed) (f w) := ⟨hf_seed.le, sub_nonneg.mpr hnot⟩
      obtain ⟨z0, hz0, hfz0⟩ := (hSov_conn.image f hf_cont).Icc_subset ⟨w_seed, hw_seed_ov, rfl⟩ ⟨w, hw, rfl⟩ h0in
      exact hf_ne z0 hz0 hfz0
    have hhi_all : ∀ w ∈ S_ov, u_g w < u_Γ w := by
      let f : ℂ → ℝ := fun w => u_g w - u_Γ w
      have hf_cont : ContinuousOn f S_ov := hug_cont.sub huΓ_cont_ov
      have hf_ne : ∀ w ∈ S_ov, f w ≠ 0 := by
        intro w hw h0
        have heq : u_g w = u_Γ w := sub_eq_zero.mp h0
        apply hU_avoids (Ψ_g w) (hΨg_U w (hSov_sub_init hw)) w (hSov_sub_full hw)
        have hgr : Y' (Ψ_g w) = logarithmicGraph u_g w := hmg_g.graph w (hSov_sub_init hw)
        rw [hgr]; ext j; fin_cases j <;> simp [logarithmicGraph, heq]
      have hf_seed : f w_seed < 0 := by dsimp [f]; rw [← hseed_y2]; linarith only [hseed_hi]
      intro w hw
      by_contra hnot; push Not at hnot
      have h0in : (0 : ℝ) ∈ Icc (f w_seed) (f w) := ⟨hf_seed.le, sub_nonneg.mpr hnot⟩
      obtain ⟨z0, hz0, hfz0⟩ := (hSov_conn.image f hf_cont).Icc_subset ⟨w_seed, hw_seed_ov, rfl⟩ ⟨w, hw, rfl⟩ h0in
      exact hf_ne z0 hz0 hfz0
    exact fun w hw => ⟨hlo_all w hw, hhi_all w hw⟩
  have hoverlap : ∀ w ∈ S_ov, Ψ_ext w = Ψ_g w ∧ u_ext w = u_g w :=
    hov_uniq (ω₁ * r₀) Ψ_g u_g (by linarith only [hr_seed_gt_2rin, hr_seed_lt_ω1])
      (by rw [hrout_half]; exact hω₁_lt_RΩ.le) hw_seed_ov rfl
      (hmg_g.continuous.mono hSov_sub_init)
      (fun w hw => ⟨hΨg_U w (hSov_sub_init hw), hmg_g.graph w (hSov_sub_init hw),
        (hSov_sand w hw).1, (hSov_sand w hw).2⟩)
  -- Step 8: Pull back `(Ψ_ext, u_ext, α_Γ + π / 2)` via `hPullback`!
  rw [h2rin_eq, hrout_half] at hmg_ext hΨext_U hΨext_inj
  dsimp only [S_ov] at hoverlap
  rw [h2rin_eq] at hoverlap
  have hα_ext_lo : -Real.pi ≤ α_Γ + Real.pi / 2 := by dsimp [α_Γ]; linarith only [hαG_lo, hpi]
  have hα_ext_hi : (α_Γ + Real.pi / 2) + 2 * Real.pi * (N : ℝ) ≤ -Real.pi + 2 * Real.pi * (N_in : ℝ) := by
    have hNcast : ((N_in - 8 : ℕ) : ℝ) + 8 = (N_in : ℝ) := by exact_mod_cast (Nat.sub_add_cancel (by omega))
    have hN4 : ((N + 4 : ℕ) : ℝ) = (N : ℝ) + 4 := by push_cast; ring
    rw [hN4] at hαG_hi
    dsimp [α_Γ]; nlinarith only [hαG_hi, hNcast, hpi]
  exact hPullback (d_in * r₀) (R₀ / Ω) (α_Γ + Real.pi / 2) N ε Ψ_ext u_ext
    hα_ext_lo hα_ext_hi hmg_ext hΨext_U hΨext_inj hoverlap

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_theorem_0_3_of_inputs
