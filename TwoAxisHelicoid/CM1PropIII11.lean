import TwoAxisHelicoid.CM1PropIII11Close
import TwoAxisHelicoid.CM1PropIII11Upgrade
import TwoAxisHelicoid.MinimalSurfaceGenericRadii

/-!
# CM I Proposition III.1.1 — Master Assembly (`CM1PropIII11`)
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric InnerProductSpace Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### 3. Main Theorem: Non-Circular CM I Proposition III.1.1 -/

/-- **Colding–Minicozzi I, Proposition III.1.1** (non-circular, with universal `c_in`, chirality
dichotomy `(<) ∨ (>)`, and inner connectedness export). -/
theorem cm1_prop_III_1_1 :
    ∀ (N : ℕ), 1 ≤ N → ∀ (ω_r ε : ℝ), 1 < ω_r → 0 < ε →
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
              c_in * R ≤ r_in ∧ ω_r * r_in ≤ r_out ∧ (1 / 10 : ℝ) * R ≤ r_out ∧ r_out ≤ (18 / 100 : ℝ) * R ∧
              AlmostFlatMultigraph Y (surfaceCurvatureScale Y)
                (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r_in r_out (-Real.pi) N ε ∧
              (∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) N, Ψ_g w ∈ U) ∧
              InjOn Ψ_g (almostFlatLogRegion r_in r_out (-Real.pi) N) ∧
              ((∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) N,
                  w + logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out (-Real.pi) N →
                  u_g (w + logarithmicGraphStep) < u_g w) ∨
               (∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) N,
                  w + logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out (-Real.pi) N →
                  u_g w < u_g (w + logarithmicGraphStep))) ∧
              (∃ w₀ ∈ almostFlatLogRegion r_in (2 * r_in) (-Real.pi) N,
                JoinedIn (U ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) (4 * r_in)) pstar (Ψ_g w₀)) := by
  intro N hN ω_r ε hω hε
  let K : ℕ := 16 * (N + 3)
  let ω_eff : ℝ := max ω_r 10
  have hω_eff_ge : 10 ≤ ω_eff := le_max_right _ _
  have hω_le : ω_r ≤ ω_eff := le_max_left _ _
  have hω_eff_pos : 0 < ω_eff := by linarith only [hω_eff_ge]
  let c_in : ℝ := 0.10 / ω_eff
  have hc_in_pos : 0 < c_in := by dsimp only [c_in]; positivity
  let δ : ℝ := min (min (cm1PropIII11InitSlabRatio * (0.05 / (ω_eff * 200 * (1200 : ℝ) ^ K)))
    (min ε 1 * c_in / (3 * (2 ^ 30 : ℝ)))) 0.005
  have hδ_pos : 0 < δ := by
    have h1 := cm1PropIII11InitSlabRatio_pos
    have h2 : 0 < min ε 1 := lt_min hε zero_lt_one
    dsimp only [δ]; exact lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  refine ⟨δ, c_in, hδ_pos, hc_in_pos, ?_⟩
  intro M _ _ _ _ Y embedded regular minimal U pstar R hUopen hR hpsU hYps ⟨D, hD⟩ _hUmaps hUfr hUslab hps_vert
  let _instSC : SecondCountableTopology M := embedded.isInducing.secondCountableTopology
  -- Step 1: Extract generic transverse closed disk `U_loc ⊆ U` of radius `R_loc ∈ (0.95 R, 0.99 R)`!
  obtain ⟨R_loc, hRloc_Ioo, htransv_loc, hcomp⟩ :=
    thin_slab_transverse_subball_closed_disk_generic embedded.continuous regular minimal hUopen D hD
      (0 : 𝔼) (r₁ := 0.95 * R) (r₂ := 0.99 * R) (by positivity) (by linarith only [hR])
      (fun q hq => by
        have hqR : dist (coordinateToEuclidean (Y q)) (0 : 𝔼) = R := mem_sphere.mp (hUfr q hq)
        linarith only [hqR, hR])
  obtain ⟨hUloc_open, hps_loc, hcl_sub_U, hcl_comp, hUloc_maps, hUloc_fr, ⟨D_loc, hDloc⟩⟩ :=
    hcomp pstar hpsU (by simp [hYps]; linarith only [hRloc_Ioo.1, hR])
  let U_loc : Set M := connectedComponentIn (U ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) R_loc) pstar
  have hUloc_sub : U_loc ⊆ U := subset_closure.trans hcl_sub_U
  have hR_loc : 0 < R_loc := by linarith only [hRloc_Ioo.1, hR]
  have hUloc_slab : ∀ q ∈ closure U_loc, |Y q 2| ≤ δ * R := fun q hq => hUslab q (hcl_sub_U hq)
  -- Step 2: Set geometric radii `(r_out, r_hi, r_in, r_K, s₀)` and run Stages 4A + 4B!
  let r_out : ℝ := 0.12 * R_loc
  let r_hi : ℝ := 0.17 * R_loc
  let r_in : ℝ := r_out / ω_eff
  let r_K : ℝ := r_in / 2
  let s₀ : ℝ := r_K / (200 * (1200 : ℝ) ^ K)
  have hr_out_pos : 0 < r_out := by dsimp only [r_out]; positivity
  have hr_in_pos : 0 < r_in := by dsimp only [r_in]; positivity
  have hrK_pos : 0 < r_K := by dsimp only [r_K]; positivity
  have hs₀_pos : 0 < s₀ := by dsimp only [s₀]; positivity
  have hc_in_le : c_in * R ≤ r_in := by
    dsimp only [c_in, r_in, r_out]
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith only [hRloc_Ioo.1, hR]) hω_eff_pos.le
  have hω_r_le : ω_r * r_in ≤ r_out := by
    have h1 : ω_r * r_in ≤ ω_eff * r_in := mul_le_mul_of_nonneg_right hω_le hr_in_pos.le
    have h2 : ω_eff * r_in = r_out := mul_div_cancel₀ r_out hω_eff_pos.ne'
    linarith only [h1, h2]
  have hrout_lo : (1 / 10 : ℝ) * R ≤ r_out := by dsimp only [r_out]; linarith only [hRloc_Ioo.1, hR]
  have hrout_hi : r_out ≤ (18 / 100 : ℝ) * R := by dsimp only [r_out]; linarith only [hRloc_Ioo.2, hR]
  have hr_in_lt : r_in < r_out := by
    have h1 : r_out / ω_eff ≤ r_out / 10 := div_le_div_of_nonneg_left hr_out_pos.le (by norm_num) hω_eff_ge
    dsimp only [r_in]; linarith only [h1, hr_out_pos]
  have hrK_mul : (1200 : ℝ) ^ K * (200 * s₀) = r_K := by
    have hne : (200 * (1200 : ℝ) ^ K) ≠ 0 := by positivity
    dsimp only [s₀]; field_simp [hne]
  have h5rK_lt : 5 * r_K < r_hi := by
    have h1 : r_in ≤ r_out / 10 := div_le_div_of_nonneg_left hr_out_pos.le (by norm_num) hω_eff_ge
    dsimp only [r_K, r_out, r_hi] at h1 ⊢; linarith only [h1, hR_loc]
  have hh_init : δ * R ≤ cm1PropIII11InitSlabRatio * s₀ := by
    have hδ1 : δ ≤ cm1PropIII11InitSlabRatio * (0.05 / (ω_eff * 200 * (1200 : ℝ) ^ K)) :=
      (min_le_left _ _).trans (min_le_left _ _)
    have h1 := mul_le_mul_of_nonneg_right hδ1 hR.le
    have hs0_ge : (0.05 / (ω_eff * 200 * (1200 : ℝ) ^ K)) * R ≤ s₀ := by
      have hnum : 0.05 * R ≤ 0.06 * R_loc := by linarith only [hRloc_Ioo.1, hR]
      have hs0_eq : s₀ = (0.06 * R_loc) / (ω_eff * 200 * (1200 : ℝ) ^ K) := by
        dsimp only [s₀, r_K, r_in, r_out]; field_simp; ring
      rw [hs0_eq, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hnum (by positivity)
    exact h1.trans (by
      have h2 := mul_le_mul_of_nonneg_left hs0_ge cm1PropIII11InitSlabRatio_pos.le
      linarith only [h2, mul_assoc cm1PropIII11InitSlabRatio (0.05 / (ω_eff * 200 * (1200 : ℝ) ^ K)) R])
  have h200s0_lt : 200 * s₀ < r_hi := by
    have hpow : (1 : ℝ) ≤ (1200 : ℝ) ^ K := one_le_pow₀ (by norm_num)
    have h1 : 200 * s₀ ≤ r_K := by rw [← hrK_mul]; nlinarith only [hpow, hs₀_pos]
    linarith only [h1, h5rK_lt, hrK_pos]
  obtain ⟨θ₀, Ψ₀, u₀, Γ_bot₀, Γ_mid₀, Γ_top₀, hθ₀_lo, hθ₀_hi, hΓb_sub, hΓm_sub, hΓt_sub,
      hΓb_t, hΓm_t, hΓt_t, hΓb_c, hΓm_c, hΓt_c, hΓ_near, hΨ₀_c, hΨ₀_p, hslice₀⟩ :=
    cm1_propIII11_initial_sector embedded regular minimal hR_loc hUloc_open hps_loc hYps D_loc hDloc
      hUloc_maps hUloc_fr htransv_loc hps_vert hs₀_pos le_rfl h200s0_lt
      (by dsimp only [r_hi]; linarith only [hR_loc]) (by dsimp only [r_hi]; linarith only [hR_loc])
      hh_init hUloc_slab
  let st₀ : CM1PropIII11SectorState Y U_loc pstar s₀ (200 * s₀) r_hi (δ * R) θ₀ :=
    ⟨Ψ₀, u₀, Γ_bot₀, Γ_mid₀, Γ_top₀, hΓb_sub, hΓm_sub, hΓt_sub, hΓb_t, hΓm_t, hΓt_t,
     hΓb_c, hΓm_c, hΓt_c, hΓ_near, hΨ₀_c, hΨ₀_p, hslice₀⟩
  obtain ⟨Ψ_raw, u_raw, hΨ_c, hΨ_p, hjoin_conn⟩ :=
    cm1_propIII11_spiral_sectors embedded regular minimal hR_loc hUloc_open hps_loc D_loc hDloc
      hUloc_maps hUloc_fr htransv_loc K hs₀_pos (by rw [hrK_mul]; linarith only [h5rK_lt, hrK_pos])
      (by dsimp only [r_hi]; linarith only [hR_loc]) hh_init hUloc_slab st₀
  rw [hrK_mul] at hΨ_c hΨ_p hjoin_conn
  -- Step 3: Non-closing + chirality dichotomy + `InjOn` + `AlmostFlatMultigraph`!
  let Ψ_g : ℂ → M := fun w => Ψ_raw (w + logarithmicGraphStep)
  let u_g : ℂ → ℝ := fun w => u_raw (w + logarithmicGraphStep)
  obtain ⟨hΨ_inj, hdich⟩ := cm1_propIII11_no_closing_and_inj embedded regular minimal hR_loc hUloc_open hps_loc
    hYps D_loc hDloc hUloc_fr hcl_comp hps_vert hN hrK_pos (by dsimp only [r_K]; ring) hr_in_lt h5rK_lt
    (by dsimp only [r_out, r_hi]; linarith only [hR_loc]) (by dsimp only [r_hi]; linarith only [hR_loc])
    (by have hδ3 : δ ≤ 0.005 := min_le_right _ _; linarith only [mul_le_mul_of_nonneg_right hδ3 hR.le, hRloc_Ioo.1, hR])
    hUloc_slab hθ₀_lo hθ₀_hi hΨ_c hΨ_p hjoin_conn
  have hh_osc : 3 * (δ * R) ≤ min ε 1 * r_in / (2 ^ 30 : ℝ) := by
    have hδ2 : δ ≤ min ε 1 * c_in / (3 * (2 ^ 30 : ℝ)) := (min_le_left _ _).trans (min_le_right _ _)
    have h1 := mul_le_mul_of_nonneg_right hδ2 hR.le
    have h2 : 3 * (min ε 1 * c_in / (3 * (2 ^ 30 : ℝ)) * R) = min ε 1 * (c_in * R) / (2 ^ 30 : ℝ) := by ring
    have h3 : min ε 1 * (c_in * R) / (2 ^ 30 : ℝ) ≤ min ε 1 * r_in / (2 ^ 30 : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc_in_le (le_min hε.le zero_le_one)) (by positivity)
    linarith only [h1, h2, h3]
  have hmg := cm1_propIII11_small_osc_multigraph regular minimal hrK_pos (by dsimp only [r_K]; ring) hr_in_lt
    (by dsimp only [r_out, r_hi]; linarith only [hR_loc]) hε hθ₀_lo hθ₀_hi hh_osc hΨ_c
    (fun w hw => let h := hΨ_p w hw; ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
  -- Step 4: Membership `Ψ_g w ∈ U` and inner connectedness at `w₀ = log (1.5 * r_in) + i (-π + π/4)`!
  let θ_K : ℝ := θ₀ + (K : ℝ) * (Real.pi / 8)
  have hθK_eq : θ_K = θ₀ + 2 * Real.pi * ((N : ℝ) + 3) := by dsimp only [θ_K, K]; push_cast; ring
  let S_K : Set ℂ := {w : ℂ | Real.log r_K < w.re ∧ w.re < Real.log r_hi ∧ θ₀ - Real.pi / 5 < w.im ∧ w.im < θ_K + Real.pi / 5}
  have hshift_in : ∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) N, w + logarithmicGraphStep ∈ S_K := fun w hw => by
    have hre : (w + logarithmicGraphStep).re = w.re := by simp [logarithmicGraphStep]
    have him : (w + logarithmicGraphStep).im = w.im + 2 * Real.pi := by simp [logarithmicGraphStep]
    exact ⟨by rw [hre]; exact (Real.log_lt_log hrK_pos (by dsimp only [r_K]; linarith only [hr_in_pos])).trans hw.1,
      by rw [hre]; exact hw.2.1.trans (Real.log_lt_log hr_out_pos (by dsimp only [r_out, r_hi]; linarith only [hR_loc])),
      by rw [him]; linarith only [hw.2.2.1, hθ₀_hi, Real.pi_pos],
      by rw [him, hθK_eq]; nlinarith only [hw.2.2.2, hθ₀_lo, Real.pi_pos]⟩
  have hΨ_U : ∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) N, Ψ_g w ∈ U := fun w hw =>
    hUloc_sub (hΨ_p _ (hshift_in w hw)).1
  let w₀ : ℂ := (Real.log (1.5 * r_in) : ℂ) + ((-Real.pi + Real.pi / 4 : ℝ) : ℂ) * I
  have hw₀_mem : w₀ ∈ almostFlatLogRegion r_in (2 * r_in) (-Real.pi) N := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact ⟨by simp [w₀]; exact Real.log_lt_log hr_in_pos (by linarith only [hr_in_pos]),
      by simp [w₀]; exact Real.log_lt_log (by positivity) (by linarith only [hr_in_pos]),
      by simp [w₀]; linarith only [Real.pi_pos], by simp [w₀]; nlinarith only [hN1, Real.pi_pos]⟩
  have hjoin_w0 : JoinedIn (U ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) (4 * r_in)) pstar (Ψ_g w₀) := by
    have h1 : JoinedIn (U ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) (4 * r_in))
        pstar (Ψ_raw ((Real.log (1.5 * r_K) : ℂ) + (θ_K : ℂ) * I)) :=
      hjoin_conn.mono fun q hq => ⟨hUloc_sub hq.1, ball_subset_ball (by dsimp only [r_K]; linarith only [hr_in_pos]) hq.2⟩
    let w_st : ℂ := (Real.log (1.5 * r_K) : ℂ) + (θ_K : ℂ) * I
    let w_en : ℂ := w₀ + logarithmicGraphStep
    have hwst_in : w_st ∈ S_K := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      exact ⟨by simp [w_st]; exact Real.log_lt_log hrK_pos (by linarith only [hrK_pos]),
        by simp [w_st]; exact Real.log_lt_log (by positivity) (by linarith only [h5rK_lt, hrK_pos]),
        by simp [w_st]; rw [hθK_eq]; nlinarith only [hN1, Real.pi_pos], by simp [w_st]; linarith only [Real.pi_pos]⟩
    have hwen_in : w_en ∈ S_K := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hre : w_en.re = Real.log (1.5 * r_in) := by simp [w_en, w₀, logarithmicGraphStep]
      have him : w_en.im = Real.pi + Real.pi / 4 := by simp [w_en, w₀, logarithmicGraphStep]; ring
      exact ⟨by rw [hre]; exact Real.log_lt_log hrK_pos (by dsimp only [r_K]; linarith only [hr_in_pos]),
        by rw [hre]; exact Real.log_lt_log (by positivity) (by dsimp only [r_K] at h5rK_lt; linarith only [h5rK_lt, hr_in_pos]),
        by rw [him]; linarith only [hθ₀_hi, Real.pi_pos],
        by rw [him, hθK_eq]; nlinarith only [hθ₀_lo, hN1, Real.pi_pos]⟩
    let seg : ℝ → ℂ := fun s => ((1 - s : ℝ) : ℂ) * w_st + (s : ℂ) * w_en
    have hseg_c : Continuous seg :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).add
        (Complex.continuous_ofReal.mul continuous_const)
    have hSK_conv : Convex ℝ S_K := by
      intro x hx y hy a b ha hb hab
      have hre : (a • x + b • y).re = a * x.re + b * y.re := by
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have him : (a • x + b • y).im = a * x.im + b * y.im := by
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hre]; rcases eq_or_lt_of_le ha with rfl | ha'
        · simp at hab; subst hab; simpa using hy.1
        · have h1 := mul_lt_mul_of_pos_left hx.1 ha'; have h2 := mul_le_mul_of_nonneg_left hy.1.le hb
          have h3 : a * Real.log r_K + b * Real.log r_K = Real.log r_K := by rw [← add_mul, hab, one_mul]
          linarith only [h1, h2, h3]
      · rw [hre]; rcases eq_or_lt_of_le ha with rfl | ha'
        · simp at hab; subst hab; simpa using hy.2.1
        · have h1 := mul_lt_mul_of_pos_left hx.2.1 ha'; have h2 := mul_le_mul_of_nonneg_left hy.2.1.le hb
          have h3 : a * Real.log r_hi + b * Real.log r_hi = Real.log r_hi := by rw [← add_mul, hab, one_mul]
          linarith only [h1, h2, h3]
      · rw [him]; rcases eq_or_lt_of_le ha with rfl | ha'
        · simp at hab; subst hab; simpa using hy.2.2.1
        · have h1 := mul_lt_mul_of_pos_left hx.2.2.1 ha'; have h2 := mul_le_mul_of_nonneg_left hy.2.2.1.le hb
          have h3 : a * (θ₀ - Real.pi / 5) + b * (θ₀ - Real.pi / 5) = θ₀ - Real.pi / 5 := by rw [← add_mul, hab, one_mul]
          linarith only [h1, h2, h3]
      · rw [him]; rcases eq_or_lt_of_le ha with rfl | ha'
        · simp at hab; subst hab; simpa using hy.2.2.2
        · have h1 := mul_lt_mul_of_pos_left hx.2.2.2 ha'; have h2 := mul_le_mul_of_nonneg_left hy.2.2.2.le hb
          have h3 : a * (θ_K + Real.pi / 5) + b * (θ_K + Real.pi / 5) = θ_K + Real.pi / 5 := by rw [← add_mul, hab, one_mul]
          linarith only [h1, h2, h3]
    have hseg_in : ∀ s ∈ Icc (0 : ℝ) 1, seg s ∈ S_K := fun s hs => by
      have heq : seg s = (1 - s) • w_st + s • w_en := by simp [seg, Complex.real_smul]
      rw [heq]; exact hSK_conv hwst_in hwen_in (by linarith only [hs.2]) hs.1 (by ring)
    have h2 : JoinedIn (U ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) (4 * r_in)) (Ψ_raw w_st) (Ψ_g w₀) := by
      refine ⟨{ toFun := fun t => Ψ_raw (seg t.1)
                continuous_toFun := hΨ_c.comp_continuous (hseg_c.comp continuous_subtype_val) fun t => hseg_in t.1 t.2
                source' := by simp [seg]
                target' := by simp [seg, w_en, Ψ_g] }, fun t => ?_⟩
      have hp := hΨ_p _ (hseg_in t.1 t.2)
      refine ⟨hUloc_sub hp.1, mem_ball_zero_iff.mpr ?_⟩
      have hre_hi : Real.exp (seg t.1).re ≤ 1.5 * r_in := by
        have hw1 : w_st.re ≤ Real.log (1.5 * r_in) := by
          simp [w_st]; exact Real.log_le_log (by positivity) (by dsimp only [r_K]; linarith only [hr_in_pos])
        have hw2 : w_en.re ≤ Real.log (1.5 * r_in) := by simp [w_en, w₀, logarithmicGraphStep]
        have hre_eq : (seg t.1).re = (1 - t.1) * w_st.re + t.1 * w_en.re := by simp [seg]
        rw [← Real.exp_log (by positivity : (0 : ℝ) < 1.5 * r_in)]
        exact Real.exp_le_exp.mpr (by rw [hre_eq]; nlinarith only [hw1, hw2, t.2.1, t.2.2])
      have hsq : ‖coordinateToEuclidean (Y (Ψ_raw (seg t.1)))‖ ^ 2 = Real.exp (seg t.1).re ^ 2 + (u_raw (seg t.1)) ^ 2 := by
        rw [hp.2.1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [coordinateToEuclidean_apply, logarithmicGraph, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.exp_re, Complex.exp_im,
          Real.norm_eq_abs, sq_abs]
        linear_combination Real.exp (seg t.1).re ^ 2 * Real.cos_sq_add_sin_sq (seg t.1).im
      have hu_le : |u_raw (seg t.1)| ≤ r_in := hp.2.2.2.1.trans (by
        have hm := min_le_right ε 1; nlinarith only [hh_osc, hm, hr_in_pos])
      have hu_sq : (u_raw (seg t.1)) ^ 2 ≤ r_in ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu_le 2
      have he_sq : Real.exp (seg t.1).re ^ 2 ≤ (1.5 * r_in) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hre_hi 2
      show ‖coordinateToEuclidean (Y (Ψ_raw (seg t.1)))‖ < 4 * r_in
      nlinarith only [hsq, he_sq, hu_sq, hr_in_pos, norm_nonneg (coordinateToEuclidean (Y (Ψ_raw (seg t.1))))]
    exact h1.trans h2
  exact ⟨r_in, r_out, Ψ_g, u_g, hc_in_le, hω_r_le, hrout_lo, hrout_hi, hmg, hΨ_U, hΨ_inj, hdich, w₀, hw₀_mem, hjoin_w0⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_prop_III_1_1
