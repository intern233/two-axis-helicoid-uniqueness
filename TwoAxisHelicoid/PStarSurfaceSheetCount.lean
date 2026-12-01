import TwoAxisHelicoid.PStarSurfaceSCRect

/-!
# Surface Bridge Module 4B-2: Surface Lemma AL (`pstar_surface_lemma_AL`)

Applies `pstar_sc_trapezoid_induction` (`TwoAxisHelicoid.PStarSurfaceSCInduction`) and
`pstar_sc_rect_dist_bounds` / `pstar_sc_rect_area_bound` (`TwoAxisHelicoid.PStarSurfaceSCRect`) to construct
a connected nonempty subset `G_SC ⊆ V₀` inside `(oh.SigmaMinus \ oh.Ehat) ∩ {R_in * s < d(yV, ·) < t / 2}`
with `Area_{V₀}(G_SC) ≥ ENNReal.ofReal ((M_sh / 100) * t ^ 2 * Real.log (t / s))`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceSheetCount

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology Matrix
  InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal Matrix RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ## 2. Surface Lemma AL (`pstar_surface_lemma_AL`) -/

/-- **Surface Lemma AL (`pstar_surface_lemma_AL`):**
For any `M_sh ≥ 1` and `C₁bar ≥ 1`, produces uniform scale thresholds `C_AL_t, C_AL_loc ≥ 1`
(depending ONLY on `(N, ε, C₁, C₁bar, M_sh)`) such that under the ambient weighted curvature bound
`κ(q) ≤ C₁bar / |q - y|` on `(oh.SigmaMinus ∪ oh.Ehat) ∩ {8 s < |· - y| < 12 t}`, there exists a
connected nonempty subset `G_SC ⊆ V₀` lying in
`(oh.SigmaMinus \ oh.Ehat) ∩ {pstarWedgeRin N ε C₁ * s < d_{V₀}(yV, ·) < t / 2}` with
`Area_{V₀}(G_SC) ≥ ENNReal.ofReal ((M_sh / 100) * t ^ 2 * Real.log (t / s))`. -/
theorem pstar_surface_lemma_AL
    {N : ℕ} {ε C₁ C₂ C₃ C₁bar M_sh : ℝ}
    (hN : 2 * utsGrowthSheets + 24 ≤ (N : ℝ))
    (hε0 : 0 < ε) (hε1000 : ε ≤ 1 / 1000)
    (htiny : ε ^ 2 * utsMgTinyConstant ≤ 1 / 2)
    (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100)
    (_hC₁ : 1 ≤ C₁) (hC₂ : 8 ≤ C₂) (hC₁bar : 1 ≤ C₁bar) (hM : 1 ≤ M_sh) :
    ∃ (C_AL_t C_AL_loc : ℝ), 1 ≤ C_AL_t ∧ 1 ≤ C_AL_loc ∧
      ∀ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
        {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
        (d : ThinSlabVerticalDisk M Y V r β₀)
        {y : M} {s R_loc t : ℝ},
        0 < s →
        dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r →
        C_AL_t * s ≤ t →
        C_AL_loc * C₂ * t < R_loc →
        ∀ (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
          (oh : ThinSlabOtherHalfData d g)
          {V₀ : Type} [TopologicalSpace V₀] [T2Space V₀] [ChartedSpace ℂ V₀]
          [IsManifold 𝓘(ℝ,ℂ) ∞ V₀] [SigmaCompactSpace V₀]
          (g_m : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀)
          (ιV : V₀ → M) (yV : V₀),
          ιV yV = y →
          (∀ q ∈ V, ∃ v : V₀, ιV v = q) →
          IsEmbedding (Y ∘ ιV) →
          ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ (Y ∘ ιV) →
          (∀ (q : V₀) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
            ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q v,
              mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q w⟫ =
            g_m.inner q v w) →
          (∀ q : V₀, RegularImmersionChart (Y ∘ ιV) (chartAt ℂ q)) →
          (∀ q : V₀, coordinateMeanCurvature ((Y ∘ ιV) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0) →
          ∀ {N_V : V₀ → SurfaceEuclideanSpace}, Continuous N_V → (∀ q, ‖N_V q‖ = 1) →
          (∀ q v, ⟪coordinateToEuclidean
            (fderiv ℝ ((Y ∘ ιV) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N_V q⟫ = 0) →
          (∀ q : V₀, surfaceCurvatureScale (Y ∘ ιV) q = surfaceCurvatureScale Y (ιV q)) →
          (∀ (p : V₀) {ρ : ℝ}, 0 ≤ ρ →
            dist (coordinateToEuclidean (Y (ιV p))) 0 + 2 * ρ < 2 * r →
            IsClosed (range (Y ∘ ιV) ∩ closedBall ((Y ∘ ιV) p) ρ)) →
          (∀ (p : V₀) {ρ : ℝ}, 0 ≤ ρ →
            dist (coordinateToEuclidean (Y (ιV p))) 0 + ρ < 2 * r →
            IsCompact {q : V₀ | riemannianEDistOf g_m p q ≤ ENNReal.ofReal ρ}) →
          (∀ (p : V₀) {ρ : ℝ}, 0 < ρ →
            dist (coordinateToEuclidean (Y (ιV p))) 0 + ρ < 2 * r →
            ∀ q : V₀, riemannianEDistOf g_m p q < ENNReal.ofReal ρ ↔
              thinSlabIntrinsicEDist d (ιV p) (ιV q) < ENNReal.ofReal ρ) →
          (∀ q : M, q ∈ oh.SigmaMinus ∪ oh.Ehat →
            8 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) →
            dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < 12 * t →
            surfaceCurvatureScale Y q ≤
              C₁bar / dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y))) →
          ∃ G_SC : Set V₀,
          G_SC.Nonempty ∧
          IsPreconnected G_SC ∧
          (∀ q ∈ G_SC, ιV q ∈ oh.SigmaMinus ∧ ιV q ∉ oh.Ehat ∧
            ENNReal.ofReal (pstarWedgeRin N ε C₁ * s) < riemannianEDistOf g_m yV q ∧
            riemannianEDistOf g_m yV q < ENNReal.ofReal (t / 2)) ∧
          ENNReal.ofReal ((M_sh / 100) * t ^ 2 * Real.log (t / s)) ≤
            riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := V₀) g_m G_SC := by
  classical
  have hpi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hC₁_pos : 0 < C₁bar := by linarith only [hC₁bar]
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  set c : ℝ := pstarSCSlope M_sh
  have hc_ge6 : 6 < c := by dsimp only [c, pstarSCSlope]; nlinarith only [hM, hpi3]
  have hc_pos : 0 < c := by linarith only [hc_ge6]
  obtain ⟨N_α, hNα, hrot⟩ := pstar_log_gradient_wide_rotated_neg (pstar_SC_alpha_pos (by linarith only [hM]))
  set δ_h : ℝ := 1 / (64000 * C₁bar)
  have hδh_pos : 0 < δ_h := by dsimp only [δ_h]; positivity
  set F_dep : ℝ := pstarSCDepthFactor M_sh N_α δ_h
  have hF_pos : 0 < F_dep := pstarSCDepthFactor_pos hM hNα
  set B_target : ℝ := 1 / (40000000 * C₁bar * F_dep)
  have hBt_pos : 0 < B_target := by dsimp only [B_target]; positivity
  set C_uts : ℝ := minimalGraphSeparationHarnackConstant ^ (64 * N + 8) * (pstarUTSConst * ε)
  have hCuts_nn : 0 ≤ C_uts := by
    have hCH : 0 ≤ minimalGraphSeparationHarnackConstant := (lt_of_lt_of_le zero_lt_one sector_harnack_constant_one_le).le
    have hU : 0 ≤ pstarUTSConst := by unfold pstarUTSConst; have := utsPairFactor_pos; positivity
    dsimp only [C_uts]; positivity
  set M_buf : ℝ := max (4 * (C_uts + 1) / B_target) 16
  have hMbuf_16 : 16 ≤ M_buf := le_max_right _ _
  have hMbuf_pos : 0 < M_buf := by linarith only [hMbuf_16]
  set A_0 : ℝ := max (M_buf ^ 2 * pstarWedgeR0Fac) (max (2 * pstarWedgeRin N ε C₁) 100)
  have hA0_100 : 100 ≤ A_0 := (le_max_right _ _).trans (le_max_right _ _)
  have hA0_pos : 0 < A_0 := by linarith only [hA0_100]
  have hA0_rin : 2 * pstarWedgeRin N ε C₁ ≤ A_0 := (le_max_left _ _).trans (le_max_right _ _)
  have hA0_uts : M_buf ^ 2 * pstarWedgeR0Fac ≤ A_0 := le_max_left _ _
  set D_anc : ℝ := 3 + 4 * Real.pi * (N : ℝ) + 2 * A_0
  have hDanc_pos : 0 < D_anc := by dsimp only [D_anc]; positivity
  set C_AL_t : ℝ := max (32 * D_anc) ((12 * c * A_0 * Real.exp (Real.pi + 4)) ^ 4)
  set C_AL_loc : ℝ := max (4 * Real.exp (utsGrowthSheets + 1) * M_buf ^ 2) 64
  have hCALt_ge1 : 1 ≤ C_AL_t := (by linarith only [hA0_100, show (0 : ℝ) ≤ 4 * Real.pi * (N : ℝ) by positivity] :
    (1 : ℝ) ≤ 32 * D_anc).trans (le_max_left _ _)
  have hCALloc_ge1 : 1 ≤ C_AL_loc := (by norm_num : (1 : ℝ) ≤ 64).trans (le_max_right _ _)
  refine ⟨C_AL_t, C_AL_loc, hCALt_ge1, hCALloc_ge1, ?_⟩
  intro M _ _ _ _ Y V r β₀ d y s R_loc t hs hRloc_ball ht_lo hRloc_hi g oh
    V₀ _ _ _ _ _ g_m ιV yV hιV_y hιV_surjV hEmbV hSmV hIsoV hRegV hMinV
    N_V hN_cont hN_unit hN_perp hCurvV hPropV hCompV hEdistV hcurv_amb
  have ht_pos : 0 < t := by nlinarith only [hCALt_ge1, hs, ht_lo]
  have hRloc_64 : 64 * C₂ * t < R_loc := by
    have h1 : 64 ≤ C_AL_loc := le_max_right _ _
    have h2 : 64 * C₂ * t ≤ C_AL_loc * C₂ * t := by
      have : 0 ≤ C₂ * t := mul_nonneg hC₂_pos.le ht_pos.le
      nlinarith only [h1, this]
    linarith only [h2, hRloc_hi]
  have h100s_lt_t4 : 100 * s < t / 4 := by
    have h1 : 32 * D_anc * s ≤ t := (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le).trans ht_lo
    have h2 : 0 ≤ 4 * Real.pi * (N : ℝ) := by positivity
    dsimp only [D_anc] at h1; nlinarith only [h1, hA0_100, h2, hs]
  have hRloc_100 : 100 * C₂ * s < R_loc := by nlinarith only [h100s_lt_t4, hRloc_64, hC₂_pos, hs]
  have hRloc_pos : 0 < R_loc := by nlinarith only [hRloc_100, hC₂_pos, hs]
  -- Step 1: Canonical SC frame normalization + lift `Ψ_g` into `V₀`.
  obtain ⟨T_sc, Ψ_g, u_g, hTsc_orth, hΨ_inj, hΨ_V, hΨ_gr, -, hΨ_sl, hΨ_mg, hΨ_ht, hΨ_curv,
    hΨ_neg, hΨ_buf, hΨ_avoid, hΨ_uts, ⟨θ_near, hθn_lo, hθn_hi, hθn_edist⟩⟩ :=
    pstar_surface_sc_normalize_frame d g oh hN hs hε0 hε1000 htiny hNε hC₂ hRloc_100
  let Ω_g := almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (-(2 * Real.pi * (N : ℝ))) N
  let liftV : M → V₀ := fun q => if hq : q ∈ V then (hιV_surjV q hq).choose else yV
  have hlift_eq : ∀ q ∈ V, ιV (liftV q) = q := fun q hq => by
    simp only [liftV, hq, ↓reduceDIte]; exact (hιV_surjV q hq).choose_spec
  let Ψ_gV : ℂ → V₀ := liftV ∘ Ψ_g
  have hΨgV_eq : ∀ w ∈ Ω_g, ιV (Ψ_gV w) = Ψ_g w := fun w hw => hlift_eq (Ψ_g w) (hΨ_V w hw)
  have hΨgV_inj : InjOn Ψ_gV Ω_g := fun w₁ hw₁ w₂ hw₂ heq =>
    hΨ_inj hw₁ hw₂ (by rw [← hΨgV_eq w₁ hw₁, ← hΨgV_eq w₂ hw₂, heq])
  -- Step 2: Check UTS base bound on `[x_0, x_right]` (`x_0 = log(A_0 * s)`, `x_right = log(t / 4)`).
  set x_0 : ℝ := Real.log (A_0 * s)
  set x_right : ℝ := Real.log (t / 4)
  set R₀ : ℝ := pstarWedgeR0Fac * s
  have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; have := pstarWedgeR0Fac_gt_one; positivity
  have hA0s_lt_t12c : 12 * c * (A_0 * s) * Real.exp (Real.pi + 4) ≤ t := by
    have hpow : (12 * c * A_0 * Real.exp (Real.pi + 4)) ^ 4 ≤ C_AL_t := le_max_right _ _
    have hbase_ge1 : (1 : ℝ) ≤ 12 * c * A_0 * Real.exp (Real.pi + 4) := by
      have hexp1 : (1 : ℝ) < Real.exp (Real.pi + 4) := Real.one_lt_exp_iff.mpr (by positivity)
      have h12 : (1 : ℝ) ≤ 12 * c * A_0 := by nlinarith only [hc_ge6, hA0_100]
      nlinarith only [h12, hexp1]
    have hle4 : 12 * c * A_0 * Real.exp (Real.pi + 4) ≤ (12 * c * A_0 * Real.exp (Real.pi + 4)) ^ 4 :=
      le_self_pow₀ hbase_ge1 (by norm_num)
    have h1 := mul_le_mul_of_nonneg_right (hle4.trans hpow) hs.le
    linarith only [h1, ht_lo, show 12 * c * (A_0 * s) * Real.exp (Real.pi + 4) =
      12 * c * A_0 * Real.exp (Real.pi + 4) * s by ring]
  have hx0_lt_xR : x_0 < x_right := Real.log_lt_log (by positivity) (by
    have h1 : (1 : ℝ) < Real.exp (Real.pi + 4) := Real.one_lt_exp_iff.mpr (by positivity)
    have h12 : (4 : ℝ) < 12 * c * Real.exp (Real.pi + 4) := by nlinarith only [hc_ge6, h1]
    have hA0s_pos : 0 < A_0 * s := mul_pos hA0_pos hs
    have hmul : 4 * (A_0 * s) < 12 * c * (A_0 * s) * Real.exp (Real.pi + 4) := by
      nlinarith only [h12, hA0s_pos]
    linarith only [hmul, hA0s_lt_t12c])
  have hratio_gt1 : 1 < M_buf ^ 2 * (t / 4) / R₀ := by
    rw [one_lt_div hR₀_pos]
    have h1 : A_0 * s < t / 4 := by
      have h2 := Real.exp_lt_exp.mpr hx0_lt_xR
      rwa [Real.exp_log (by positivity), Real.exp_log (by positivity)] at h2
    have hmb : (1 : ℝ) ≤ M_buf ^ 2 := by nlinarith only [hMbuf_16]
    have h2 : R₀ ≤ A_0 * s := by
      have h3 : pstarWedgeR0Fac ≤ A_0 := by nlinarith only [hA0_uts, hmb, pstarWedgeR0Fac_gt_one]
      dsimp only [R₀]; nlinarith only [h3, hs]
    nlinarith only [h1, h2, hmb, hR₀_pos]
  set k_uts : ℕ := Nat.ceil (Real.logb 2 (M_buf ^ 2 * (t / 4) / R₀))
  have h2k_lo : M_buf ^ 2 * (t / 4) ≤ 2 ^ k_uts * R₀ := by
    have hlog := Nat.le_ceil (Real.logb 2 (M_buf ^ 2 * (t / 4) / R₀))
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog
    rw [Real.rpow_logb zero_lt_two (by norm_num) (by positivity), Real.rpow_natCast] at hpow
    exact (div_le_iff₀ hR₀_pos).mp hpow
  have h2k_hi : 2 ^ k_uts * R₀ < 2 * M_buf ^ 2 * (t / 4) := by
    have hpos_l : 0 < Real.logb 2 (M_buf ^ 2 * (t / 4) / R₀) := Real.logb_pos (by norm_num) hratio_gt1
    have hlt := Nat.ceil_lt_add_one hpos_l.le
    have hpow := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt
    rw [Real.rpow_add zero_lt_two, Real.rpow_logb zero_lt_two (by norm_num) (by positivity),
      Real.rpow_one, Real.rpow_natCast] at hpow
    have hm := mul_lt_mul_of_pos_right hpow hR₀_pos
    rw [show M_buf ^ 2 * (t / 4) / R₀ * 2 * R₀ = 2 * M_buf ^ 2 * (t / 4) by field_simp [hR₀_pos.ne']] at hm
    exact hm
  have huts_base : ∀ x ∈ Icc x_0 x_right,
      -sublinearSepSeparation u_g ((x : ℂ) + (-(3 * Real.pi) : ℂ) * I) ≤ B_target * Real.exp x := by
    intro x hx
    have hexp_lo : M_buf ^ 2 * R₀ ≤ Real.exp x := by
      have h1 : A_0 * s ≤ Real.exp x := by
        rw [← Real.exp_log (by positivity : 0 < A_0 * s)]; exact Real.exp_le_exp.mpr hx.1
      dsimp only [R₀]; nlinarith only [h1, hA0_uts, hs]
    have hexp_hi : Real.exp x ≤ t / 4 := by
      rw [← Real.exp_log (by positivity : 0 < t / 4)]; exact Real.exp_le_exp.mpr hx.2
    have he2_lt : Real.exp 2 < M_buf ^ 2 := by
      have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have h1p : 0 < Real.exp 1 := Real.exp_pos 1
      have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
      nlinarith only [h1, h1p, h2, hMbuf_16]
    have hx_lo2 : Real.log R₀ + 2 ≤ x := by
      have h1 : R₀ * Real.exp 2 < Real.exp x := by nlinarith only [he2_lt, hexp_lo, hR₀_pos]
      have h2 := Real.log_lt_log (by positivity) h1
      rw [Real.log_mul hR₀_pos.ne' (Real.exp_pos 2).ne', Real.log_exp, Real.log_exp] at h2
      exact h2.le
    have hx_hi2 : x ≤ Real.log (2 ^ (k_uts + 1) * R₀) - 2 := by
      have h1 : Real.exp x * Real.exp 2 < 2 ^ (k_uts + 1) * R₀ := by
        have h2 : 2 ^ (k_uts + 1) * R₀ = 2 * (2 ^ k_uts * R₀) := by ring
        have h3 : Real.exp x * Real.exp 2 < (t / 4) * M_buf ^ 2 := by
          nlinarith only [hexp_hi, he2_lt, Real.exp_pos 2, Real.exp_pos x]
        have h2k_pos : 0 < 2 ^ k_uts * R₀ := by positivity
        nlinarith only [h2, h2k_lo, h3, h2k_pos]
      have h2 := Real.log_lt_log (by positivity) h1
      rw [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos 2).ne', Real.log_exp, Real.log_exp] at h2
      linarith only [h2]
    have hlow_s : s / 4 ≤ Real.exp (-(utsGrowthSheets + 1)) * R₀ := by
      dsimp only [R₀, pstarWedgeR0Fac]
      rw [← mul_assoc, ← Real.exp_add, show -(utsGrowthSheets + 1) + (utsGrowthSheets + 2) = 1 by ring]
      have := Real.add_one_le_exp (1 : ℝ); nlinarith only [this, hs]
    have hhigh_r : Real.exp (utsGrowthSheets + 1) * (2 ^ k_uts * R₀) ≤ R_loc / (2 * C₂) := by
      have h1 : 4 * Real.exp (utsGrowthSheets + 1) * M_buf ^ 2 ≤ C_AL_loc := le_max_left _ _
      rw [le_div_iff₀ (by positivity : 0 < 2 * C₂)]
      have h2 : Real.exp (utsGrowthSheets + 1) * (2 ^ k_uts * R₀) * (2 * C₂) <
          (4 * Real.exp (utsGrowthSheets + 1) * M_buf ^ 2) * C₂ * t := by
        have hm1 := mul_lt_mul_of_pos_left h2k_hi (Real.exp_pos (utsGrowthSheets + 1))
        have hm2 := mul_lt_mul_of_pos_right hm1 (show 0 < 2 * C₂ by positivity)
        have heq : Real.exp (utsGrowthSheets + 1) * (2 * M_buf ^ 2 * (t / 4)) * (2 * C₂) =
            Real.exp (utsGrowthSheets + 1) * M_buf ^ 2 * C₂ * t := by ring
        have hpos_r : 0 < Real.exp (utsGrowthSheets + 1) * M_buf ^ 2 * C₂ * t := by positivity
        linarith only [hm2, heq, hpos_r]
      have h3 : (4 * Real.exp (utsGrowthSheets + 1) * M_buf ^ 2) * C₂ * t ≤ C_AL_loc * C₂ * t := by
        have : 0 ≤ C₂ * t := mul_nonneg hC₂_pos.le ht_pos.le; nlinarith only [h1, this]
      linarith only [h2, h3, hRloc_hi]
    have hu := hΨ_uts hR₀_pos (by linarith only [hx_lo2, hx_hi2]) hlow_s hhigh_r x hx_lo2 hx_hi2
    have hsq1 : Real.sqrt (R₀ / Real.exp x) ≤ 1 / M_buf := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / M_buf)]
      apply Real.sqrt_le_sqrt
      rw [div_pow, one_pow, div_le_div_iff₀ (Real.exp_pos x) (by positivity)]
      linarith only [hexp_lo]
    have hsq2 : Real.sqrt (Real.exp x / (2 ^ (k_uts + 1) * R₀)) ≤ 1 / M_buf := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / M_buf)]
      apply Real.sqrt_le_sqrt
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : 2 ^ (k_uts + 1) * R₀ = 2 * (2 ^ k_uts * R₀) := by ring
      have hmb_nn : 0 ≤ M_buf ^ 2 := sq_nonneg M_buf
      have h2k_pos : 0 < 2 ^ k_uts * R₀ := by positivity
      nlinarith only [h2, h2k_lo, hexp_hi, hmb_nn, h2k_pos]
    have hcoeff : C_uts * (Real.sqrt (Real.exp x / (2 ^ (k_uts + 1) * R₀)) + Real.sqrt (R₀ / Real.exp x)) ≤
        B_target := by
      have hsum : Real.sqrt (Real.exp x / (2 ^ (k_uts + 1) * R₀)) + Real.sqrt (R₀ / Real.exp x) ≤ 2 / M_buf := by
        rw [show (2 : ℝ) / M_buf = 1 / M_buf + 1 / M_buf by ring]
        exact add_le_add hsq2 hsq1
      have hmb : 4 * (C_uts + 1) / B_target ≤ M_buf := le_max_left _ _
      have hmb2 : 4 * (C_uts + 1) ≤ M_buf * B_target := (div_le_iff₀ hBt_pos).mp hmb
      have h2mb : C_uts * (2 / M_buf) ≤ B_target := by
        rw [show C_uts * (2 / M_buf) = (2 * C_uts) / M_buf by ring, div_le_iff₀ hMbuf_pos]
        linarith only [hmb2, hCuts_nn, hBt_pos, hMbuf_pos]
      exact (mul_le_mul_of_nonneg_left hsum hCuts_nn).trans h2mb
    refine hu.trans ?_
    have hrearr : minimalGraphSeparationHarnackConstant ^ (64 * N + 8) *
        (pstarUTSConst * ε * (Real.sqrt (Real.exp x / (2 ^ (k_uts + 1) * R₀)) + Real.sqrt (R₀ / Real.exp x)) *
          Real.exp x) =
        C_uts * (Real.sqrt (Real.exp x / (2 ^ (k_uts + 1) * R₀)) + Real.sqrt (R₀ / Real.exp x)) * Real.exp x := by
      dsimp only [C_uts]; ring
    rw [hrearr]; exact mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos x).le
  -- Step 3: Run the height-capped convex-trapezoid induction up to `K_steps`!
  set δ_EP : ℝ := 1 / (32000 * C₁bar)
  set Δφ : ℝ := δ_EP / 4
  have hδ_pos : 0 < δ_EP := by dsimp only [δ_EP]; positivity
  have hΔφ_pos : 0 < Δφ := by dsimp only [Δφ]; positivity
  set K_steps : ℕ := Nat.ceil ((c * (x_right - x_0) + Real.pi) / Δφ) + 1
  have hcap_ge : c * (x_right - x_0) ≤ -Real.pi + (K_steps : ℝ) * Δφ := by
    have h1 := Nat.le_ceil ((c * (x_right - x_0) + Real.pi) / Δφ)
    have h2 : (c * (x_right - x_0) + Real.pi) / Δφ ≤ (K_steps : ℝ) := by
      dsimp only [K_steps]; push_cast; linarith only [h1]
    have h3 := (div_le_iff₀ hΔφ_pos).mp h2
    linarith only [h3]
  have hB_small : pstarSCDepthFactor M_sh N_α (1 / (64000 * C₁bar)) * B_target ≤ 1 / (40000000 * C₁bar) := by
    change F_dep * B_target ≤ 1 / (40000000 * C₁bar)
    dsimp only [B_target]; rw [show F_dep * (1 / (40000000 * C₁bar * F_dep)) = 1 / (40000000 * C₁bar) by
      field_simp [hF_pos.ne', hC₁_pos.ne']]
  obtain ⟨Φ_K, u_K, hgr_K, hmg_K, hneg_K, hagree_K, hpos_K⟩ :=
    pstar_sc_trapezoid_induction d hN hs hε0 hε1000 hNε hC₂ hC₁bar hM hNα hRloc_ball ht_pos hRloc_64
      g oh g_m ιV yV hιV_y hEmbV hSmV hIsoV hRegV hMinV hN_cont hN_unit hN_perp hCurvV hPropV hEdistV
      hcurv_amb hTsc_orth hΨgV_inj (fun w hw => by rw [hΨgV_eq w hw]; exact hΨ_gr w hw)
      hΨ_sl hΨ_mg hΨ_ht (fun w hw => by rw [hΨgV_eq w hw]; exact hΨ_curv w hw)
      hΨ_neg (fun w hw => by
        have hw_Ω : w ∈ Ω_g := ⟨(Real.log_lt_log (by positivity) (by linarith only [hs])).trans hw.1,
          hw.2.1.trans (Real.log_lt_log (by positivity) (div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith only [hC₂]))),
          by have hN2 : (2 : ℝ) ≤ (N : ℝ) := by linarith only [hN, utsGrowthSheets_gt_ten]
             nlinarith only [hw.2.2.1, hN2, hpi],
          by have h1 : w.im < 0 := by have := hw.2.2.2; push_cast at this; linarith only [this]
             have h2 : -(2 * Real.pi * (N : ℝ)) + 2 * Real.pi * (N : ℝ) = 0 := by ring
             linarith only [h1, h2]⟩
        rw [hΨgV_eq w hw_Ω]; exact hΨ_buf w hw)
      hΨ_avoid hrot (Real.log_le_log (by positivity) (by nlinarith only [hA0_100, hs])) hx0_lt_xR le_rfl
      hBt_pos.le hB_small huts_base K_steps
  let T_K : Set ℂ := {z : ℂ | x_0 ≤ z.re ∧ z.re ≤ x_right ∧
    -(2 * Real.pi * (N : ℝ) - 2) ≤ z.im ∧ z.im ≤ -Real.pi + (K_steps : ℝ) * Δφ ∧
    z.im ≤ c * (z.re - x_0)}
  let U_K : Set ℂ := ⋃ w ∈ T_K, ball w δ_EP
  have hUK_open : IsOpen U_K := isOpen_biUnion fun _ _ => isOpen_ball
  -- Step 4: Evaluate on `R_AL = (log(t / (12 * c)), log(t / 12)) × (0, 2π K_t)`!
  set x_lo : ℝ := Real.log (t / (12 * c))
  set x_hi : ℝ := Real.log (t / 12)
  have hgap_log : Real.pi + 4 ≤ x_lo - x_0 := by
    have h1 : A_0 * s * Real.exp (Real.pi + 4) ≤ t / (12 * c) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hA0s_lt_t12c]
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h2
    dsimp only [x_lo, x_0]; linarith only [h2]
  have hx0_lt_xlo : x_0 < x_lo := by linarith only [hgap_log, hpi]
  have hxlo_lt_xhi : x_lo < x_hi := Real.log_lt_log (by positivity)
    (div_lt_div_of_pos_left ht_pos (by positivity) (by nlinarith only [hc_ge6]))
  have hxhi_lt_xR : x_hi < x_right := Real.log_lt_log (by positivity)
    (div_lt_div_of_pos_left ht_pos (by positivity) (by norm_num))
  set K_t : ℕ := Nat.floor (M_sh * (x_lo - x_0))
  have hKt_ge : (1 / 2 : ℝ) * M_sh * Real.log (t / s) ≤ (K_t : ℝ) := by
    have hlog_ts_4 : 4 * (Real.log (12 * c * A_0) + Real.pi + 4) ≤ Real.log (t / s) := by
      have h1 : (12 * c * A_0 * Real.exp (Real.pi + 4)) ^ 4 ≤ t / s :=
        (le_div_iff₀ hs).mpr ((mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le).trans ht_lo)
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h2
      push_cast at h2; linarith only [h2]
    have hxlo_x0_eq : x_lo - x_0 = Real.log (t / s) - Real.log (12 * c * A_0) := by
      dsimp only [x_lo, x_0]
      rw [← Real.log_div (by positivity) (by positivity), ← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp [hs.ne', hc_pos.ne', hA0_pos.ne']
    have hlog_ts_ge : 4 * (Real.pi + 4) ≤ Real.log (t / s) := by
      have hpos_l : 0 ≤ Real.log (12 * c * A_0) := Real.log_nonneg (by nlinarith only [hc_ge6, hA0_100])
      linarith only [hlog_ts_4, hpos_l]
    have h34 : (3 / 4 : ℝ) * Real.log (t / s) ≤ x_lo - x_0 := by linarith only [hxlo_x0_eq, hlog_ts_4, hpi]
    have hfl := Nat.lt_floor_add_one (M_sh * (x_lo - x_0))
    nlinarith only [hfl, h34, hM, hlog_ts_ge, hpi]
  have hKt_pos : 0 < K_t := by
    have h1 : (1 : ℝ) < (K_t : ℝ) := by
      have h2 : (1 : ℝ) < Real.log (t / s) := by
        have h3 : 100 < t / s := (lt_div_iff₀ hs).mpr (by linarith only [h100s_lt_t4, hs])
        have h4 : Real.exp 1 < t / s := (Real.exp_one_lt_d9.trans (by norm_num)).trans h3
        rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) h4
      have h3 : 4 * (Real.pi + 4) ≤ Real.log (t / s) := by
        have h4 : (12 * c * A_0 * Real.exp (Real.pi + 4)) ^ 4 ≤ t / s :=
          (le_div_iff₀ hs).mpr ((mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le).trans ht_lo)
        have h5 := Real.log_le_log (by positivity) h4
        rw [Real.log_pow, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h5
        have hpos_l : 0 ≤ Real.log (12 * c * A_0) := Real.log_nonneg (by nlinarith only [hc_ge6, hA0_100])
        push_cast at h5; linarith only [h5, hpos_l]
      nlinarith only [hKt_ge, hM, h3, hpi]
    exact_mod_cast (by linarith only [h1] : (0 : ℝ) < (K_t : ℝ))
  have h2piKt_le : 2 * Real.pi * (K_t : ℝ) ≤ c * (x_lo - x_0) := by
    have hfl := Nat.floor_le (show 0 ≤ M_sh * (x_lo - x_0) by nlinarith only [hM, hx0_lt_xlo])
    dsimp only [c, pstarSCSlope]; nlinarith only [hfl, hpi]
  let R_AL : Set ℂ := {w : ℂ | x_lo < w.re ∧ w.re < x_hi ∧ 0 < w.im ∧ w.im < 2 * Real.pi * (K_t : ℝ)}
  let R_box : Set ℂ := {w : ℂ | x_lo - δ_EP / 2 < w.re ∧ w.re < x_hi + δ_EP / 2 ∧
    -(δ_EP / 2) < w.im ∧ w.im < 2 * Real.pi * (K_t : ℝ) + δ_EP / 2}
  have hRAL_cl_T : ∀ w : ℂ, x_lo ≤ w.re → w.re ≤ x_hi → 0 ≤ w.im → w.im ≤ 2 * Real.pi * (K_t : ℝ) → w ∈ T_K := by
    intro w h1 h2 h3 h4
    have hN_ge24 : (24 : ℝ) ≤ (N : ℝ) := by linarith only [hN, utsGrowthSheets_gt_ten]
    exact ⟨hx0_lt_xlo.le.trans h1, h2.trans hxhi_lt_xR.le,
      by nlinarith only [h3, hN_ge24, hpi3],
      (h4.trans h2piKt_le).trans ((mul_le_mul_of_nonneg_left (by linarith only [hxlo_lt_xhi, hxhi_lt_xR]) hc_pos.le).trans hcap_ge),
      (h4.trans h2piKt_le).trans (mul_le_mul_of_nonneg_left (sub_le_sub_right h1 x_0) hc_pos.le)⟩
  have hRbox_sub : R_box ⊆ U_K := by
    intro z hz
    simp only [U_K, mem_iUnion, exists_prop]
    let xr : ℝ := min x_hi (max x_lo z.re)
    let yi : ℝ := min (2 * Real.pi * (K_t : ℝ)) (max 0 z.im)
    let w : ℂ := (xr : ℂ) + (yi : ℂ) * I
    have hxr : w.re = xr := by simp [w]
    have hyi : w.im = yi := by simp [w]
    have hw_T : w ∈ T_K := hRAL_cl_T w
      (by rw [hxr]; exact le_min hxlo_lt_xhi.le (le_max_left _ _))
      (by rw [hxr]; exact min_le_left _ _)
      (by rw [hyi]; exact le_min (by positivity) (le_max_left _ _))
      (by rw [hyi]; exact min_le_left _ _)
    refine ⟨w, hw_T, ?_⟩
    rw [mem_ball, dist_eq_norm]
    have hre_d : |z.re - w.re| < δ_EP / 2 := by
      rw [hxr]; dsimp only [xr]; rw [abs_lt]
      rcases le_total z.re x_lo with hlo | hlo
      · rw [max_eq_left hlo, min_eq_right hxlo_lt_xhi.le]; constructor <;> linarith only [hz.1, hlo, hδ_pos]
      · rw [max_eq_right hlo]
        rcases le_total z.re x_hi with hhi | hhi
        · rw [min_eq_right hhi]; constructor <;> linarith only [hδ_pos]
        · rw [min_eq_left hhi]; constructor <;> linarith only [hz.2.1, hhi, hδ_pos]
    have him_d : |z.im - w.im| < δ_EP / 2 := by
      rw [hyi]; dsimp only [yi]; rw [abs_lt]
      rcases le_total z.im 0 with hlo | hlo
      · rw [max_eq_left hlo, min_eq_right (by positivity : (0 : ℝ) ≤ 2 * Real.pi * (K_t : ℝ))]
        constructor <;> linarith only [hz.2.2.1, hlo, hδ_pos]
      · rw [max_eq_right hlo]
        rcases le_total z.im (2 * Real.pi * (K_t : ℝ)) with hhi | hhi
        · rw [min_eq_right hhi]; constructor <;> linarith only [hδ_pos]
        · rw [min_eq_left hhi]; constructor <;> linarith only [hz.2.2.2, hhi, hδ_pos]
    have hnorm := Complex.norm_le_abs_re_add_abs_im (z - w)
    rw [Complex.sub_re, Complex.sub_im] at hnorm
    linarith only [hnorm, hre_d, him_d]
  -- Injectivity of `Φ_K` on `R_box` (since `sublinearSepSeparation u_K < 0` on vertical shifts inside `U_K`)!
  have hΦK_inj_box : InjOn Φ_K R_box := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hgr1 := hgr_K w₁ (hRbox_sub hw₁)
    have hgr2 := hgr_K w₂ (hRbox_sub hw₂)
    rw [heq] at hgr1
    have hlog := hgr1.symm.trans hgr2
    have hexp : Complex.exp w₁ = Complex.exp w₂ := Complex.ext (congrFun hlog 0) (congrFun hlog 1)
    have hu_eq : u_K w₁ = u_K w₂ := congrFun hlog 2
    have hdiff : Complex.exp (w₂ - w₁) = 1 := by rw [Complex.exp_sub, hexp, div_self (Complex.exp_ne_zero _)]
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hdiff
    have hshift_lt : ∀ (a b : ℂ) (k_nat : ℕ), a ∈ R_box → b ∈ R_box → 0 < k_nat →
        b = a + ((k_nat : ℝ) : ℂ) * logarithmicGraphStep → u_K b < u_K a := by
      intro a b k_nat ha hb hk hba
      have hind : ∀ j : ℕ, j ≤ k_nat →
          u_K (a + ((j : ℝ) : ℂ) * logarithmicGraphStep) ≤ u_K a ∧
          (1 ≤ j → u_K (a + ((j : ℝ) : ℂ) * logarithmicGraphStep) < u_K a) := by
        intro j
        induction j with
        | zero => intro _; simp
        | succ j ihj =>
          intro hj
          obtain ⟨hle, _⟩ := ihj (by omega)
          have hj_box : a + ((j : ℝ) : ℂ) * logarithmicGraphStep ∈ R_box := by
            have hj_le : (j : ℝ) ≤ (k_nat : ℝ) := by exact_mod_cast (by omega : j ≤ k_nat)
            have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
            have hbe : b.im = a.im + (k_nat : ℝ) * (2 * Real.pi) := by rw [hba]; simp [logarithmicGraphStep]
            have hje : (a + ((j : ℝ) : ℂ) * logarithmicGraphStep).im = a.im + (j : ℝ) * (2 * Real.pi) := by
              simp [logarithmicGraphStep]
            exact ⟨by simp [logarithmicGraphStep]; exact ha.1, by simp [logarithmicGraphStep]; exact ha.2.1,
              by rw [hje]; nlinarith only [ha.2.2.1, hj_nn, hpi],
              by rw [hje]; nlinarith only [hb.2.2.2, hbe, hj_le, hpi]⟩
          have hj1_box : a + (((j + 1 : ℕ) : ℝ) : ℂ) * logarithmicGraphStep ∈ R_box := by
            have hj_le : ((j + 1 : ℕ) : ℝ) ≤ (k_nat : ℝ) := by exact_mod_cast hj
            have hj_nn : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg (j + 1)
            have hbe : b.im = a.im + (k_nat : ℝ) * (2 * Real.pi) := by rw [hba]; simp [logarithmicGraphStep]
            have hje : (a + (((j + 1 : ℕ) : ℝ) : ℂ) * logarithmicGraphStep).im =
                a.im + ((j + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
              simp [logarithmicGraphStep]
            exact ⟨by simp [logarithmicGraphStep]; exact ha.1, by simp [logarithmicGraphStep]; exact ha.2.1,
              by rw [hje]; nlinarith only [ha.2.2.1, hj_nn, hpi],
              by rw [hje]; nlinarith only [hb.2.2.2, hbe, hj_le, hpi]⟩
          have hstep := hneg_K (a + ((j : ℝ) : ℂ) * logarithmicGraphStep) (hRbox_sub hj_box)
            (by have h1 : a + ((j : ℝ) : ℂ) * logarithmicGraphStep + logarithmicGraphStep =
                    a + (((j + 1 : ℕ) : ℝ) : ℂ) * logarithmicGraphStep := by push_cast; ring
                rw [h1]; exact hRbox_sub hj1_box)
          unfold sublinearSepSeparation at hstep
          have h1 : a + ((j : ℝ) : ℂ) * logarithmicGraphStep + logarithmicGraphStep =
              a + (((j + 1 : ℕ) : ℝ) : ℂ) * logarithmicGraphStep := by push_cast; ring
          rw [h1] at hstep
          exact ⟨by linarith only [hle, hstep], fun _ => by linarith only [hle, hstep]⟩
      rw [hba]; exact (hind k_nat le_rfl).2 hk
    rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
    · lift (-m) to ℕ using (by omega) with k_nat hk_nat
      have h1 : w₁ = w₂ + ((k_nat : ℝ) : ℂ) * logarithmicGraphStep := by
        have hm_eq : m = -(k_nat : ℤ) := by omega
        have hdiff_k : w₂ - w₁ = -(((k_nat : ℝ) : ℂ) * logarithmicGraphStep) := by
          rw [hm, hm_eq]; unfold logarithmicGraphStep; push_cast; ring
        linear_combination -hdiff_k
      exact absurd hu_eq (ne_of_lt (hshift_lt w₂ w₁ k_nat hw₂ hw₁ (by omega) h1))
    · simp at hm; exact (sub_eq_zero.mp hm).symm
    · lift m to ℕ using hm_pos.le with k_nat hk_nat
      have h1 : w₂ = w₁ + ((k_nat : ℝ) : ℂ) * logarithmicGraphStep := by
        have : w₂ - w₁ = ((k_nat : ℝ) : ℂ) * logarithmicGraphStep := by
          rw [hm]; unfold logarithmicGraphStep; push_cast; ring
        linear_combination this
      exact absurd hu_eq.symm (ne_of_lt (hshift_lt w₁ w₂ k_nat hw₁ hw₂ (by omega) h1))
  -- Step 5–6: Distance bounds and area lower bound via `pstar_sc_rect_dist_bounds` & `pstar_sc_rect_area_bound`.
  have hRAL_dist := pstar_sc_rect_dist_bounds (C₁ := C₁) d hN hs hε0 hε1000 hC₂
    hRloc_ball ht_pos hRloc_64 hRloc_100 g_m ιV yV hιV_y hEmbV hSmV hIsoV hRegV hEdistV hTsc_orth
    hΨgV_eq hΨ_gr hΨ_sl hΨ_mg hθn_lo hθn_hi hθn_edist hA0_100 hA0_rin
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le).trans ht_lo)
    hc_ge6.le hδ_pos rfl rfl rfl rfl hgap_log hx0_lt_xlo hxlo_lt_xhi hxhi_lt_xR h2piKt_le hcap_ge
    hgr_K hmg_K hagree_K hRAL_cl_T
  exact pstar_sc_rect_area_bound (C₁ := C₁) d hs hC₂ hM hRloc_ball ht_pos hRloc_64 h100s_lt_t4
    g oh g_m ιV yV hιV_y hEmbV hSmV hIsoV hRegV hCompV hTsc_orth hc_ge6.le hδ_pos rfl rfl
    hxlo_lt_xhi hKt_ge hgr_K hmg_K hpos_K hRAL_cl_T hRbox_sub hΦK_inj_box hRAL_dist

end PStarSurfaceSheetCount
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_surface_lemma_AL
