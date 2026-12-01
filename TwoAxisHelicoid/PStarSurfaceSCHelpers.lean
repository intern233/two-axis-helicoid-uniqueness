import TwoAxisHelicoid.PStarSurfaceSC
import TwoAxisHelicoid.PStarSurfaceWedgePrep

/-!
# Surface Bridge Module 4B-2b: Seam-Ball Containment & Diagonal Log-Graph Distance

Provides the two surface-geometry helpers for `PStarSurfaceSheetCount`:
1. `pstar_surface_ball_sub_SigmaMinus_union_Ehat`:
   topological containment `ℬ̄_{ρ_b}(p) ⊆ oh.SigmaMinus ∪ oh.Ehat` bridging across the seam `φ = 0`.
2. `pstar_surface_log_graph_diag_dist`:
   sharp diagonal-curve intrinsic distance `(1 + ε) * (1 + c) * (e^{x₂} - e^{x₁})` along
   `x ↦ Ψ (x + (θ₀ + c * (x - x₁)) I)` for Lemma AL.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceSCHelpers

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology Matrix
  InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal Matrix RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace


/-- Any intrinsic ball of radius `ρ_b < |p - y| / 32` around `p ∈ oh.SigmaMinus` with
`8 s < |p - y| < R_loc / (16 C₂)` stays inside `oh.SigmaMinus ∪ oh.Ehat`: any exit from
`oh.SigmaMinus` must cross `frontier oh.SigmaMinus ⊆ oh.Ehat` at a turn-boundary circle of `g.Ψ`
or `oh.Ψ₂`, where `pstar_surface_log_graph_intrinsic_ball` traps the rest of the path inside `oh.Ehat`. -/
theorem pstar_surface_ball_sub_SigmaMinus_union_Ehat
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    (oh : ThinSlabOtherHalfData d g)
    (hN : 2 * utsGrowthSheets + 24 ≤ (N : ℝ))
    (hs : 0 < s) (hε0 : 0 < ε) (hε1000 : ε ≤ 1 / 1000)
    (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100) (hC₂ : 8 ≤ C₂)
    (hRloc : 100 * C₂ * s < R_loc)
    {p : M} (hpS : p ∈ oh.SigmaMinus)
    (hp_lo : 8 * s < dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y)))
    (hp_hi : dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y)) < R_loc / (16 * C₂))
    {ρ_b : ℝ} (hρb_pos : 0 < ρ_b)
    (hρb_lt : ρ_b < dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y)) / 32) :
    ∀ q : M, riemannianEDistOf (pstarThinSlabSmoothMetric d) p q ≤ ENNReal.ofReal ρ_b →
      q ∈ oh.SigmaMinus ∪ oh.Ehat := by
  intro q hq_le
  by_contra hq_not
  have hq_nS : q ∉ oh.SigmaMinus := fun h => hq_not (Or.inl h)
  have hq_nE : q ∉ oh.Ehat := fun h => hq_not (Or.inr h)
  let gM := pstarThinSlabSmoothMetric d
  have hSm := pstar_thinSlab_smoothY d
  have hIso := pstar_thinSlab_isometric d
  let _ : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) := ⟨gM.toRiemannianMetric⟩
  have hq_lt : riemannianEDistOf gM p q < ENNReal.ofReal (2 * ρ_b) :=
    hq_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hρb_pos]))
  obtain ⟨γ, hγ0, hγ1, hγC1, hpathLen⟩ := exists_lt_of_riemannianEDist_lt hq_lt
  rw [← riemannianCurveELength_eq_pathELength gM] at hpathLen
  have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1) := hγC1.continuousOn
  -- Every point along `γ` stays within intrinsic distance `< 2 * ρ_b` of `p` and of every other point on `γ`.
  have hγ_edist : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ 1 →
      riemannianEDistOf gM (γ t₁) (γ t₂) < ENNReal.ofReal (2 * ρ_b) := by
    intro t₁ t₂ ht1 ht12 ht2
    have h1 : riemannianEDistOf gM (γ t₁) (γ t₂) ≤
        Manifold.pathELength (I := 𝓘(ℝ,ℂ)) (M := M) γ t₁ t₂ :=
      Manifold.riemannianEDist_le_pathELength (hγC1.mono (Icc_subset_Icc ht1 ht2)) rfl rfl ht12
    rw [← riemannianCurveELength_eq_pathELength gM] at h1
    have h2 : riemannianCurveELength gM γ t₁ t₂ ≤ riemannianCurveELength gM γ 0 1 :=
      lintegral_mono_set (Icc_subset_Icc ht1 ht2)
    exact (h1.trans h2).trans_lt hpathLen
  have hγ_dist_p : ∀ t ∈ Icc (0 : ℝ) 1,
      dist (coordinateToEuclidean (Y (γ t))) (coordinateToEuclidean (Y p)) ≤ 2 * ρ_b := fun t ht => by
    have h1 := hγ_edist 0 t le_rfl ht.1 ht.2
    rw [hγ0] at h1
    rw [dist_comm]
    exact pstar_surface_dist_le_riemannianEDist gM hSm hIso (by positivity) h1.le
  -- Supremum time `t*` in `oh.SigmaMinus` gives `γ t* ∈ frontier oh.SigmaMinus`.
  set S_t : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∈ oh.SigmaMinus}
  have hS_ne : S_t.Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one, hγ0 ▸ hpS⟩
  have hS_bdd : BddAbove S_t := ⟨1, fun _ ht => ht.1.2⟩
  set t_star : ℝ := sSup S_t
  have ht_mem : t_star ∈ Icc (0 : ℝ) 1 :=
    ⟨le_csSup hS_bdd ⟨left_mem_Icc.mpr zero_le_one, hγ0 ▸ hpS⟩,
     csSup_le hS_ne fun _ ht => ht.1.2⟩
  have hγt_cl : γ t_star ∈ closure oh.SigmaMinus := by
    rw [_root_.mem_closure_iff]
    intro U hU hγU
    have hc := (hγ_cont t_star ht_mem).preimage_mem_nhdsWithin (hU.mem_nhds hγU)
    rw [Metric.mem_nhdsWithin_iff] at hc
    obtain ⟨δ, hδ_pos, hδ⟩ := hc
    obtain ⟨t, htS, ht_gt⟩ := exists_lt_of_lt_csSup hS_ne (by linarith only [hδ_pos] : t_star - δ < sSup S_t)
    have ht_dist : dist t t_star < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hS_bdd htS))]
      linarith only [ht_gt]
    exact ⟨γ t, hδ ⟨ht_dist, htS.1⟩, htS.2⟩
  have hγt_nS : γ t_star ∉ oh.SigmaMinus := by
    intro hS
    have ht_lt1 : t_star < 1 := lt_of_le_of_ne ht_mem.2 fun h1 => hq_nS (by rw [← hγ1, ← h1]; exact hS)
    have hc := (hγ_cont t_star ht_mem).preimage_mem_nhdsWithin (oh.open_SigmaMinus.mem_nhds hS)
    rw [Metric.mem_nhdsWithin_iff] at hc
    obtain ⟨δ, hδ_pos, hδ⟩ := hc
    let t' : ℝ := min (t_star + δ / 2) 1
    have ht'_gt : t_star < t' := lt_min (by linarith only [hδ_pos]) ht_lt1
    have ht'_Icc : t' ∈ Icc (0 : ℝ) 1 := ⟨ht_mem.1.trans ht'_gt.le, min_le_right _ _⟩
    have ht'_dist : dist t' t_star < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht'_gt)]
      have : t' ≤ t_star + δ / 2 := min_le_left _ _
      linarith only [this, hδ_pos]
    have ht'_in : t' ∈ S_t := ⟨ht'_Icc, hδ ⟨ht'_dist, ht'_Icc⟩⟩
    exact not_lt_of_ge (le_csSup hS_bdd ht'_in) ht'_gt
  have hγt_fr : γ t_star ∈ frontier oh.SigmaMinus := ⟨hγt_cl, by rw [oh.open_SigmaMinus.interior_eq]; exact hγt_nS⟩
  -- Radial annulus bounds for `γ t*`.
  set d_p : ℝ := dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y))
  have hdp_pos : 0 < d_p := by linarith only [hp_lo, hs]
  have hdt_lo : (15 / 16 : ℝ) * d_p < dist (coordinateToEuclidean (Y (γ t_star))) (coordinateToEuclidean (Y y)) := by
    have htri := dist_triangle (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y (γ t_star)))
      (coordinateToEuclidean (Y y))
    rw [dist_comm (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y (γ t_star)))] at htri
    have h2 := hγ_dist_p t_star ht_mem
    dsimp only [d_p] at hρb_lt ⊢
    linarith only [htri, h2, hρb_lt]
  have hdt_hi : dist (coordinateToEuclidean (Y (γ t_star))) (coordinateToEuclidean (Y y)) < (17 / 16 : ℝ) * d_p := by
    have htri := dist_triangle (coordinateToEuclidean (Y (γ t_star))) (coordinateToEuclidean (Y p))
      (coordinateToEuclidean (Y y))
    have h2 := hγ_dist_p t_star ht_mem
    dsimp only [d_p] at hρb_lt ⊢
    linarith only [htri, h2, hρb_lt]
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hdt_4s : 4 * s < dist (coordinateToEuclidean (Y (γ t_star))) (coordinateToEuclidean (Y y)) := by
    linarith only [hdt_lo, hp_lo, hs]
  have hdt_R5 : dist (coordinateToEuclidean (Y (γ t_star))) (coordinateToEuclidean (Y y)) < R_loc / (5 * C₂) := by
    have h1 : (17 / 16 : ℝ) * (R_loc / (16 * C₂)) < R_loc / (5 * C₂) := by
      have hRpos : 0 < R_loc := by nlinarith only [hRloc, hC₂_pos, hs]
      rw [show (17 / 16 : ℝ) * (R_loc / (16 * C₂)) = R_loc * (17 / (256 * C₂)) by ring,
        show R_loc / (5 * C₂) = R_loc * (1 / (5 * C₂)) by ring]
      exact mul_lt_mul_of_pos_left (by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hC₂_pos]) hRpos
    have h2 : (17 / 16 : ℝ) * d_p < (17 / 16 : ℝ) * (R_loc / (16 * C₂)) :=
      mul_lt_mul_of_pos_left hp_hi (by norm_num)
    linarith only [hdt_hi, h2, h1]
  have hγt_Ehat : γ t_star ∈ oh.Ehat := by
    rcases oh.frontier_sub _ hγt_fr hdt_R5 with hE | h4s
    · exact hE
    · linarith only [h4s, hdt_4s]
  -- Heights on `g.Ψ` and `oh.Ψ₂` give `e^{w.re} ≥ d_t / 2` and `e^{w.re} ≤ d_t`!
  have h4s_lt : 4 * s < R_loc / (2 * C₂) := by
    rw [lt_div_iff₀ (by positivity : 0 < 2 * C₂)]; nlinarith only [hRloc, hC₂_pos, hs]
  have hhts := pstar_wedge_graphs_height_le d g oh hs hε0 hNε h4s_lt
  have hpi := Real.pi_pos
  have hN4 : 4 ≤ N := by
    have : (4 : ℝ) ≤ (N : ℝ) := by linarith only [hN, utsGrowthSheets_gt_ten]
    exact_mod_cast this
  have hRloc_pos : 0 < R_loc := by nlinarith only [hRloc, hC₂_pos, hs]
  -- Unified buffer-turn open-image & clopen dichotomy helper for any buffer turn on `(5 s, R_loc / (6 C₂))`.
  have hbuf_contra : ∀ (Ψ' : ℂ → M) (u' : ℂ → ℝ) (T' : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
      (α_b : ℝ) (w : ℂ),
      let B := almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) α_b 1
      w ∈ B → Ψ' w = γ t_star →
      (∀ a b, T' a ⬝ᵥ T' b = a ⬝ᵥ b) →
      Set.InjOn Ψ' B →
      (∀ z ∈ B, ContDiffAt ℝ ∞ u' z) →
      (∀ z ∈ B, T' (Y (Ψ' z) - Y y) = logarithmicGraph u' z) →
      (∀ z ∈ B, |u' z| ≤ 3 * s + ε * Real.exp z.re) →
      Disjoint (Ψ' '' B) (g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2) ∪
        oh.Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) (oh.α₂ + 2 * Real.pi) (N - 4)) →
      False := by
    intro Ψ' u' T' α_b w B hwB hw_eq horth hinj hsm hgr hub hdisj_in
    have hB_open : IsOpen B :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt Complex.continuous_re continuous_const).inter
          ((isOpen_lt continuous_const Complex.continuous_im).inter
            (isOpen_lt Complex.continuous_im continuous_const)))
    obtain ⟨Φ_b, hΦcoe, hΦsrc, -, -, -⟩ := pstar_surface_log_graph_partialDiffeomorph gM
      d.closedEmbedding.isEmbedding hSm hIso d.regular y horth hB_open hinj hsm hgr
    have himg_open : IsOpen (Ψ' '' B) := by
      rw [← hΦcoe, ← hΦsrc, Φ_b.toPartialEquiv.image_source_eq_target]; exact Φ_b.open_target
    have hB_conv : Convex ℝ B := by
      intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      simp only [B, almostFlatLogRegion, Set.mem_ofPred_eq] at hz₁ hz₂ ⊢
      simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      have hlt : ∀ {p₁ p₂ c : ℝ}, c < p₁ → c < p₂ → c < a * p₁ + b * p₂ := fun {p₁ p₂ c} hp₁ hp₂ => by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith only [hab]
          rw [hb1]; linarith only [hp₂]
        · have h1 := mul_lt_mul_of_pos_left hp₁ ha'
          have h2 := mul_le_mul_of_nonneg_left hp₂.le hb
          have h3 : (a + b) * c = c := by rw [hab, one_mul]
          linarith only [h1, h2, h3]
      have hgt : ∀ {p₁ p₂ c : ℝ}, p₁ < c → p₂ < c → a * p₁ + b * p₂ < c := fun {p₁ p₂ c} hp₁ hp₂ => by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith only [hab]
          rw [hb1]; linarith only [hp₂]
        · have h1 := mul_lt_mul_of_pos_left hp₁ ha'
          have h2 := mul_le_mul_of_nonneg_left hp₂.le hb
          have h3 : (a + b) * c = c := by rw [hab, one_mul]
          linarith only [h1, h2, h3]
      exact ⟨hlt hz₁.1 hz₂.1, hgt hz₁.2.1 hz₂.2.1, hlt hz₁.2.2.1 hz₂.2.2.1, hgt hz₁.2.2.2 hz₂.2.2.2⟩
    have hΨ_cont : ContinuousOn Ψ' B := fun z hz => by
      have hev : Y ∘ Ψ' =ᶠ[𝓝 z] fun ζ => Y y + T'.symm (logarithmicGraph u' ζ) := by
        filter_upwards [hB_open.mem_nhds hz] with ζ hζ
        have h1 := congrArg T'.symm (hgr ζ hζ); rw [T'.symm_apply_apply] at h1
        change Y (Ψ' ζ) = Y y + T'.symm (logarithmicGraph u' ζ); rw [← h1]; abel
      have hY_at : ContinuousAt (Y ∘ Ψ') z :=
        (continuousAt_const.add (T'.symm.continuous.continuousAt.comp
          (logarithmicGraph_contDiffAt (hsm z hz)).continuousAt)).congr hev.symm
      exact (d.closedEmbedding.isEmbedding.isInducing.continuousAt_iff.mpr hY_at).continuousWithinAt
    have hB_rad : ∀ z ∈ B, 5 * s < dist (coordinateToEuclidean (Y (Ψ' z))) (coordinateToEuclidean (Y y)) ∧
        dist (coordinateToEuclidean (Y (Ψ' z))) (coordinateToEuclidean (Y y)) < R_loc / (5 * C₂) := by
      intro z hz
      have hr_lo : 5 * s < Real.exp z.re := by
        rw [← Real.exp_log (by positivity : 0 < 5 * s)]; exact Real.exp_lt_exp.mpr hz.1
      have hr_hi : Real.exp z.re < R_loc / (6 * C₂) := by
        rw [← Real.exp_log (by positivity : 0 < R_loc / (6 * C₂))]; exact Real.exp_lt_exp.mpr hz.2.1
      have hu_le : |u' z| ≤ (61 / 100 : ℝ) * Real.exp z.re := by
        have h1 := hub z hz; nlinarith only [h1, hr_lo, hε1000, Real.exp_pos z.re]
      rw [dist_eq_norm, ← map_sub, ← pstar_orth_norm_eq T' horth, hgr z hz]
      have hxy : (Complex.exp z).re ^ 2 + (Complex.exp z).im ^ 2 = Real.exp z.re ^ 2 := by
        have h1 : (Complex.exp z).re ^ 2 + (Complex.exp z).im ^ 2 = ‖Complex.exp z‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [h1, Complex.norm_exp]
      have hnsq : ‖coordinateToEuclidean (logarithmicGraph u' z)‖ ^ 2 = Real.exp z.re ^ 2 + (u' z) ^ 2 := by
        rw [coordinateToEuclidean_apply, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, logarithmicGraph, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        linarith only [hxy]
      constructor
      · have hge : Real.exp z.re ≤ ‖coordinateToEuclidean (logarithmicGraph u' z)‖ :=
          (sq_le_sq₀ (Real.exp_pos _).le (norm_nonneg _)).mp (by nlinarith only [hnsq, sq_nonneg (u' z)])
        linarith only [hr_lo, hge]
      · have husq : (u' z) ^ 2 ≤ ((61 / 100 : ℝ) * Real.exp z.re) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu_le 2
        have hle : ‖coordinateToEuclidean (logarithmicGraph u' z)‖ ≤ (118 / 100 : ℝ) * Real.exp z.re :=
          (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by nlinarith only [hnsq, husq, Real.exp_pos z.re])
        have hlt_f : (118 / 100 : ℝ) * (R_loc / (6 * C₂)) < R_loc / (5 * C₂) := by
          rw [show (118 / 100 : ℝ) * (R_loc / (6 * C₂)) = (118 / 600 : ℝ) * (R_loc / C₂) by ring,
            show R_loc / (5 * C₂) = (1 / 5 : ℝ) * (R_loc / C₂) by ring]
          exact mul_lt_mul_of_pos_right (by norm_num) (div_pos hRloc_pos hC₂_pos)
        nlinarith only [hle, hr_hi, hlt_f]
    have hdisj_core : Disjoint (Ψ' '' B) (closure (thinSlabExtrinsicBallComponent Y V y (4 * s))) := by
      rw [Set.disjoint_left]; rintro r ⟨z, hz, rfl⟩ hcl
      have hle4 : dist (coordinateToEuclidean (Y (Ψ' z))) (coordinateToEuclidean (Y y)) ≤ 4 * s := by
        have hsub : thinSlabExtrinsicBallComponent Y V y (4 * s) ⊆
            {p : M | dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y)) ≤ 4 * s} :=
          fun p hp => (mem_ball.mp (connectedComponentIn_subset _ _ hp).2).le
        exact closure_minimal hsub
          (isClosed_le ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const)
            continuous_const) hcl
      linarith only [(hB_rad z hz).1, hle4, hs]
    rcases pstar_surface_buffer_turn_dichotomy d oh (hB_conv.isPreconnected.image Ψ' hΨ_cont)
      (by rintro r ⟨z, hz, rfl⟩; exact (hB_rad z hz).2) hdisj_core
      (hdisj_in.closure_right himg_open) with hsub | hdisj
    · exact hγt_nS (hw_eq ▸ hsub ⟨w, hwB, rfl⟩)
    · exact Set.disjoint_left.mp (hdisj.closure_right himg_open) (hw_eq ▸ ⟨w, hwB, rfl⟩) hγt_cl
  -- Helper: if `γ t_star = Ψ w` has `|u w| ≤ 3 s + ε e^{w.re}`, then `(3 / 4) * d_t ≤ e^{w.re} ≤ d_t`.
  have hexp_bds : ∀ (T' : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (u' : ℂ → ℝ) (w : ℂ),
      (∀ a b, T' a ⬝ᵥ T' b = a ⬝ᵥ b) →
      T' (Y (γ t_star) - Y y) = logarithmicGraph u' w →
      |u' w| ≤ 3 * s + ε * Real.exp w.re →
      (3 / 4 : ℝ) * dist (coordinateToEuclidean (Y (γ t_star))) (coordinateToEuclidean (Y y)) ≤ Real.exp w.re ∧
      Real.exp w.re ≤ dist (coordinateToEuclidean (Y (γ t_star))) (coordinateToEuclidean (Y y)) := by
    intro T' u' w horth hgr hu_bd
    have hnorm : dist (coordinateToEuclidean (Y (γ t_star))) (coordinateToEuclidean (Y y)) =
        ‖coordinateToEuclidean (logarithmicGraph u' w)‖ := by
      rw [dist_eq_norm, ← map_sub, ← pstar_orth_norm_eq T' horth, hgr]
    have hsq : ‖coordinateToEuclidean (logarithmicGraph u' w)‖ ^ 2 =
        Real.exp w.re ^ 2 + (u' w) ^ 2 := by
      rw [coordinateToEuclidean_apply, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, logarithmicGraph, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hxy : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = Real.exp w.re ^ 2 := by
        have h1 : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = ‖Complex.exp w‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [h1, Complex.norm_exp]
      linarith only [hxy]
    rw [hnorm]
    constructor
    · by_contra hlt; push Not at hlt
      have h1 : ‖coordinateToEuclidean (logarithmicGraph u' w)‖ > (15 / 2 : ℝ) * s := by
        rw [← hnorm]; linarith only [hdt_lo, hp_lo, hs]
      have h2 : |u' w| ≤ 3 * s + (1 / 1000 : ℝ) * Real.exp w.re :=
        hu_bd.trans (by nlinarith only [hε1000, Real.exp_pos w.re])
      have h3 : (u' w) ^ 2 ≤ (3 * s + (1 / 1000 : ℝ) * Real.exp w.re) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      have h4 : Real.exp w.re ^ 2 + (u' w) ^ 2 < ‖coordinateToEuclidean (logarithmicGraph u' w)‖ ^ 2 := by
        nlinarith only [hlt, h1, h3, hs, Real.exp_pos w.re, norm_nonneg (coordinateToEuclidean (logarithmicGraph u' w))]
      linarith only [hsq, h4]
    · have h1 : Real.exp w.re ^ 2 ≤ ‖coordinateToEuclidean (logarithmicGraph u' w)‖ ^ 2 := by
        linarith only [hsq, sq_nonneg (u' w)]
      exact (sq_le_sq₀ (Real.exp_pos w.re).le (norm_nonneg _)).mp h1
  have hdt_R6 : dist (coordinateToEuclidean (Y (γ t_star))) (coordinateToEuclidean (Y y)) < R_loc / (6 * C₂) := by
    have h1 : (17 / 16 : ℝ) * (R_loc / (16 * C₂)) < R_loc / (6 * C₂) := by
      rw [show (17 / 16 : ℝ) * (R_loc / (16 * C₂)) = R_loc * (17 / (256 * C₂)) by ring,
        show R_loc / (6 * C₂) = R_loc * (1 / (6 * C₂)) by ring]
      exact mul_lt_mul_of_pos_left (by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hC₂_pos]) hRloc_pos
    have h2 : (17 / 16 : ℝ) * d_p < (17 / 16 : ℝ) * (R_loc / (16 * C₂)) :=
      mul_lt_mul_of_pos_left hp_hi (by norm_num)
    linarith only [hdt_hi, h2, h1]
  have hq_dist_t : riemannianEDistOf gM (γ t_star) q < ENNReal.ofReal (2 * ρ_b) := by
    rw [← hγ1]; exact hγ_edist t_star 1 ht_mem.1 ht_mem.2 le_rfl
  -- Split on `oh.Ehat_annulus_sub_graphs`!
  rcases oh.Ehat_annulus_sub_graphs _ hγt_Ehat (by linarith only [hdt_4s, hs]) hdt_R5 with
    ⟨w, hw, hw_eq⟩ | ⟨w, hw, hw_eq⟩
  · -- Case 1: `γ t* = g.Ψ w`!
    have hexp := hexp_bds g.T g.u w g.mg.orthogonal (by rw [← hw_eq]; exact g.mg.graph w hw) (hhts.1 w hw)
    have hre_buf : Real.log (5 * s) < w.re ∧ w.re < Real.log (R_loc / (6 * C₂)) := by
      have hlo : 5 * s < Real.exp w.re := by linarith only [hexp.1, hdt_lo, hp_lo, hs]
      have hhi : Real.exp w.re < R_loc / (6 * C₂) := hexp.2.trans_lt hdt_R6
      exact ⟨by rw [← Real.log_exp w.re]; exact Real.log_lt_log (by positivity) hlo,
             by rw [← Real.log_exp w.re]; exact Real.log_lt_log (Real.exp_pos _) hhi⟩
    have hN2_eq : g.α + 2 * Real.pi + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) = g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) := by
      have h1 : (N - 2 : ℕ) + 1 = N - 1 := by omega
      have h2 : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      nlinarith only [h2, hpi]
    have hN1_eq : g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) + 2 * Real.pi = g.α + 2 * Real.pi * (N : ℝ) := by
      have h1 : (N - 1 : ℕ) + 1 = N := by omega
      have h2 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast h1
      nlinarith only [h2, hpi]
    -- Rule out `oh.E` (inner turns) and both open buffer turns!
    have hw_not_inner : ¬(g.α + 2 * Real.pi < w.im ∧ w.im < g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) := by
      rintro ⟨hlo, hhi⟩
      have hE : γ t_star ∈ oh.E := by
        rw [← hw_eq]
        exact oh.graph_sub_E w ⟨hw.1, hw.2.1, hlo, by linarith only [hhi, hN2_eq]⟩
      exact Set.disjoint_left.mp (oh.disjoint_E_SigmaMinus.closure_right oh.open_E) hE hγt_cl
    have hinner2_sub : almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) (oh.α₂ + 2 * Real.pi) (N - 4) ⊆
        almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2) := fun z hz =>
      ⟨hz.1, hz.2.1, by linarith only [hz.2.2.1, hpi], by
        have : ((N - 4 : ℕ) : ℝ) + 1 ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N - 4 + 1 ≤ N - 2)
        nlinarith only [hz.2.2.2, this, hpi]⟩
    have hw_not_bot : ¬(g.α < w.im ∧ w.im < g.α + 2 * Real.pi) := by
      rintro ⟨hlo, hhi⟩
      let B := almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) g.α 1
      have hB_sub : B ⊆ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := fun z hz =>
        ⟨(Real.log_lt_log (by positivity) (by linarith only [hs])).trans hz.1,
         hz.2.1.trans (Real.log_lt_log (by positivity) (div_lt_div_of_pos_left hRloc_pos (by positivity) (by linarith only [hC₂]))),
         hz.2.2.1, hz.2.2.2.trans (by
           have : (1 : ℝ) < (N : ℝ) := by linarith only [hN, utsGrowthSheets_gt_ten]
           push_cast at *; nlinarith only [this, hpi])⟩
      refine hbuf_contra g.Ψ g.u g.T g.α w ⟨hre_buf.1, hre_buf.2, hlo, by simpa using hhi⟩ hw_eq
        g.mg.orthogonal (g.injOn.mono hB_sub) (fun z hz => g.mg.smooth z (hB_sub hz))
        (fun z hz => g.mg.graph z (hB_sub hz)) (fun z hz => hhts.1 z (hB_sub hz)) ?_
      rw [Set.disjoint_union_right]
      refine ⟨Set.disjoint_left.mpr ?_, oh.disjoint_graphs.mono (image_mono hB_sub) (image_mono hinner2_sub)⟩
      rintro r ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
      have hz2_sub : z₂ ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
        ⟨hz₂.1, hz₂.2.1, by linarith only [hz₂.2.2.1, hpi], by linarith only [hz₂.2.2.2, hN2_eq, hN1_eq, hpi]⟩
      have hzeq := g.injOn (hB_sub hz₁) hz2_sub hEq.symm
      subst hzeq; have h1 : z₁.im < g.α + 2 * Real.pi := by simpa using hz₁.2.2.2
      linarith only [h1, hz₂.2.2.1]
    have hw_not_top : ¬(g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) < w.im ∧ w.im < g.α + 2 * Real.pi * (N : ℝ)) := by
      rintro ⟨hlo, hhi⟩
      let B := almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) 1
      have hB_sub : B ⊆ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := fun z hz =>
        ⟨(Real.log_lt_log (by positivity) (by linarith only [hs])).trans hz.1,
         hz.2.1.trans (Real.log_lt_log (by positivity) (div_lt_div_of_pos_left hRloc_pos (by positivity) (by linarith only [hC₂]))),
         by have : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_nonneg _; nlinarith only [hz.2.2.1, this, hpi],
         by have h1 : z.im < g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) + 2 * Real.pi := by simpa using hz.2.2.2
            linarith only [h1, hN1_eq]⟩
      refine hbuf_contra g.Ψ g.u g.T (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) w
        ⟨hre_buf.1, hre_buf.2, hlo, by simp; linarith only [hhi, hN1_eq]⟩ hw_eq
        g.mg.orthogonal (g.injOn.mono hB_sub) (fun z hz => g.mg.smooth z (hB_sub hz))
        (fun z hz => g.mg.graph z (hB_sub hz)) (fun z hz => hhts.1 z (hB_sub hz)) ?_
      rw [Set.disjoint_union_right]
      refine ⟨Set.disjoint_left.mpr ?_, oh.disjoint_graphs.mono (image_mono hB_sub) (image_mono hinner2_sub)⟩
      rintro r ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
      have hz2_sub : z₂ ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
        ⟨hz₂.1, hz₂.2.1, by linarith only [hz₂.2.2.1, hpi], by linarith only [hz₂.2.2.2, hN2_eq, hN1_eq, hpi]⟩
      have hzeq := g.injOn (hB_sub hz₁) hz2_sub hEq.symm
      subst hzeq; linarith only [hz₁.2.2.1, hz₂.2.2.2, hN2_eq]
    -- Hence `w.im = g.α + 2π` or `w.im = g.α + 2π(N - 1)`, giving `ball w 1 ⊆ Ω₁`!
    have hw_im_eq : w.im = g.α + 2 * Real.pi ∨ w.im = g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) := by
      rcases lt_trichotomy w.im (g.α + 2 * Real.pi) with hlt | heq | hgt
      · exact absurd ⟨hw.2.2.1, hlt⟩ hw_not_bot
      · exact Or.inl heq
      · rcases lt_trichotomy w.im (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) with hlt2 | heq2 | hgt2
        · exact absurd ⟨hgt, hlt2⟩ hw_not_inner
        · exact Or.inr heq2
        · exact absurd ⟨hgt2, hw.2.2.2⟩ hw_not_top
    have hball1 : ball w 1 ⊆ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
      intro z hz
      have hre_d : |z.re - w.re| < 1 := (Complex.abs_re_le_norm (z - w)).trans_lt (mem_ball_iff_norm.mp hz)
      have him_d : |z.im - w.im| < 1 := (Complex.abs_im_le_norm (z - w)).trans_lt (mem_ball_iff_norm.mp hz)
      have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h1 : s / 4 * Real.exp 1 < Real.exp w.re := by nlinarith only [hexp.1, hdt_lo, hp_lo, he3, hs]
        have h2 := Real.log_lt_log (by positivity) h1
        rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp, Real.log_exp] at h2
        linarith only [h2, (abs_lt.mp hre_d).1]
      · have h1 : Real.exp w.re * Real.exp 1 < R_loc / (2 * C₂) := by
          have h2 : (17 / 16 : ℝ) * (R_loc / (16 * C₂)) * 3 < R_loc / (2 * C₂) := by
            rw [show (17 / 16 : ℝ) * (R_loc / (16 * C₂)) * 3 = R_loc * (51 / (256 * C₂)) by ring,
              show R_loc / (2 * C₂) = R_loc * (1 / (2 * C₂)) by ring]
            exact mul_lt_mul_of_pos_left (by
              rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hC₂_pos]) hRloc_pos
          have h3 : Real.exp w.re < (17 / 16 : ℝ) * (R_loc / (16 * C₂)) :=
            hexp.2.trans_lt (hdt_hi.trans (mul_lt_mul_of_pos_left hp_hi (by norm_num)))
          nlinarith only [h2, h3, he3, Real.exp_pos w.re]
        have h2 := Real.log_lt_log (by positivity) h1
        rw [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos 1).ne', Real.log_exp, Real.log_exp] at h2
        linarith only [h2, (abs_lt.mp hre_d).2]
      · rcases hw_im_eq with heq | heq
        · linarith only [heq, (abs_lt.mp him_d).1, Real.pi_gt_three]
        · have hN1_ge : (3 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ N - 1)
          nlinarith only [heq, (abs_lt.mp him_d).1, hN1_ge, Real.pi_gt_three]
      · rcases hw_im_eq with heq | heq
        · have hN_ge : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
          nlinarith only [heq, (abs_lt.mp him_d).2, hN_ge, Real.pi_gt_three]
        · linarith only [heq, (abs_lt.mp him_d).2, hN1_eq, Real.pi_gt_three]
    have hq_rad : riemannianEDistOf gM (g.Ψ w) q < ENNReal.ofReal (Real.exp w.re / 4) := by
      rw [hw_eq]
      refine hq_dist_t.trans_le (ENNReal.ofReal_le_ofReal ?_)
      linarith only [hρb_lt, hexp.1, hdt_lo, hdp_pos]
    have hU_open : IsOpen (almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N) :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt Complex.continuous_re continuous_const).inter
          ((isOpen_lt continuous_const Complex.continuous_im).inter
            (isOpen_lt Complex.continuous_im continuous_const)))
    obtain ⟨z, hz, hz_eq⟩ := pstar_surface_log_graph_intrinsic_ball gM d.closedEmbedding.isEmbedding hSm hIso
      d.regular y g.mg.orthogonal hU_open g.injOn g.mg.smooth g.mg.graph hball1 hq_rad
    exact hq_nE (hz_eq ▸ oh.graph_sub_Ehat z (hball1 (ball_subset_ball (by norm_num) hz)))
  · -- Case 2: `γ t* = oh.Ψ₂ w`! (Identical on `oh.Ψ₂`!)
    have hexp := hexp_bds g.T oh.u₂ w oh.mg₂.orthogonal (by rw [← hw_eq]; exact oh.mg₂.graph w hw) (hhts.2 w hw)
    have hre_buf : Real.log (5 * s) < w.re ∧ w.re < Real.log (R_loc / (6 * C₂)) := by
      have hlo : 5 * s < Real.exp w.re := by linarith only [hexp.1, hdt_lo, hp_lo, hs]
      have hhi : Real.exp w.re < R_loc / (6 * C₂) := hexp.2.trans_lt hdt_R6
      exact ⟨by rw [← Real.log_exp w.re]; exact Real.log_lt_log (by positivity) hlo,
             by rw [← Real.log_exp w.re]; exact Real.log_lt_log (Real.exp_pos _) hhi⟩
    have hN4_eq : oh.α₂ + 2 * Real.pi + 2 * Real.pi * ((N - 4 : ℕ) : ℝ) = oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ) := by
      have h1 : (N - 4 : ℕ) + 1 = N - 3 := by omega
      have h2 : ((N - 4 : ℕ) : ℝ) + 1 = ((N - 3 : ℕ) : ℝ) := by exact_mod_cast h1
      nlinarith only [h2, hpi]
    have hN3_eq : oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ) + 2 * Real.pi =
        oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) := by
      have h1 : (N - 3 : ℕ) + 1 = N - 2 := by omega
      have h2 : ((N - 3 : ℕ) : ℝ) + 1 = ((N - 2 : ℕ) : ℝ) := by exact_mod_cast h1
      nlinarith only [h2, hpi]
    have hw_not_inner : ¬(oh.α₂ + 2 * Real.pi < w.im ∧ w.im < oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)) := by
      rintro ⟨hlo, hhi⟩
      have hE : γ t_star ∈ oh.E := by
        rw [← hw_eq]
        exact oh.graph₂_sub_E w ⟨hw.1, hw.2.1, hlo, by linarith only [hhi, hN4_eq]⟩
      exact Set.disjoint_left.mp (oh.disjoint_E_SigmaMinus.closure_right oh.open_E) hE hγt_cl
    have hinner1_sub : almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2) ⊆
        almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := fun z hz =>
      ⟨hz.1, hz.2.1, by linarith only [hz.2.2.1, hpi], by
        have : ((N - 2 : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : N - 2 + 1 ≤ N)
        nlinarith only [hz.2.2.2, this, hpi]⟩
    have hw_not_bot : ¬(oh.α₂ < w.im ∧ w.im < oh.α₂ + 2 * Real.pi) := by
      rintro ⟨hlo, hhi⟩
      let B := almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) oh.α₂ 1
      have hB_sub : B ⊆ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2) := fun z hz =>
        ⟨(Real.log_lt_log (by positivity) (by linarith only [hs])).trans hz.1,
         hz.2.1.trans (Real.log_lt_log (by positivity) (div_lt_div_of_pos_left hRloc_pos (by positivity) (by linarith only [hC₂]))),
         hz.2.2.1, hz.2.2.2.trans (by
           have : (1 : ℝ) < ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < N - 2)
           push_cast at *; nlinarith only [this, hpi])⟩
      refine hbuf_contra oh.Ψ₂ oh.u₂ g.T oh.α₂ w ⟨hre_buf.1, hre_buf.2, hlo, by simpa using hhi⟩ hw_eq
        oh.mg₂.orthogonal (oh.injOn₂.mono hB_sub) (fun z hz => oh.mg₂.smooth z (hB_sub hz))
        (fun z hz => oh.mg₂.graph z (hB_sub hz)) (fun z hz => hhts.2 z (hB_sub hz)) ?_
      rw [Set.disjoint_union_right]
      refine ⟨oh.disjoint_graphs.symm.mono (image_mono hB_sub) (image_mono hinner1_sub), Set.disjoint_left.mpr ?_⟩
      rintro r ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
      have hz2_sub : z₂ ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2) :=
        ⟨hz₂.1, hz₂.2.1, by linarith only [hz₂.2.2.1, hpi], by linarith only [hz₂.2.2.2, hN4_eq, hN3_eq, hpi]⟩
      have hzeq := oh.injOn₂ (hB_sub hz₁) hz2_sub hEq.symm
      subst hzeq; have h1 : z₁.im < oh.α₂ + 2 * Real.pi := by simpa using hz₁.2.2.2
      linarith only [h1, hz₂.2.2.1]
    have hw_not_top : ¬(oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ) < w.im ∧ w.im < oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ)) := by
      rintro ⟨hlo, hhi⟩
      let B := almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)) 1
      have hB_sub : B ⊆ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2) := fun z hz =>
        ⟨(Real.log_lt_log (by positivity) (by linarith only [hs])).trans hz.1,
         hz.2.1.trans (Real.log_lt_log (by positivity) (div_lt_div_of_pos_left hRloc_pos (by positivity) (by linarith only [hC₂]))),
         by have : (0 : ℝ) ≤ ((N - 3 : ℕ) : ℝ) := Nat.cast_nonneg _; nlinarith only [hz.2.2.1, this, hpi],
         by have h1 : z.im < oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ) + 2 * Real.pi := by simpa using hz.2.2.2
            linarith only [h1, hN3_eq]⟩
      refine hbuf_contra oh.Ψ₂ oh.u₂ g.T (oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)) w
        ⟨hre_buf.1, hre_buf.2, hlo, by simp; linarith only [hhi, hN3_eq]⟩ hw_eq
        oh.mg₂.orthogonal (oh.injOn₂.mono hB_sub) (fun z hz => oh.mg₂.smooth z (hB_sub hz))
        (fun z hz => oh.mg₂.graph z (hB_sub hz)) (fun z hz => hhts.2 z (hB_sub hz)) ?_
      rw [Set.disjoint_union_right]
      refine ⟨oh.disjoint_graphs.symm.mono (image_mono hB_sub) (image_mono hinner1_sub), Set.disjoint_left.mpr ?_⟩
      rintro r ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
      have hz2_sub : z₂ ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2) :=
        ⟨hz₂.1, hz₂.2.1, by linarith only [hz₂.2.2.1, hpi], by linarith only [hz₂.2.2.2, hN4_eq, hN3_eq, hpi]⟩
      have hzeq := oh.injOn₂ (hB_sub hz₁) hz2_sub hEq.symm
      subst hzeq; linarith only [hz₁.2.2.1, hz₂.2.2.2, hN4_eq]
    have hw_im_eq : w.im = oh.α₂ + 2 * Real.pi ∨ w.im = oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ) := by
      rcases lt_trichotomy w.im (oh.α₂ + 2 * Real.pi) with hlt | heq | hgt
      · exact absurd ⟨hw.2.2.1, hlt⟩ hw_not_bot
      · exact Or.inl heq
      · rcases lt_trichotomy w.im (oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)) with hlt2 | heq2 | hgt2
        · exact absurd ⟨hgt, hlt2⟩ hw_not_inner
        · exact Or.inr heq2
        · exact absurd ⟨hgt2, hw.2.2.2⟩ hw_not_top
    have hball1 : ball w 1 ⊆ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2) := by
      intro z hz
      have hre_d : |z.re - w.re| < 1 := (Complex.abs_re_le_norm (z - w)).trans_lt (mem_ball_iff_norm.mp hz)
      have him_d : |z.im - w.im| < 1 := (Complex.abs_im_le_norm (z - w)).trans_lt (mem_ball_iff_norm.mp hz)
      have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h1 : 3 * s / 4 * Real.exp 1 < Real.exp w.re := by nlinarith only [hexp.1, hdt_lo, hp_lo, he3, hs]
        have h2 := Real.log_lt_log (by positivity) h1
        rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp, Real.log_exp] at h2
        linarith only [h2, (abs_lt.mp hre_d).1]
      · have h1 : Real.exp w.re * Real.exp 1 < R_loc / (4 * C₂) := by
          have h2 : (17 / 16 : ℝ) * (R_loc / (16 * C₂)) * 3 < R_loc / (4 * C₂) := by
            have hRpos : 0 < R_loc := by nlinarith only [hRloc, hC₂_pos, hs]
            rw [show (17 / 16 : ℝ) * (R_loc / (16 * C₂)) * 3 = R_loc * (51 / (256 * C₂)) by ring,
              show R_loc / (4 * C₂) = R_loc * (1 / (4 * C₂)) by ring]
            exact mul_lt_mul_of_pos_left (by
              rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hC₂_pos]) hRpos
          have h3 : Real.exp w.re < (17 / 16 : ℝ) * (R_loc / (16 * C₂)) :=
            hexp.2.trans_lt (hdt_hi.trans (mul_lt_mul_of_pos_left hp_hi (by norm_num)))
          nlinarith only [h2, h3, he3, Real.exp_pos w.re]
        have h2 := Real.log_lt_log (by positivity) h1
        rw [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos 1).ne', Real.log_exp, Real.log_exp] at h2
        linarith only [h2, (abs_lt.mp hre_d).2]
      · rcases hw_im_eq with heq | heq
        · linarith only [heq, (abs_lt.mp him_d).1, Real.pi_gt_three]
        · have hN3_ge : (1 : ℝ) ≤ ((N - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N - 3)
          nlinarith only [heq, (abs_lt.mp him_d).1, hN3_ge, Real.pi_gt_three]
      · rcases hw_im_eq with heq | heq
        · have hN2_ge : (2 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ N - 2)
          nlinarith only [heq, (abs_lt.mp him_d).2, hN2_ge, Real.pi_gt_three]
        · linarith only [heq, (abs_lt.mp him_d).2, hN3_eq, Real.pi_gt_three]
    have hq_rad : riemannianEDistOf gM (oh.Ψ₂ w) q < ENNReal.ofReal (Real.exp w.re / 4) := by
      rw [hw_eq]
      refine hq_dist_t.trans_le (ENNReal.ofReal_le_ofReal ?_)
      linarith only [hρb_lt, hexp.1, hdt_lo, hdp_pos]
    have hU_open : IsOpen (almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2)) :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt Complex.continuous_re continuous_const).inter
          ((isOpen_lt continuous_const Complex.continuous_im).inter
            (isOpen_lt Complex.continuous_im continuous_const)))
    obtain ⟨z, hz, hz_eq⟩ := pstar_surface_log_graph_intrinsic_ball gM d.closedEmbedding.isEmbedding hSm hIso
      d.regular y oh.mg₂.orthogonal hU_open oh.injOn₂ oh.mg₂.smooth oh.mg₂.graph hball1 hq_rad
    exact hq_nE (hz_eq ▸ oh.graph₂_sub_Ehat z (hball1 (ball_subset_ball (by norm_num) hz)))

/-! ## 3. Diagonal Log-Graph Curve Intrinsic Distance (Lemma AL Zero-Chord-Arc Path) -/

/-- Sharp diagonal intrinsic distance bound on a smooth log-graph: along the sloped ray
`x ↦ Ψ (x + (θ₀ + c * (x - x₁)) I)` for `x₁ ≤ x₂` and `0 ≤ c`:
`riemannianEDistOf g (Ψ (x₁ + θ₀ I)) (Ψ (x₂ + (θ₀ + c * (x₂ - x₁)) I)) ≤ (1 + ε) (1 + c) (e^{x₂} - e^{x₁})`. -/
theorem pstar_surface_log_graph_diag_dist
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (y₀ : M) {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (horth : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b)
    {Ψ : ℂ → M} {u : ℂ → ℝ} {U : Set ℂ} (openU : IsOpen U)
    (hsmooth : ∀ w ∈ U, ContDiffAt ℝ ∞ u w)
    (hgraph : ∀ w ∈ U, T (Y (Ψ w) - Y y₀) = logarithmicGraph u w)
    {x₁ x₂ θ₀ c ε : ℝ} (hx : x₁ ≤ x₂) (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (hseg : ∀ x ∈ Icc x₁ x₂, (x : ℂ) + ((θ₀ + c * (x - x₁)) : ℂ) * I ∈ U)
    (hslope : ∀ x ∈ Icc x₁ x₂, ‖utsMgSlope u ((x : ℂ) + ((θ₀ + c * (x - x₁)) : ℂ) * I)‖ ≤ ε) :
    riemannianEDistOf g (Ψ ((x₁ : ℂ) + (θ₀ : ℂ) * I))
      (Ψ ((x₂ : ℂ) + ((θ₀ + c * (x₂ - x₁)) : ℂ) * I)) ≤
      ENNReal.ofReal ((1 + ε) * (1 + c) * (Real.exp x₂ - Real.exp x₁)) := by
  let v_c : ℂ := (1 : ℂ) + (c : ℂ) * I
  let γc : ℝ → ℂ := fun x => (x : ℂ) + ((θ₀ + c * (x - x₁)) : ℂ) * I
  have hγc_eq : ∀ x : ℝ, γc x = ((x₁ : ℂ) + (θ₀ : ℂ) * I) + ((x - x₁ : ℝ) : ℂ) * v_c := fun x => by
    apply Complex.ext <;> simp [γc, v_c]; ring
  have hγc_d : ∀ x : ℝ, HasDerivAt γc v_c x := fun x => by
    have h1 : HasDerivAt (fun s : ℝ => ((x₁ : ℂ) + (θ₀ : ℂ) * I) + ((s - x₁ : ℝ) : ℂ) * v_c) v_c x := by
      simpa using (((hasDerivAt_id x).sub_const x₁).ofReal_comp.mul_const v_c).const_add ((x₁ : ℂ) + (θ₀ : ℂ) * I)
    exact h1.congr_of_eventuallyEq (Eventually.of_forall hγc_eq)
  have hvc_norm : ‖v_c‖ ≤ 1 + c := by
    have h1 := Complex.norm_le_abs_re_add_abs_im v_c
    simp only [v_c, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.one_im,
      Complex.mul_im, mul_one, zero_add, abs_one, abs_of_nonneg hc] at h1
    exact h1
  let γ : ℝ → M := Ψ ∘ γc
  have hYΨ_eq : ∀ w ∈ U, Y (Ψ w) = Y y₀ + T.symm (logarithmicGraph u w) := fun w hw => by
    have h1 := congrArg T.symm (hgraph w hw); rw [T.symm_apply_apply] at h1; rw [← h1]; abel
  have hYΨ_sm : ∀ w ∈ U, ContDiffAt ℝ ∞ (Y ∘ Ψ) w := fun w hw => by
    have hev : Y ∘ Ψ =ᶠ[𝓝 w] fun z => Y y₀ + T.symm (logarithmicGraph u z) := by
      filter_upwards [openU.mem_nhds hw] with z hz; exact hYΨ_eq z hz
    exact (contDiffAt_const.add (T.symm.contDiff.contDiffAt.comp w
      (logarithmicGraph_contDiffAt (hsmooth w hw)))).congr_of_eventuallyEq hev
  have hΨ_sm : ∀ w ∈ U, ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ Ψ w := fun w hw => by
    have hcΨ : ContinuousAt Ψ w := embedded.isInducing.continuousAt_iff.mpr (hYΨ_sm w hw).continuousAt
    have hchart := embedded_surface_parameter_chart_smooth embedded (regular (Ψ w))
      (mem_chart_source ℂ (Ψ w)) (hYΨ_sm w hw)
    rw [contMDiffAt_iff]; exact ⟨hcΨ, by simpa [extChartAt, chartAt] using hchart.contDiffWithinAt⟩
  have hγc_sm : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ γc := by
    have h1 : ContDiff ℝ ∞ γc := by
      have heq : γc = fun x : ℝ => ((x₁ : ℂ) + (θ₀ : ℂ) * I) + ((x - x₁ : ℝ) : ℂ) * v_c := funext hγc_eq
      rw [heq]
      exact contDiff_const.add ((Complex.ofRealCLM.contDiff.comp (contDiff_id.sub contDiff_const)).mul contDiff_const)
    exact h1.contMDiff
  have hγC1 : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 γ (Icc x₁ x₂) := fun x hx_m =>
    (((hΨ_sm _ (hseg x hx_m)).comp x hγc_sm.contMDiffAt).of_le (by simp)).contMDiffWithinAt
  let _ : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hγ1 : γ x₁ = Ψ ((x₁ : ℂ) + (θ₀ : ℂ) * I) := by simp [γ, γc]
  have hγ2 : γ x₂ = Ψ ((x₂ : ℂ) + ((θ₀ + c * (x₂ - x₁)) : ℂ) * I) := rfl
  have hle : riemannianEDistOf g (Ψ ((x₁ : ℂ) + (θ₀ : ℂ) * I))
      (Ψ ((x₂ : ℂ) + ((θ₀ + c * (x₂ - x₁)) : ℂ) * I)) ≤
      Manifold.pathELength (I := 𝓘(ℝ,ℂ)) (M := M) γ x₁ x₂ :=
    Manifold.riemannianEDist_le_pathELength hγC1 hγ1 hγ2 hx
  rw [← riemannianCurveELength_eq_pathELength g] at hle
  refine hle.trans ?_
  unfold riemannianCurveELength
  have hspeed_le : ∀ x ∈ Icc x₁ x₂, riemannianCurveSpeed g γ x ≤ (1 + ε) * (1 + c) * Real.exp x := by
    intro x hx_m
    have hmdX := (coordinateToEuclidean.contDiff.contMDiff.comp smoothY).mdifferentiable (by simp) (γ x)
    have hmdγ : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ x :=
      ((hΨ_sm _ (hseg x hx_m)).comp x hγc_sm.contMDiffAt).mdifferentiableAt (by simp)
    have hchain := mfderiv_comp x hmdX hmdγ
    have hev : (coordinateToEuclidean ∘ Y) ∘ γ =ᶠ[𝓝 x]
        fun s => coordinateToEuclidean (Y y₀) +
          coordinateToEuclidean (T.symm (logarithmicGraph u (γc s))) := by
      filter_upwards [(hγc_sm.continuous.isOpen_preimage U openU).mem_nhds (hseg x hx_m)] with s hs
      change coordinateToEuclidean (Y (Ψ (γc s))) = _; rw [hYΨ_eq _ hs, map_add]
    have hd0 : HasDerivAt (fun s => logarithmicGraph u (γc s))
        (fderiv ℝ (logarithmicGraph u) (γc x) v_c) x := by
      simpa only [Function.comp_def] using
        ((logarithmicGraph_contDiffAt (hsmooth _ (hseg x hx_m))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
          x (hγc_d x)
    let L : (Fin 3 → ℝ) →L[ℝ] SurfaceEuclideanSpace :=
      coordinateToEuclidean.toContinuousLinearMap.comp T.symm.toContinuousLinearMap
    have hd_all : HasDerivAt ((coordinateToEuclidean ∘ Y) ∘ γ)
        (coordinateToEuclidean (T.symm (fderiv ℝ (logarithmicGraph u) (γc x) v_c))) x :=
      ((L.hasFDerivAt.comp_hasDerivAt x hd0).const_add (coordinateToEuclidean (Y y₀))).congr_of_eventuallyEq hev
    have hval_sp : (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (γ x)
        (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ x (1 : TangentSpace 𝓘(ℝ,ℝ) x)) : SurfaceEuclideanSpace) =
        coordinateToEuclidean (T.symm (fderiv ℝ (logarithmicGraph u) (γc x) v_c)) := by
      have h1 := congrArg (fun L' : TangentSpace 𝓘(ℝ,ℝ) x →L[ℝ]
          TangentSpace 𝓘(ℝ,SurfaceEuclideanSpace) (((coordinateToEuclidean ∘ Y) ∘ γ) x) =>
          (L' (1 : TangentSpace 𝓘(ℝ,ℝ) x) : SurfaceEuclideanSpace)) hchain.symm
      refine h1.trans ?_
      rw [hd_all.hasFDerivAt.hasMFDerivAt.mfderiv]
      change ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (coordinateToEuclidean (T.symm (fderiv ℝ (logarithmicGraph u) (γc x) v_c))) 1 = _
      simp
    have hnorm_sp : riemannianCurveSpeed g γ x =
        ‖coordinateToEuclidean (T.symm (fderiv ℝ (logarithmicGraph u) (γc x) v_c))‖ := by
      unfold riemannianCurveSpeed; rw [← isometric (γ x)]
      change Real.sqrt (@inner ℝ SurfaceEuclideanSpace _
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (γ x)
            (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ x (1 : TangentSpace 𝓘(ℝ,ℝ) x)))
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (γ x)
            (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ x (1 : TangentSpace 𝓘(ℝ,ℝ) x)))) = _
      rw [hval_sp, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [hnorm_sp]
    have horth_symm : ∀ a b : Fin 3 → ℝ, T.symm a ⬝ᵥ T.symm b = a ⬝ᵥ b := fun a b => by
      have h := horth (T.symm a) (T.symm b)
      rw [T.apply_symm_apply, T.apply_symm_apply] at h; exact h.symm
    rw [pstar_orth_norm_eq T.symm horth_symm,
      logarithmicGraph_fderiv ((hsmooth _ (hseg x hx_m)).differentiableAt (by simp))]
    have hre_eq : (γc x).re = x := by simp [γc]
    have hdu : |fderiv ℝ u (γc x) v_c| ≤ ε * (1 + c) * Real.exp x := by
      have hgrad_le : ‖utsMgGrad u (γc x)‖ ≤ ε * Real.exp x := by
        rw [uts_mg_grad_norm_eq, hre_eq, mul_comm]
        exact mul_le_mul_of_nonneg_right (hslope x hx_m) (Real.exp_pos _).le
      have hinner : fderiv ℝ u (γc x) v_c = ⟪utsMgGrad u (γc x), v_c⟫ := by
        rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        have hex := real_linear_complex_expansion (fderiv ℝ u (γc x)) v_c
        simp only [smul_eq_mul] at hex; rw [hex]; simp [utsMgGrad]
      rw [hinner]
      calc |⟪utsMgGrad u (γc x), v_c⟫| ≤ ‖utsMgGrad u (γc x)‖ * ‖v_c‖ := abs_real_inner_le_norm _ _
        _ ≤ (ε * Real.exp x) * (1 + c) := mul_le_mul hgrad_le hvc_norm (norm_nonneg _) (by positivity)
        _ = ε * (1 + c) * Real.exp x := by ring
    have hsq : ‖coordinateToEuclidean ![((v_c * Complex.exp (γc x)).re),
        ((v_c * Complex.exp (γc x)).im), fderiv ℝ u (γc x) v_c]‖ ^ 2 ≤
        ((1 + ε) * (1 + c) * Real.exp x) ^ 2 := by
      rw [coordinateToEuclidean_apply, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hxy : (v_c * Complex.exp (γc x)).re ^ 2 + (v_c * Complex.exp (γc x)).im ^ 2 ≤
          ((1 + c) * Real.exp x) ^ 2 := by
        have h1 : (v_c * Complex.exp (γc x)).re ^ 2 + (v_c * Complex.exp (γc x)).im ^ 2 =
            ‖v_c * Complex.exp (γc x)‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [h1, norm_mul, Complex.norm_exp, hre_eq]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right hvc_norm (Real.exp_pos _).le) 2
      have hdu2 : fderiv ℝ u (γc x) v_c ^ 2 ≤ (ε * (1 + c) * Real.exp x) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdu 2
      have hnn : 0 ≤ (1 + c) * Real.exp x := by positivity
      nlinarith only [hxy, hdu2, hε, hnn]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  calc ∫⁻ x in Icc x₁ x₂, ENNReal.ofReal (riemannianCurveSpeed g γ x)
      ≤ ∫⁻ x in Icc x₁ x₂, ENNReal.ofReal ((1 + ε) * (1 + c) * Real.exp x) :=
        setLIntegral_mono' measurableSet_Icc fun x hx_m => ENNReal.ofReal_le_ofReal (hspeed_le x hx_m)
    _ = ENNReal.ofReal (∫ x in Icc x₁ x₂, (1 + ε) * (1 + c) * Real.exp x) := by
        have hint : IntegrableOn (fun x : ℝ => (1 + ε) * (1 + c) * Real.exp x) (Icc x₁ x₂) :=
          (continuous_const.mul Real.continuous_exp).continuousOn.integrableOn_compact isCompact_Icc
        rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => by positivity)]
    _ = ENNReal.ofReal ((1 + ε) * (1 + c) * (Real.exp x₂ - Real.exp x₁)) := by
        congr 1
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx,
          intervalIntegral.integral_const_mul, integral_exp]


end PStarSurfaceSCHelpers
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_surface_ball_sub_SigmaMinus_union_Ehat
#print axioms TwoAxisHelicoid.pstar_surface_log_graph_diag_dist
