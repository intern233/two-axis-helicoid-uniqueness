import TwoAxisHelicoid.ThinSlabPropII13DiskCore

/-!
# Thin-slab CM IV Prop II.1.3 disk-split radial-ray side lemma (`thinSlab_cut_radial_side`)
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 3. Radial-ray side lemma for any crosscut `(t₁, t₂)` -/

theorem thinSlab_cut_radial_side
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000) (hN : 24 ≤ N) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {ds : ThinSlabDoubleSpiralData d g}
    (base : ThinSlabDiskBaseData d g ds)
    {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi))
    (ht₂ : t₂ ∈ Ioo (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2))
    {W_bot W_top : Set M} {C_bot C_top : Set (sphere (0 : ℂ) 1)}
    (hWb_open : IsOpen W_bot) (hWt_open : IsOpen W_top)
    (hW_disj : Disjoint W_bot W_top)
    (hcov : base.D \ ((fun ρ => g.Ψ ((Real.log ρ : ℂ) + (t₁ : ℂ) * I)) '' Icc ((4 / 5 : ℝ) * s) (base.rStar₁ t₁) ∪
      thinSlabExtrinsicBallComponent Y V y (2 * s) ∪
      (fun ρ => ds.Ψ₂ ((Real.log ρ : ℂ) + (t₂ : ℂ) * I)) '' Icc ((4 / 5 : ℝ) * s) (base.rStar₂ t₂)) ⊆ W_bot ∪ W_top)
    (hnot_Wb : ∀ z ∈ base.τ₁ '' Ico (g.α + Real.pi) t₁ ∪ C_top ∪ base.τ₂ '' Ico (ds.α₂ + Real.pi / 2) t₂,
      (base.eC z).1 ∉ closure W_bot)
    (hnot_Wt : ∀ z ∈ base.τ₁ '' Ioc t₁ (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) ∪ C_bot ∪
      base.τ₂ '' Ioc t₂ (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2),
      (base.eC z).1 ∉ closure W_top) :
    (∀ θ ∈ Ioc t₁ (g.α + 2 * Real.pi * (N : ℝ) - Real.pi), ∀ ρ ∈ Ico ((4 / 5 : ℝ) * s) (base.rStar₁ θ),
      g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∉ thinSlabExtrinsicBallComponent Y V y (2 * s) →
      g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ W_bot) ∧
    (∀ θ ∈ Ico (g.α + Real.pi) t₁, ∀ ρ ∈ Ico ((4 / 5 : ℝ) * s) (base.rStar₁ θ),
      g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∉ thinSlabExtrinsicBallComponent Y V y (2 * s) →
      g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ W_top) ∧
    (∀ θ ∈ Ioc t₂ (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2), ∀ ρ ∈ Ico ((4 / 5 : ℝ) * s) (base.rStar₂ θ),
      ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∉ thinSlabExtrinsicBallComponent Y V y (2 * s) →
      ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ W_bot) ∧
    (∀ θ ∈ Ico (ds.α₂ + Real.pi / 2) t₂, ∀ ρ ∈ Ico ((4 / 5 : ℝ) * s) (base.rStar₂ θ),
      ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∉ thinSlabExtrinsicBallComponent Y V y (2 * s) →
      ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ W_top) := by
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hs_out4 : 50 * s < R_loc / (4 * C₂) := by
    linarith only [hs_out, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hR_pos : 0 < R_loc := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)).mp hs_out; nlinarith only [h, hs_pos, hC₂_pos]
  have hR3_lt2 : R_loc / (3 * C₂) < R_loc / (2 * C₂) := by
    have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
    linarith only [hpos, show R_loc / (3 * C₂) = (1 / 3 : ℝ) * (R_loc / C₂) by ring,
      show R_loc / (2 * C₂) = (1 / 2 : ℝ) * (R_loc / C₂) by ring]
  have htight := thinSlab_doubleSpiral_tight_height hp hε_pos hε_milli hN hC₂ hscale ds
  have hN2 : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 1)
  have hreg₂_sub_ext : ∀ z ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2),
      z ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N := fun z hz => by
    have h1 : R_loc / (4 * C₂) < (7 / 24 : ℝ) * R_loc / C₂ := by
      have hpos : 0 < R_loc / (4 * C₂) := by linarith only [hs_out4, hs_pos]
      linarith only [hpos, show (7 / 24 : ℝ) * R_loc / C₂ = (7 / 6 : ℝ) * (R_loc / (4 * C₂)) by ring]
    exact ⟨(Real.log_lt_log (by positivity) (by linarith only [hs_pos])).trans hz.1,
           hz.2.1.trans (Real.log_lt_log (by linarith only [hs_out4, hs_pos]) h1),
           by rw [ds.α₂_eq] at hz; linarith only [hz.2.2.1, Real.pi_pos],
           by rw [ds.α₂_eq] at hz; nlinarith only [hz.2.2.2, hN2, Real.pi_pos]⟩
  have hmg₂_norm : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) ds.L_norm
      ds.Ψ₂ ds.u₂_norm (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) (1 / 1000) := by
    rcases ds.choice with ⟨hff, hL, _⟩ | ⟨hft, hL, _⟩
    · rw [hL, ds.u₂_norm_eq.1 hff]; exact ds.mg₂
    · rw [hL, ds.u₂_norm_eq.2 hft]; exact almostFlatMultigraph_flip_sign ds.mg₂
  have hdom₁ : ∀ θ ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi),
      ∀ r ∈ Icc ((4 / 5 : ℝ) * s) (base.rStar₁ θ),
        (Real.log r : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := fun θ hθ r hr =>
    ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hr.1, hs_pos]),
     by simp; exact Real.log_lt_log (by linarith only [hr.1, hs_pos]) (hr.2.trans_lt ((base.rStar₁_spec θ hθ).2.1.trans hR3_lt2)),
     by simp; linarith only [hθ.1, Real.pi_pos], by simp; linarith only [hθ.2, Real.pi_pos]⟩
  have hdom₂ : ∀ θ ∈ Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2),
      ∀ r ∈ Icc ((4 / 5 : ℝ) * s) (base.rStar₂ θ),
        (Real.log r : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) := fun θ hθ r hr =>
    ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hr.1, hs_pos]),
     by simp; exact Real.log_lt_log (by linarith only [hr.1, hs_pos]) (hr.2.trans_lt ((base.rStar₂_spec θ hθ).2.1.trans (by linarith only [hs_pos]))),
     by simp; linarith only [hθ.1, Real.pi_pos], by simp; linarith only [hθ.2, Real.pi_pos]⟩
  have hg_ray_split : ∀ θ ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi), θ ≠ t₁ →
      ∀ ρ ∈ Ico ((4 / 5 : ℝ) * s) (base.rStar₁ θ),
      g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∉ thinSlabExtrinsicBallComponent Y V y (2 * s) →
      (g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ W_bot ∧ (base.eC (base.τ₁ θ)).1 ∈ closure W_bot) ∨
      (g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ W_top ∧ (base.eC (base.τ₁ θ)).1 ∈ closure W_top) := by
    intro θ hθ hne ρ hρ hnotCore
    let seg : ℝ → M := fun r => g.Ψ ((Real.log r : ℂ) + (θ : ℂ) * I)
    have hcont : ContinuousOn seg (Icc ρ (base.rStar₁ θ)) :=
      ds.mg_norm.continuous.comp (fun r hr =>
        ((Complex.continuous_ofReal.continuousAt.comp (f := Real.log) (Real.continuousAt_log (by linarith only [hr.1, hρ.1, hs_pos] : 0 < r).ne')).add
          continuousAt_const).continuousWithinAt)
        (fun r hr => hdom₁ θ hθ r ⟨hρ.1.trans hr.1, hr.2⟩)
    have hρ_ge2s : 2 * s ≤ dist (coordinateToEuclidean (Y (seg ρ))) (coordinateToEuclidean (Y y)) := by
      by_contra hlt; push Not at hlt
      exact hnotCore (thinSlab_g_in_Core_of_dist_lt_2s hp hε_pos hε_milli hN hC₂ hscale ds (hdom₁ θ hθ ρ ⟨hρ.1, hρ.2.le⟩) hlt)
    have hseg_sub : seg '' Ico ρ (base.rStar₁ θ) ⊆ W_bot ∪ W_top := by
      rintro _ ⟨r, hr, rfl⟩
      refine hcov ⟨base.g_ray_in_D θ hθ r ⟨hρ.1.trans hr.1, hr.2⟩, ?_⟩
      rintro ((⟨r', hr', hEq⟩ | hCore) | ⟨r', hr', hEq⟩)
      · have hw := g.injOn (hdom₁ t₁ (Ioo_subset_Icc_self ht₁) r' hr') (hdom₁ θ hθ r ⟨hρ.1.trans hr.1, hr.2.le⟩) hEq
        exact hne (by simpa using (congrArg Complex.im hw).symm)
      · have hr_lt2s : dist (coordinateToEuclidean (Y (seg r))) (coordinateToEuclidean (Y y)) < 2 * s :=
          mem_ball.mp (connectedComponentIn_subset _ _ hCore).2
        have hρp : 0 < ρ := by linarith only [hρ.1, hs_pos]
        have hmono := thinSlab_radial_strict_mono_sq_any ds.mg_norm hε_pos.le hε_milli (θ := θ) (r₂ := r) hρp
          (fun t ht => hdom₁ θ hθ t ⟨hρ.1.trans ht.1, ht.2.trans hr.2.le⟩)
          (fun t ht => by
            have ht_lo : (4 / 5 : ℝ) * s < t := hρ.1.trans_lt ht.1
            have hu := htight.1 t ⟨by linarith only [ht_lo, hs_pos], ht.2.trans (hr.2.le.trans_lt ((base.rStar₁_spec θ hθ).2.1.trans hR3_lt2))⟩
              θ ⟨by linarith only [hθ.1, Real.pi_pos], by linarith only [hθ.2, Real.pi_pos]⟩
            have habs : |t - s| ≤ t + s := abs_le.mpr ⟨by linarith only [ht_lo, hs_pos], by linarith only [ht_lo, hs_pos]⟩
            linarith only [hu, habs, ht_lo, hs_pos])
        have hle_m : ρ ^ 2 + ds.u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I) ^ 2 ≤
            r ^ 2 + ds.u_norm ((Real.log r : ℂ) + (θ : ℂ) * I) ^ 2 :=
          hmono.monotoneOn (left_mem_Icc.mpr hr.1) (right_mem_Icc.mpr hr.1) hr.1
        have hsq1 := thinSlab_dist_sq_g_eq ds (hdom₁ θ hθ ρ ⟨hρ.1, hρ.2.le⟩)
        have hsq2 := thinSlab_dist_sq_g_eq ds (hdom₁ θ hθ r ⟨hρ.1.trans hr.1, hr.2.le⟩)
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
          Real.exp_log hρp, Real.exp_log (hρp.trans_le hr.1)] at hsq1 hsq2
        have hle1 : (2 * s) ^ 2 ≤ dist (coordinateToEuclidean (Y (seg ρ))) (coordinateToEuclidean (Y y)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hρ_ge2s 2
        have hnn_r : 0 ≤ dist (coordinateToEuclidean (Y (seg r))) (coordinateToEuclidean (Y y)) := dist_nonneg
        have hlt2 : dist (coordinateToEuclidean (Y (seg r))) (coordinateToEuclidean (Y y)) ^ 2 < (2 * s) ^ 2 :=
          sq_lt_sq' (by linarith only [hnn_r, hs_pos]) hr_lt2s
        linarith only [hle_m, hsq1, hsq2, hle1, hlt2]
      · exact disjoint_left.mp ds.disjoint_graphs ⟨_, hdom₁ θ hθ r ⟨hρ.1.trans hr.1, hr.2.le⟩, rfl⟩
          ⟨_, hdom₂ t₂ (Ioo_subset_Icc_self ht₂) r' hr', hEq⟩
    have hpre : IsPreconnected (seg '' Ico ρ (base.rStar₁ θ)) :=
      isPreconnected_Ico.image seg (hcont.mono Ico_subset_Icc_self)
    have hend_cl : (base.eC (base.τ₁ θ)).1 ∈ closure (seg '' Ico ρ (base.rStar₁ θ)) := by
      rw [base.τ₁_eq θ hθ]
      have him := image_closure_subset_closure_image (f := fun x : Icc ρ (base.rStar₁ θ) => seg x.1)
        (s := {x : Icc ρ (base.rStar₁ θ) | x.1 < base.rStar₁ θ})
        (continuousOn_iff_continuous_domRestrict.mp hcont)
      have hr_in : (⟨base.rStar₁ θ, right_mem_Icc.mpr hρ.2.le⟩ : Icc ρ (base.rStar₁ θ)) ∈
          closure {x : Icc ρ (base.rStar₁ θ) | x.1 < base.rStar₁ θ} := by
        rw [Metric.mem_closure_iff]; intro δ hδ
        let r' := max ρ (base.rStar₁ θ - δ / 2)
        refine ⟨⟨r', ⟨le_max_left _ _, max_le hρ.2.le (by linarith only [hδ])⟩⟩, max_lt hρ.2 (by linarith only [hδ]), ?_⟩
        change |base.rStar₁ θ - r'| < δ
        rw [abs_of_nonneg (sub_nonneg.mpr (max_le hρ.2.le (by linarith only [hδ])))]
        linarith only [le_max_right ρ (base.rStar₁ θ - δ / 2), hδ]
      exact closure_mono (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x.1, ⟨x.2.1, hx⟩, rfl⟩) (him ⟨_, hr_in, rfl⟩)
    have hside : seg '' Ico ρ (base.rStar₁ θ) ⊆ W_bot ∨ seg '' Ico ρ (base.rStar₁ θ) ⊆ W_top := by
      rcases hseg_sub ⟨ρ, left_mem_Ico.mpr hρ.2, rfl⟩ with h0 | h0
      · left; intro q hq; by_contra hqnot
        have hqtop : q ∈ W_top := (hseg_sub hq).resolve_left hqnot
        obtain ⟨z, -, hz1, hz2⟩ := hpre W_bot W_top hWb_open hWt_open hseg_sub
          ⟨seg ρ, ⟨ρ, left_mem_Ico.mpr hρ.2, rfl⟩, h0⟩ ⟨q, hq, hqtop⟩
        exact disjoint_left.mp hW_disj hz1 hz2
      · right; intro q hq; by_contra hqnot
        have hqbot : q ∈ W_bot := (hseg_sub hq).resolve_right hqnot
        obtain ⟨z, -, hz1, hz2⟩ := hpre W_bot W_top hWb_open hWt_open hseg_sub
          ⟨q, hq, hqbot⟩ ⟨seg ρ, ⟨ρ, left_mem_Ico.mpr hρ.2, rfl⟩, h0⟩
        exact disjoint_left.mp hW_disj hz1 hz2
    rcases hside with hL | hR
    · exact Or.inl ⟨hL ⟨ρ, left_mem_Ico.mpr hρ.2, rfl⟩, closure_mono hL hend_cl⟩
    · exact Or.inr ⟨hR ⟨ρ, left_mem_Ico.mpr hρ.2, rfl⟩, closure_mono hR hend_cl⟩
  have hΨ₂_ray_split : ∀ θ ∈ Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2), θ ≠ t₂ →
      ∀ ρ ∈ Ico ((4 / 5 : ℝ) * s) (base.rStar₂ θ),
      ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∉ thinSlabExtrinsicBallComponent Y V y (2 * s) →
      (ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ W_bot ∧ (base.eC (base.τ₂ θ)).1 ∈ closure W_bot) ∨
      (ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ W_top ∧ (base.eC (base.τ₂ θ)).1 ∈ closure W_top) := by
    intro θ hθ hne ρ hρ hnotCore
    let seg : ℝ → M := fun r => ds.Ψ₂ ((Real.log r : ℂ) + (θ : ℂ) * I)
    have hcont : ContinuousOn seg (Icc ρ (base.rStar₂ θ)) :=
      hmg₂_norm.continuous.comp (fun r hr =>
        ((Complex.continuous_ofReal.continuousAt.comp (f := Real.log) (Real.continuousAt_log (by linarith only [hr.1, hρ.1, hs_pos] : 0 < r).ne')).add
          continuousAt_const).continuousWithinAt)
        (fun r hr => hdom₂ θ hθ r ⟨hρ.1.trans hr.1, hr.2⟩)
    have hρ_ge2s : 2 * s ≤ dist (coordinateToEuclidean (Y (seg ρ))) (coordinateToEuclidean (Y y)) := by
      by_contra hlt; push Not at hlt
      exact hnotCore (thinSlab_Ψ₂_in_Core_of_dist_lt_2s hp hε_pos hε_milli hN hC₂ hscale ds (hdom₂ θ hθ ρ ⟨hρ.1, hρ.2.le⟩) hlt)
    have hseg_sub : seg '' Ico ρ (base.rStar₂ θ) ⊆ W_bot ∪ W_top := by
      rintro _ ⟨r, hr, rfl⟩
      refine hcov ⟨base.Ψ₂_ray_in_D θ hθ r ⟨hρ.1.trans hr.1, hr.2⟩, ?_⟩
      rintro ((⟨r', hr', hEq⟩ | hCore) | ⟨r', hr', hEq⟩)
      · exact disjoint_left.mp ds.disjoint_graphs ⟨_, hdom₁ t₁ (Ioo_subset_Icc_self ht₁) r' hr', hEq⟩
          ⟨_, hdom₂ θ hθ r ⟨hρ.1.trans hr.1, hr.2.le⟩, rfl⟩
      · have hr_lt2s : dist (coordinateToEuclidean (Y (seg r))) (coordinateToEuclidean (Y y)) < 2 * s :=
          mem_ball.mp (connectedComponentIn_subset _ _ hCore).2
        have hρp : 0 < ρ := by linarith only [hρ.1, hs_pos]
        have hmono := thinSlab_radial_strict_mono_sq_any hmg₂_norm (by norm_num : (0 : ℝ) ≤ 1 / 1000) le_rfl (θ := θ) (r₂ := r) hρp
          (fun t ht => hdom₂ θ hθ t ⟨hρ.1.trans ht.1, ht.2.trans hr.2.le⟩)
          (fun t ht => by
            have ht_lo : (4 / 5 : ℝ) * s < t := hρ.1.trans_lt ht.1
            have hu := htight.2 _ (hreg₂_sub_ext _ (hdom₂ θ hθ t ⟨hρ.1.trans ht.1.le, ht.2.le.trans hr.2.le⟩))
            simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
              Real.exp_log (hρp.trans ht.1)] at hu
            have habs : |t - s| ≤ t + s := abs_le.mpr ⟨by linarith only [ht_lo, hs_pos], by linarith only [ht_lo, hs_pos]⟩
            linarith only [hu, habs, ht_lo, hs_pos])
        have hle_m : ρ ^ 2 + ds.u₂_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I) ^ 2 ≤
            r ^ 2 + ds.u₂_norm ((Real.log r : ℂ) + (θ : ℂ) * I) ^ 2 :=
          hmono.monotoneOn (left_mem_Icc.mpr hr.1) (right_mem_Icc.mpr hr.1) hr.1
        have hsq1 := thinSlab_dist_sq_Ψ₂_eq ds (hreg₂_sub_ext _ (hdom₂ θ hθ ρ ⟨hρ.1, hρ.2.le⟩))
        have hsq2 := thinSlab_dist_sq_Ψ₂_eq ds (hreg₂_sub_ext _ (hdom₂ θ hθ r ⟨hρ.1.trans hr.1, hr.2.le⟩))
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
          Real.exp_log hρp, Real.exp_log (hρp.trans_le hr.1)] at hsq1 hsq2
        have hle1 : (2 * s) ^ 2 ≤ dist (coordinateToEuclidean (Y (seg ρ))) (coordinateToEuclidean (Y y)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hρ_ge2s 2
        have hnn_r : 0 ≤ dist (coordinateToEuclidean (Y (seg r))) (coordinateToEuclidean (Y y)) := dist_nonneg
        have hlt2 : dist (coordinateToEuclidean (Y (seg r))) (coordinateToEuclidean (Y y)) ^ 2 < (2 * s) ^ 2 :=
          sq_lt_sq' (by linarith only [hnn_r, hs_pos]) hr_lt2s
        linarith only [hle_m, hsq1, hsq2, hle1, hlt2]
      · have hw := ds.injOn₂ (hdom₂ t₂ (Ioo_subset_Icc_self ht₂) r' hr') (hdom₂ θ hθ r ⟨hρ.1.trans hr.1, hr.2.le⟩) hEq
        exact hne (by simpa using (congrArg Complex.im hw).symm)
    have hpre : IsPreconnected (seg '' Ico ρ (base.rStar₂ θ)) :=
      isPreconnected_Ico.image seg (hcont.mono Ico_subset_Icc_self)
    have hend_cl : (base.eC (base.τ₂ θ)).1 ∈ closure (seg '' Ico ρ (base.rStar₂ θ)) := by
      rw [base.τ₂_eq θ hθ]
      have him := image_closure_subset_closure_image (f := fun x : Icc ρ (base.rStar₂ θ) => seg x.1)
        (s := {x : Icc ρ (base.rStar₂ θ) | x.1 < base.rStar₂ θ})
        (continuousOn_iff_continuous_domRestrict.mp hcont)
      have hr_in : (⟨base.rStar₂ θ, right_mem_Icc.mpr hρ.2.le⟩ : Icc ρ (base.rStar₂ θ)) ∈
          closure {x : Icc ρ (base.rStar₂ θ) | x.1 < base.rStar₂ θ} := by
        rw [Metric.mem_closure_iff]; intro δ hδ
        let r' := max ρ (base.rStar₂ θ - δ / 2)
        refine ⟨⟨r', ⟨le_max_left _ _, max_le hρ.2.le (by linarith only [hδ])⟩⟩, max_lt hρ.2 (by linarith only [hδ]), ?_⟩
        change |base.rStar₂ θ - r'| < δ
        rw [abs_of_nonneg (sub_nonneg.mpr (max_le hρ.2.le (by linarith only [hδ])))]
        linarith only [le_max_right ρ (base.rStar₂ θ - δ / 2), hδ]
      exact closure_mono (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x.1, ⟨x.2.1, hx⟩, rfl⟩) (him ⟨_, hr_in, rfl⟩)
    have hside : seg '' Ico ρ (base.rStar₂ θ) ⊆ W_bot ∨ seg '' Ico ρ (base.rStar₂ θ) ⊆ W_top := by
      rcases hseg_sub ⟨ρ, left_mem_Ico.mpr hρ.2, rfl⟩ with h0 | h0
      · left; intro q hq; by_contra hqnot
        have hqtop : q ∈ W_top := (hseg_sub hq).resolve_left hqnot
        obtain ⟨z, -, hz1, hz2⟩ := hpre W_bot W_top hWb_open hWt_open hseg_sub
          ⟨seg ρ, ⟨ρ, left_mem_Ico.mpr hρ.2, rfl⟩, h0⟩ ⟨q, hq, hqtop⟩
        exact disjoint_left.mp hW_disj hz1 hz2
      · right; intro q hq; by_contra hqnot
        have hqbot : q ∈ W_bot := (hseg_sub hq).resolve_right hqnot
        obtain ⟨z, -, hz1, hz2⟩ := hpre W_bot W_top hWb_open hWt_open hseg_sub
          ⟨q, hq, hqbot⟩ ⟨seg ρ, ⟨ρ, left_mem_Ico.mpr hρ.2, rfl⟩, h0⟩
        exact disjoint_left.mp hW_disj hz1 hz2
    rcases hside with hL | hR
    · exact Or.inl ⟨hL ⟨ρ, left_mem_Ico.mpr hρ.2, rfl⟩, closure_mono hL hend_cl⟩
    · exact Or.inr ⟨hR ⟨ρ, left_mem_Ico.mpr hρ.2, rfl⟩, closure_mono hR hend_cl⟩
  refine ⟨fun θ hθ ρ hρ hnc => ?_, fun θ hθ ρ hρ hnc => ?_, fun θ hθ ρ hρ hnc => ?_, fun θ hθ ρ hρ hnc => ?_⟩
  · rcases hg_ray_split θ ⟨ht₁.1.le.trans hθ.1.le, hθ.2⟩ hθ.1.ne' ρ hρ hnc with ⟨h, _⟩ | ⟨_, hcl⟩
    · exact h
    · exact absurd hcl (hnot_Wt _ (Or.inl (Or.inl ⟨θ, hθ, rfl⟩)))
  · rcases hg_ray_split θ ⟨hθ.1, hθ.2.le.trans ht₁.2.le⟩ hθ.2.ne ρ hρ hnc with ⟨_, hcl⟩ | ⟨h, _⟩
    · exact absurd hcl (hnot_Wb _ (Or.inl (Or.inl ⟨θ, hθ, rfl⟩)))
    · exact h
  · rcases hΨ₂_ray_split θ ⟨ht₂.1.le.trans hθ.1.le, hθ.2⟩ hθ.1.ne' ρ hρ hnc with ⟨h, _⟩ | ⟨_, hcl⟩
    · exact h
    · exact absurd hcl (hnot_Wt _ (Or.inr ⟨θ, hθ, rfl⟩))
  · rcases hΨ₂_ray_split θ ⟨hθ.1, hθ.2.le.trans ht₂.2.le⟩ hθ.2.ne ρ hρ hnc with ⟨_, hcl⟩ | ⟨h, _⟩
    · exact absurd hcl (hnot_Wb _ (Or.inr ⟨θ, hθ, rfl⟩))
    · exact h

/-! ## 4. Separator ordering outside `B̄_{3 * s}(y)` for `U_low` and `U_high` -/


end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_cut_radial_side
