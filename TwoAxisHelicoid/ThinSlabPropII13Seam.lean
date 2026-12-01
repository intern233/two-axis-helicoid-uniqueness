import TwoAxisHelicoid.ThinSlabPropII13SeamPush

/-!
# Thin-slab CM IV Prop II.1.3 bottom-seam contact (`bottom_seam_in_SigmaMinus`)

Proves `thinSlab_bottom_seam_in_SigmaMinus`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open DifferentialGeometry
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)


/-! ## 3. Option B `bottom_seam_in_SigmaMinus` for `SigmaMinus` -/

theorem thinSlab_bottom_seam_in_SigmaMinus
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000) (hN : 24 ≤ N) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {ds : ThinSlabDoubleSpiralData d g}
    {base : ThinSlabDiskBaseData d g ds}
    (sp : ThinSlabDiskSplitData d g ds base) :
    let SigmaMinus := if 0 ≤ ds.L_norm ![0, 0, 1] 2 then sp.U_low else sp.U_high
    ∀ ρ : ℝ, 4 * s < ρ → ρ < R_loc / (5 * C₂) → ∀ η : ℝ, 0 < η →
      (∃ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
        w.re = Real.log ρ ∧
        ((∀ z ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
            z + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N →
            0 < g.T ![0, 0, 1] 2 * sublinearSepSeparation g.u z → |w.im - g.α| < η) ∧
         (∀ z ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
            z + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N →
            g.T ![0, 0, 1] 2 * sublinearSepSeparation g.u z < 0 →
              |w.im - (g.α + 2 * Real.pi * (N : ℝ))| < η) ∧
         (|w.im - g.α| < η ∨ |w.im - (g.α + 2 * Real.pi * (N : ℝ))| < η)) ∧
        ∃ q ∈ SigmaMinus \ closure (g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N ∪
            ds.Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2)),
          thinSlabIntrinsicEDist d (g.Ψ w) q < ENNReal.ofReal η) ∧
      (∃ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2),
        w.re = Real.log ρ ∧
        ((∀ z ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2),
            z + logarithmicGraphStep ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) →
            0 < g.T ![0, 0, 1] 2 * sublinearSepSeparation ds.u₂ z → |w.im - ds.α₂| < η) ∧
         (∀ z ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2),
            z + logarithmicGraphStep ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) →
            g.T ![0, 0, 1] 2 * sublinearSepSeparation ds.u₂ z < 0 →
              |w.im - (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ))| < η) ∧
         (|w.im - ds.α₂| < η ∨ |w.im - (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ))| < η)) ∧
        ∃ q ∈ SigmaMinus \ closure (g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N ∪
            ds.Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2)),
          thinSlabIntrinsicEDist d (ds.Ψ₂ w) q < ENNReal.ofReal η) := by
  intro SigmaMinus ρ hρ_lo hρ_hi η hη_pos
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
  have hR5_lt_R4 : R_loc / (5 * C₂) < R_loc / (4 * C₂) := by
    have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
    linarith only [hpos, show R_loc / (5 * C₂) = (1 / 5 : ℝ) * (R_loc / C₂) by ring,
      show R_loc / (4 * C₂) = (1 / 4 : ℝ) * (R_loc / C₂) by ring]
  have hR5_lt_R2 : R_loc / (5 * C₂) < R_loc / (2 * C₂) :=
    hR5_lt_R4.trans (by linarith only [hs_out, hs_out4, hs_pos, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring])
  have hR3_lt2 : R_loc / (3 * C₂) < R_loc / (2 * C₂) := by
    have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
    linarith only [hpos, show R_loc / (3 * C₂) = (1 / 3 : ℝ) * (R_loc / C₂) by ring,
      show R_loc / (2 * C₂) = (1 / 2 : ℝ) * (R_loc / C₂) by ring]
  have hN24 : (24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
  have hN2 : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 1)
  have hN3 : ((N - 3 : ℕ) : ℝ) + 1 = ((N - 2 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 2)
  have hN21 : (21 : ℝ) ≤ ((N - 3 : ℕ) : ℝ) := by exact_mod_cast (show 21 ≤ N - 3 by omega)
  have hN22 : (22 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (show 22 ≤ N - 2 by omega)
  have htight := thinSlab_doubleSpiral_tight_height hp hε_pos hε_milli hN hC₂ hscale ds
  have hreg₂_sub_ext : ∀ z ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2),
      z ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N := fun z hz => by
    have h1 : R_loc / (4 * C₂) < (7 / 24 : ℝ) * R_loc / C₂ := by
      have hpos : 0 < R_loc / (4 * C₂) := by linarith only [hs_out4, hs_pos]
      linarith only [hpos, show (7 / 24 : ℝ) * R_loc / C₂ = (7 / 6 : ℝ) * (R_loc / (4 * C₂)) by ring]
    exact ⟨(Real.log_lt_log (by positivity) (by linarith only [hs_pos])).trans hz.1,
           hz.2.1.trans (Real.log_lt_log (by linarith only [hs_out4, hs_pos]) h1),
           by rw [ds.α₂_eq] at hz; linarith only [hz.2.2.1, Real.pi_pos],
           by rw [ds.α₂_eq] at hz; nlinarith only [hz.2.2.2, hN1, hN2, Real.pi_pos]⟩
  have hmg₂_norm : AlmostFlatMultigraph (fun p => Y p - Y y) (surfaceCurvatureScale Y) ds.L_norm
      ds.Ψ₂ ds.u₂_norm (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) (1 / 1000) := by
    rcases ds.choice with ⟨hff, hL, _⟩ | ⟨hft, hL, _⟩
    · rw [hL, ds.u₂_norm_eq.1 hff]; exact ds.mg₂
    · rw [hL, ds.u₂_norm_eq.2 hft]; exact almostFlatMultigraph_flip_sign ds.mg₂
  have hα_opp₁ : Complex.exp ((ds.α₂ : ℂ) * I) = -Complex.exp ((g.α : ℂ) * I) := by
    rw [ds.α₂_eq, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hα_opp₂ : Complex.exp ((g.α : ℂ) * I) = -Complex.exp ((ds.α₂ : ℂ) * I) := by rw [hα_opp₁, neg_neg]
  have hU_disj_lh : ∀ p, 3 * s < dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y)) →
      p ∈ sp.U_low → p ∈ sp.U_high → False := fun p hgt3 hl hh => by
    have hlt4 : dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y)) < base.R_out :=
      mem_ball.mp (base.D_maps (sp.W_low_sub_D (sp.U_low_eq ▸ hl).1))
    have h1 := sp.U_low_height_le p hl hgt3
    have h2 := sp.U_high_height_ge p hh hgt3
    set z := spatialGraphProjection 0 1 (ds.L_norm (Y p - Y y))
    by_cases hz : ‖z‖ ≤ s
    · have hsq : dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y)) ^ 2 =
          ‖z‖ ^ 2 + ds.L_norm (Y p - Y y) 2 ^ 2 := by
        have hd : dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y)) =
            ‖coordinateToEuclidean (ds.L_norm (Y p - Y y))‖ := by
          rw [orthogonal_coord_norm_eq ds.L_orth, map_sub, dist_eq_norm]
        rw [hd, ← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, star_trivial,
          Complex.sq_norm, Complex.normSq_apply]
        have hre : z.re = ds.L_norm (Y p - Y y) 0 := by simp [z, spatialGraphProjection]
        have him : z.im = ds.L_norm (Y p - Y y) 1 := by simp [z, spatialGraphProjection]
        rw [hre, him]; simp [dotProduct, Fin.sum_univ_three]; ring
      have hp2_sq : ds.L_norm (Y p - Y y) 2 ^ 2 ≤ ((176 / 100 : ℝ) * s) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith only [h2, hz, hs_pos], by linarith only [h1, hz, hs_pos]⟩) 2
      have h3sq : (3 * s) ^ 2 < dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y)) ^ 2 :=
        sq_lt_sq' (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y p)) (y := coordinateToEuclidean (Y y)), hs_pos]) hgt3
      nlinarith only [hsq, hp2_sq, h3sq, hz, norm_nonneg z, hs_pos]
    · push Not at hz
      have hz_lt : ‖z‖ < R_loc / (2 * C₂) := by
        have hle : ‖z‖ ≤ dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y)) := by
          have hd : dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y)) =
              ‖coordinateToEuclidean (ds.L_norm (Y p - Y y))‖ := by
            rw [orthogonal_coord_norm_eq ds.L_orth, map_sub, dist_eq_norm]
          rw [hd]
          have hns : ‖coordinateToEuclidean (ds.L_norm (Y p - Y y))‖ ^ 2 =
              ‖z‖ ^ 2 + ds.L_norm (Y p - Y y) 2 ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, star_trivial,
              Complex.sq_norm, Complex.normSq_apply]
            have hre : z.re = ds.L_norm (Y p - Y y) 0 := by simp [z, spatialGraphProjection]
            have him : z.im = ds.L_norm (Y p - Y y) 1 := by simp [z, spatialGraphProjection]
            rw [hre, him]; simp [dotProduct, Fin.sum_univ_three]; ring
          nlinarith only [hns, sq_nonneg (ds.L_norm (Y p - Y y) 2), norm_nonneg z,
            norm_nonneg (coordinateToEuclidean (ds.L_norm (Y p - Y y)))]
        linarith only [hle, hlt4, base.R_out_mem.2, hs_out, hs_out4, hs_pos,
          show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
      set τ : ℝ := Complex.arg (z * Complex.exp (-(((g.α + 5 * Real.pi : ℝ) : ℂ) * I)))
      have hτ_lo : -Real.pi < τ := Complex.neg_pi_lt_arg _
      have hτ_hi : τ ≤ Real.pi := Complex.arg_le_pi _
      let w0 : ℂ := (Real.log ‖z‖ : ℂ) + ((g.α + 5 * Real.pi + τ : ℝ) : ℂ) * I
      have hw0_mem : w0 ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 4 * Real.pi) (N - 4) := by
        have hN4 : ((N - 4 : ℕ) : ℝ) + 4 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 4 ≤ N)
        exact ⟨by simp [w0]; exact Real.log_lt_log (by positivity) (by linarith only [hz, hs_pos]),
               by simp [w0]; exact Real.log_lt_log (hs_pos.trans hz) hz_lt,
               by simp [w0]; linarith only [hτ_lo],
               by simp [w0]; nlinarith only [hτ_hi, hN24, hN4, Real.pi_pos]⟩
      have hw0_exp : Complex.exp w0 = z := by
        have hpol := Complex.norm_mul_exp_arg_mul_I (z * Complex.exp (-(((g.α + 5 * Real.pi : ℝ) : ℂ) * I)))
        have hnorm_e : ‖Complex.exp (-(((g.α + 5 * Real.pi : ℝ) : ℂ) * I))‖ = 1 := by rw [Complex.norm_exp]; simp
        rw [norm_mul, hnorm_e, mul_one] at hpol
        dsimp only [w0]; rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (hs_pos.trans hz),
          Complex.ofReal_add, add_mul, Complex.exp_add]
        calc (‖z‖ : ℂ) * (Complex.exp (((g.α + 5 * Real.pi : ℝ) : ℂ) * I) * Complex.exp ((τ : ℂ) * I))
            = Complex.exp (((g.α + 5 * Real.pi : ℝ) : ℂ) * I) * ((‖z‖ : ℂ) * Complex.exp ((τ : ℂ) * I)) := by ring
          _ = Complex.exp (((g.α + 5 * Real.pi : ℝ) : ℂ) * I) * (z * Complex.exp (-(((g.α + 5 * Real.pi : ℝ) : ℂ) * I))) := by rw [hpol]
          _ = z * (Complex.exp (((g.α + 5 * Real.pi : ℝ) : ℂ) * I) * Complex.exp (-(((g.α + 5 * Real.pi : ℝ) : ℂ) * I))) := by ring
          _ = z := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      have hlo_w := sp.U_low_below_g_inner2 p hl hgt3 w0 hw0_mem hw0_exp.symm
      have hhi_w := sp.U_high_above_g_inner2 p hh hgt3 w0 hw0_mem hw0_exp.symm
      linarith only [hlo_w, hhi_w]
  -- Sign link between `ds.L_norm ![0,0,1] 2` and `g.T ![0,0,1] 2 * sublinearSepSeparation`.
  have hsign_g : ∀ z ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
      z + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N →
      (0 ≤ ds.L_norm ![0, 0, 1] 2 → g.T ![0, 0, 1] 2 * sublinearSepSeparation g.u z ≤ 0) ∧
      (ds.L_norm ![0, 0, 1] 2 < 0 → 0 < g.T ![0, 0, 1] 2 * sublinearSepSeparation g.u z) := by
    intro z hz hz'
    have hsep := ds.sep_norm z hz hz'
    rcases ds.choice with ⟨hff, hL, hu⟩ | ⟨hft, hL, hu⟩
    · have hsep_g : sublinearSepSeparation g.u z < 0 := by
        simpa [sublinearSepSeparation, hu] using hsep
      have hL2 : ds.L_norm ![0, 0, 1] 2 = g.T ![0, 0, 1] 2 := by rw [hL]
      rw [hL2]
      exact ⟨fun h => mul_nonpos_of_nonneg_of_nonpos h hsep_g.le, fun h => mul_pos_of_neg_of_neg h hsep_g⟩
    · have hsep_g : 0 < sublinearSepSeparation g.u z := by
        have : -g.u (z + logarithmicGraphStep) - (-g.u z) < 0 := by
          simpa [sublinearSepSeparation, hu] using hsep
        dsimp [sublinearSepSeparation]; linarith only [this]
      have hL2 : ds.L_norm ![0, 0, 1] 2 = -(g.T ![0, 0, 1] 2) := by
        rw [hL]; simp [utsMgHeightFlip]
      rw [hL2]
      exact ⟨fun h => mul_nonpos_of_nonpos_of_nonneg (by linarith only [h]) hsep_g.le,
             fun h => mul_pos (by linarith only [h]) hsep_g⟩
  have hsign_u₂ : ∀ z ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2),
      z + logarithmicGraphStep ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) →
      (0 ≤ ds.L_norm ![0, 0, 1] 2 → g.T ![0, 0, 1] 2 * sublinearSepSeparation ds.u₂ z ≤ 0) ∧
      (ds.L_norm ![0, 0, 1] 2 < 0 → 0 < g.T ![0, 0, 1] 2 * sublinearSepSeparation ds.u₂ z) := by
    intro z hz hz'
    have hsep_n : sublinearSepSeparation ds.u₂_norm z < 0 := by
      have h1 := (ds.Ψ₂_between_ext z (hreg₂_sub_ext z hz)).1
      have h2 := (ds.Ψ₂_between_ext (z + logarithmicGraphStep) (hreg₂_sub_ext _ hz')).2
      dsimp [sublinearSepSeparation]; linarith only [h1, h2]
    rcases ds.choice with ⟨hff, hL, _⟩ | ⟨hft, hL, _⟩
    · have hsep_2 : sublinearSepSeparation ds.u₂ z < 0 := by
        simpa [sublinearSepSeparation, ds.u₂_norm_eq.1 hff] using hsep_n
      have hL2 : ds.L_norm ![0, 0, 1] 2 = g.T ![0, 0, 1] 2 := by rw [hL]
      rw [hL2]
      exact ⟨fun h => mul_nonpos_of_nonneg_of_nonpos h hsep_2.le, fun h => mul_pos_of_neg_of_neg h hsep_2⟩
    · have hsep_2 : 0 < sublinearSepSeparation ds.u₂ z := by
        have : -ds.u₂ (z + logarithmicGraphStep) - (-ds.u₂ z) < 0 := by
          simpa [sublinearSepSeparation, ds.u₂_norm_eq.2 hft] using hsep_n
        dsimp [sublinearSepSeparation]; linarith only [this]
      have hL2 : ds.L_norm ![0, 0, 1] 2 = -(g.T ![0, 0, 1] 2) := by
        rw [hL]; simp [utsMgHeightFlip]
      rw [hL2]
      exact ⟨fun h => mul_nonpos_of_nonpos_of_nonneg (by linarith only [h]) hsep_2.le,
             fun h => mul_pos (by linarith only [h]) hsep_2⟩
  -- Shared frontier helper in `base.D`.
  have hfr_Ul_sheets : ∀ p ∈ frontier sp.U_low,
      dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y)) < base.R_out →
      p ∈ g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N ∪
        ds.Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) ∪
        closure (thinSlabExtrinsicBallComponent Y V y (2 * s)) := by
    intro p hpfr hlt
    rcases sp.frontier_U_low_in_D p hpfr hlt with (⟨r', hr', rfl⟩ | ⟨r', hr', rfl⟩) | hcl
    · have ht₁ : g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) :=
        ⟨by nlinarith only [hN24, hN1, Real.pi_pos], by nlinarith only [hN1, Real.pi_pos]⟩
      exact Or.inl (Or.inl ⟨_, ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hr'.1, hs_pos]),
        by simp; exact Real.log_lt_log (by linarith only [hr'.1, hs_pos]) ((hr'.2.trans_lt (base.rStar₁_spec _ ht₁).2.1).trans hR3_lt2),
        by simp; nlinarith only [hN24, hN1, Real.pi_pos], by simp; nlinarith only [hN1, Real.pi_pos]⟩, rfl⟩)
    · have ht₂ : ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ) ∈
          Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) :=
        ⟨by nlinarith only [hN21, Real.pi_pos], by nlinarith only [hN3, Real.pi_pos]⟩
      exact Or.inl (Or.inr ⟨_, ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hr'.1, hs_pos]),
        by simp; exact Real.log_lt_log (by linarith only [hr'.1, hs_pos]) ((hr'.2.trans_lt (base.rStar₂_spec _ ht₂).2.1).trans (by linarith only [hs_pos])),
        by simp; nlinarith only [hN21, Real.pi_pos], by simp; nlinarith only [hN3, Real.pi_pos]⟩, rfl⟩)
    · exact Or.inr hcl
  have hfr_Uh_sheets : ∀ p ∈ frontier sp.U_high,
      dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y)) < base.R_out →
      p ∈ g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N ∪
        ds.Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) ∪
        closure (thinSlabExtrinsicBallComponent Y V y (2 * s)) := by
    intro p hpfr hlt
    rcases sp.frontier_U_high_in_D p hpfr hlt with (⟨r', hr', rfl⟩ | ⟨r', hr', rfl⟩) | hcl
    · have ht₁ : g.α + 2 * Real.pi ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) :=
        ⟨by linarith only [Real.pi_pos], by nlinarith only [hN24, Real.pi_pos]⟩
      exact Or.inl (Or.inl ⟨_, ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hr'.1, hs_pos]),
        by simp; exact Real.log_lt_log (by linarith only [hr'.1, hs_pos]) ((hr'.2.trans_lt (base.rStar₁_spec _ ht₁).2.1).trans hR3_lt2),
        by simp; linarith only [Real.pi_pos], by simp; nlinarith only [hN24, Real.pi_pos]⟩, rfl⟩)
    · have ht₂ : ds.α₂ + 2 * Real.pi ∈
          Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) :=
        ⟨by linarith only [Real.pi_pos], by nlinarith only [hN22, Real.pi_pos]⟩
      exact Or.inl (Or.inr ⟨_, ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hr'.1, hs_pos]),
        by simp; exact Real.log_lt_log (by linarith only [hr'.1, hs_pos]) ((hr'.2.trans_lt (base.rStar₂_spec _ ht₂).2.1).trans (by linarith only [hs_pos])),
        by simp; linarith only [Real.pi_pos], by simp; nlinarith only [hN22, Real.pi_pos]⟩, rfl⟩)
    · exact Or.inr hcl
  have htight₁ : ∀ z ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
      |ds.u_norm z| ≤ (175 / 100 : ℝ) * s + (1 / 1000 : ℝ) * |Real.exp z.re - s| := fun z hz => by
    have hρ_lo' : s / 4 < Real.exp z.re := by rw [← Real.exp_log (by positivity : (0 : ℝ) < s / 4)]; exact Real.exp_lt_exp.mpr hz.1
    have hρ_hi' : Real.exp z.re < R_loc / (2 * C₂) := by
      rw [← Real.exp_log (by linarith only [hs_out, hs_pos] : (0 : ℝ) < R_loc / (2 * C₂))]; exact Real.exp_lt_exp.mpr hz.2.1
    have h := htight.1 (Real.exp z.re) ⟨hρ_lo', hρ_hi'⟩ z.im ⟨hz.2.2.1, hz.2.2.2⟩
    rwa [Real.log_exp, Complex.re_add_im] at h
  have hpolar_g : ∀ {ρ' θ : ℝ},
      s / 4 < ρ' → ρ' < R_loc / (2 * C₂) → g.α < θ → θ < g.α + 2 * Real.pi * (N : ℝ) →
      (Real.log ρ' : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
    intro ρ' θ h2 h3 h4 h5
    have h1 : (0 : ℝ) < s / 4 := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
      exact Real.log_lt_log h1 h2
    · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
      exact Real.log_lt_log (h1.trans h2) h3
    · simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one, add_zero, zero_add]
      exact h4
    · simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one, add_zero, zero_add]
      exact h5
  have hpolar₂ : ∀ {ρ' θ : ℝ},
      3 * s / 4 < ρ' → ρ' < R_loc / (4 * C₂) → ds.α₂ < θ → θ < ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) →
      (Real.log ρ' : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) := by
    intro ρ' θ h2 h3 h4 h5
    have h1 : (0 : ℝ) < 3 * s / 4 := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
      exact Real.log_lt_log h1 h2
    · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
      exact Real.log_lt_log (h1.trans h2) h3
    · simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one, add_zero, zero_add]
      exact h4
    · simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one, add_zero, zero_add]
      exact h5
  have hg_dist_gt3 : ∀ r' ∈ Ioo (2 * s) (R_loc / (5 * C₂)), ∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
      3 * s < r' → 3 * s < dist (coordinateToEuclidean (Y (g.Ψ ((Real.log r' : ℂ) + (θ : ℂ) * I)))) (coordinateToEuclidean (Y y)) := by
    intro r' hr' θ hθ h3
    have hrp : 0 < r' := by linarith only [hr'.1, hs_pos]
    have hsq := thinSlab_dist_sq_g_eq ds
      (hpolar_g (by linarith only [hr'.1, hs_pos]) (hr'.2.trans hR5_lt_R2) hθ.1 hθ.2)
    have hre : ((Real.log r' : ℂ) + (θ : ℂ) * I).re = Real.log r' := by simp
    rw [hre, Real.exp_log hrp] at hsq
    nlinarith only [hsq, sq_nonneg (ds.u_norm ((Real.log r' : ℂ) + (θ : ℂ) * I)), h3, hrp,
      dist_nonneg (x := coordinateToEuclidean (Y (g.Ψ ((Real.log r' : ℂ) + (θ : ℂ) * I)))) (y := coordinateToEuclidean (Y y))]
  have hΨ₂_dist_gt3 : ∀ r' ∈ Ioo (2 * s) (R_loc / (5 * C₂)), ∀ θ ∈ Ioo ds.α₂ (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ)),
      3 * s < r' → 3 * s < dist (coordinateToEuclidean (Y (ds.Ψ₂ ((Real.log r' : ℂ) + (θ : ℂ) * I)))) (coordinateToEuclidean (Y y)) := by
    intro r' hr' θ hθ h3
    have hrp : 0 < r' := by linarith only [hr'.1, hs_pos]
    have hsq := thinSlab_dist_sq_Ψ₂_eq ds (hreg₂_sub_ext _
      (hpolar₂ (by linarith only [hr'.1, hs_pos]) (hr'.2.trans hR5_lt_R4) hθ.1 hθ.2))
    have hre : ((Real.log r' : ℂ) + (θ : ℂ) * I).re = Real.log r' := by simp
    rw [hre, Real.exp_log hrp] at hsq
    nlinarith only [hsq, sq_nonneg (ds.u₂_norm ((Real.log r' : ℂ) + (θ : ℂ) * I)), h3, hrp,
      dist_nonneg (x := coordinateToEuclidean (Y (ds.Ψ₂ ((Real.log r' : ℂ) + (θ : ℂ) * I)))) (y := coordinateToEuclidean (Y y))]
  have hconn_not_mem : ∀ {U : Set M} {γ : ℝ → M} {a b : ℝ},
      a ≤ b → IsOpen U → ContinuousOn γ (Icc a b) →
      (∀ t ∈ Icc a b, γ t ∉ frontier U) → γ b ∉ U → γ a ∉ U := by
    intro U γ a b hab hUo hγc hnofr hb ha
    have hpre := (isPreconnected_Icc (a := a) (b := b)).image γ hγc
    have hsub : γ '' Icc a b ⊆ U ∪ (closure U)ᶜ := by
      rintro _ ⟨t, ht, rfl⟩
      by_cases hU : γ t ∈ U
      · exact Or.inl hU
      · exact Or.inr fun hcl => hnofr t ht ⟨hcl, by rwa [hUo.interior_eq]⟩
    have h1 : (γ '' Icc a b ∩ U).Nonempty := ⟨γ a, ⟨a, left_mem_Icc.mpr hab, rfl⟩, ha⟩
    have h2 : (γ '' Icc a b ∩ (closure U)ᶜ).Nonempty :=
      ⟨γ b, ⟨b, right_mem_Icc.mpr hab, rfl⟩, fun hcl => hnofr b (right_mem_Icc.mpr hab) ⟨hcl, by rwa [hUo.interior_eq]⟩⟩
    obtain ⟨p, _, hpU, hpnc⟩ := hpre U (closure U)ᶜ hUo isClosed_closure.isOpen_compl hsub h1 h2
    exact hpnc (subset_closure hpU)
  have h4s_lt5 : 4 * s < R_loc / (5 * C₂) := by
    have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
    have h1 : 200 * s < R_loc / C₂ := by
      have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)).mp hs_out
      rw [lt_div_iff₀ hC₂_pos]; nlinarith only [h2, hC₂_pos, hs_pos]
    linarith only [h1, show R_loc / (5 * C₂) = (1 / 5 : ℝ) * (R_loc / C₂) by ring, hs_pos]
  -- Split on the sign of `ds.L_norm ![0, 0, 1] 2`!
  by_cases hL_nn : 0 ≤ ds.L_norm ![0, 0, 1] 2
  · have hSM : SigmaMinus = sp.U_low := by simp [SigmaMinus, hL_nn]
    rw [hSM]
    constructor
    · obtain ⟨w, hw, hre, him, q, hq, hed⟩ := thinSlab_edge_pushoff hp hε_pos hε_milli hN hC₂ hscale sp
        (by omega : 4 ≤ N) (by positivity) (by linarith only [hs_pos]) hR5_lt_R2
        (by positivity) (by linarith only [hs_pos]) hR5_lt_R4 hε_pos.le hε_milli
        ds.mg_norm hmg₂_norm g.injOn ds.disjoint_graphs (fun z hz => thinSlab_dist_sq_g_eq ds hz) htight₁
        hα_opp₁ sp.U_low_open (fun p hp' => sp.W_low_sub_D (sp.U_low_eq ▸ hp').1) hfr_Ul_sheets
        (sp.disj_U_low_E.mono_right subset_union_left) true
        (fun r' hr' θ hθ => sp.g_bot_in_U_low r' hr' θ (by simpa using hθ))
        (fun r' hr' θ hθ => by
          simp only [↓reduceIte] at hθ
          have hθ_full : θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)) := ⟨hθ.1, by nlinarith only [hθ.2, hN24, Real.pi_pos]⟩
          by_cases hgt3 : 3 * s < r'
          · exact fun hl => hU_disj_lh _ (hg_dist_gt3 r' hr' θ hθ_full hgt3) hl (sp.g_top_in_U_high r' hr' θ hθ)
          · push Not at hgt3
            refine hconn_not_mem (γ := fun t => g.Ψ ((Real.log t : ℂ) + (θ : ℂ) * I)) (a := r') (b := 4 * s)
              (by linarith only [hgt3, hs_pos]) sp.U_low_open ?_ ?_
              (fun hl => hU_disj_lh _ (hg_dist_gt3 (4 * s) ⟨by linarith only [hs_pos], h4s_lt5⟩ θ hθ_full (by linarith only [hs_pos]))
                hl (sp.g_top_in_U_high (4 * s) ⟨by linarith only [hs_pos], h4s_lt5⟩ θ hθ))
            · exact g.mg.continuous.comp
                (((Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith only [ht.1, hr'.1, hs_pos]))).add continuousOn_const))
                (fun t ht => hpolar_g (by linarith only [ht.1, hr'.1, hs_pos])
                  ((ht.2.trans_lt h4s_lt5).trans hR5_lt_R2) hθ_full.1 hθ_full.2)
            · intro t ht hfr
              have ht_mem : t ∈ Ioo (2 * s) (R_loc / (5 * C₂)) := ⟨hr'.1.trans_le ht.1, ht.2.trans_lt h4s_lt5⟩
              have ht_Uh : g.Ψ ((Real.log t : ℂ) + (θ : ℂ) * I) ∈ sp.U_high := sp.g_top_in_U_high t ht_mem θ hθ
              have ht_lt : dist (coordinateToEuclidean (Y (g.Ψ ((Real.log t : ℂ) + (θ : ℂ) * I)))) (coordinateToEuclidean (Y y)) < base.R_out :=
                mem_ball.mp (base.D_maps (sp.W_high_sub_D (sp.U_high_eq ▸ ht_Uh).1))
              have ht_dom := hpolar_g (by linarith only [ht_mem.1, hs_pos])
                (ht_mem.2.trans hR5_lt_R2) hθ_full.1 hθ_full.2
              rcases sp.frontier_U_low_in_D _ hfr ht_lt with (⟨ρ', hρ', hEq⟩ | ⟨ρ', hρ', hEq⟩) | hcl
              · have ht₁ : g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) :=
                  ⟨by nlinarith only [hN24, hN1, Real.pi_pos], by nlinarith only [hN1, Real.pi_pos]⟩
                have hρ'_dom := hpolar_g (θ := g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) (by linarith only [hρ'.1, hs_pos])
                  ((hρ'.2.trans_lt (base.rStar₁_spec _ ht₁).2.1).trans hR3_lt2) (by nlinarith only [hN24, hN1, Real.pi_pos]) (by nlinarith only [hN1, Real.pi_pos])
                have him := congrArg Complex.im (g.injOn hρ'_dom ht_dom hEq)
                simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one, add_zero, zero_add] at him
                nlinarith only [him, hθ.2, hN24, hN1, Real.pi_pos]
              · have ht₂ : ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ) ∈
                    Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) :=
                  ⟨by nlinarith only [hN21, Real.pi_pos], by nlinarith only [hN3, Real.pi_pos]⟩
                have hρ'_dom := hpolar₂ (θ := ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)) (by linarith only [hρ'.1, hs_pos])
                  ((hρ'.2.trans_lt (base.rStar₂_spec _ ht₂).2.1).trans (by linarith only [hs_pos]))
                  (by nlinarith only [hN21, Real.pi_pos]) (by nlinarith only [hN3, Real.pi_pos])
                exact disjoint_left.mp ds.disjoint_graphs ⟨_, ht_dom, rfl⟩ ⟨_, hρ'_dom, hEq⟩
              · exact (sp.U_high_eq ▸ ht_Uh).2 hcl)
        hρ_lo hρ_hi hη_pos
      refine ⟨w, hw, hre, ⟨?_, ?_, Or.inr (by simpa using him)⟩, q, hq, hed⟩
      · intro z hz hz' hpos; exact absurd hpos (not_lt_of_ge ((hsign_g z hz hz').1 hL_nn))
      · intro _ _ _ _; simpa using him
    · obtain ⟨w, hw, hre, him, q, hq, hed⟩ := thinSlab_edge_pushoff hp hε_pos hε_milli hN hC₂ hscale sp
        (by omega : 4 ≤ N - 2) (by positivity) (by linarith only [hs_pos]) hR5_lt_R4
        (by positivity) (by linarith only [hs_pos]) hR5_lt_R2 (by norm_num) le_rfl
        hmg₂_norm ds.mg_norm ds.injOn₂ ds.disjoint_graphs.symm
        (fun z hz => thinSlab_dist_sq_Ψ₂_eq ds (hreg₂_sub_ext z hz)) (fun z hz => htight.2 z (hreg₂_sub_ext z hz))
        hα_opp₂ sp.U_low_open (fun p hp' => sp.W_low_sub_D (sp.U_low_eq ▸ hp').1)
        (fun p hpfr hlt => by rcases hfr_Ul_sheets p hpfr hlt with (h1 | h2) | h3; exact Or.inl (Or.inr h1); exact Or.inl (Or.inl h2); exact Or.inr h3)
        (sp.disj_U_low_E.mono_right subset_union_right) true
        (fun r' hr' θ hθ => by
          have hN3_eq : N - 2 - 1 = N - 3 := by omega
          simp only [↓reduceIte, hN3_eq] at hθ
          exact sp.Ψ₂_bot_in_U_low r' hr' θ hθ)
        (fun r' hr' θ hθ => by
          simp only [↓reduceIte] at hθ
          have hθ_full : θ ∈ Ioo ds.α₂ (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ)) := ⟨hθ.1, by nlinarith only [hθ.2, hN22, Real.pi_pos]⟩
          by_cases hgt3 : 3 * s < r'
          · exact fun hl => hU_disj_lh _ (hΨ₂_dist_gt3 r' hr' θ hθ_full hgt3) hl (sp.Ψ₂_top_in_U_high r' hr' θ hθ)
          · push Not at hgt3
            refine hconn_not_mem (γ := fun t => ds.Ψ₂ ((Real.log t : ℂ) + (θ : ℂ) * I)) (a := r') (b := 4 * s)
              (by linarith only [hgt3, hs_pos]) sp.U_low_open ?_ ?_
              (fun hl => hU_disj_lh _ (hΨ₂_dist_gt3 (4 * s) ⟨by linarith only [hs_pos], h4s_lt5⟩ θ hθ_full (by linarith only [hs_pos]))
                hl (sp.Ψ₂_top_in_U_high (4 * s) ⟨by linarith only [hs_pos], h4s_lt5⟩ θ hθ))
            · exact hmg₂_norm.continuous.comp
                (((Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith only [ht.1, hr'.1, hs_pos]))).add continuousOn_const))
                (fun t ht => hpolar₂ (by linarith only [ht.1, hr'.1, hs_pos])
                  ((ht.2.trans_lt h4s_lt5).trans hR5_lt_R4) hθ_full.1 hθ_full.2)
            · intro t ht hfr
              have ht_mem : t ∈ Ioo (2 * s) (R_loc / (5 * C₂)) := ⟨hr'.1.trans_le ht.1, ht.2.trans_lt h4s_lt5⟩
              have ht_Uh : ds.Ψ₂ ((Real.log t : ℂ) + (θ : ℂ) * I) ∈ sp.U_high := sp.Ψ₂_top_in_U_high t ht_mem θ hθ
              have ht_lt : dist (coordinateToEuclidean (Y (ds.Ψ₂ ((Real.log t : ℂ) + (θ : ℂ) * I)))) (coordinateToEuclidean (Y y)) < base.R_out :=
                mem_ball.mp (base.D_maps (sp.W_high_sub_D (sp.U_high_eq ▸ ht_Uh).1))
              have ht_dom := hpolar₂ (by linarith only [ht_mem.1, hs_pos])
                (ht_mem.2.trans hR5_lt_R4) hθ_full.1 hθ_full.2
              rcases sp.frontier_U_low_in_D _ hfr ht_lt with (⟨ρ', hρ', hEq⟩ | ⟨ρ', hρ', hEq⟩) | hcl
              · have ht₁ : g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) :=
                  ⟨by nlinarith only [hN24, hN1, Real.pi_pos], by nlinarith only [hN1, Real.pi_pos]⟩
                have hρ'_dom := hpolar_g (θ := g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) (by linarith only [hρ'.1, hs_pos])
                  ((hρ'.2.trans_lt (base.rStar₁_spec _ ht₁).2.1).trans hR3_lt2) (by nlinarith only [hN24, hN1, Real.pi_pos]) (by nlinarith only [hN1, Real.pi_pos])
                exact disjoint_left.mp ds.disjoint_graphs ⟨_, hρ'_dom, hEq⟩ ⟨_, ht_dom, rfl⟩
              · have ht₂ : ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ) ∈
                    Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) :=
                  ⟨by nlinarith only [hN21, Real.pi_pos], by nlinarith only [hN3, Real.pi_pos]⟩
                have hρ'_dom := hpolar₂ (θ := ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)) (by linarith only [hρ'.1, hs_pos])
                  ((hρ'.2.trans_lt (base.rStar₂_spec _ ht₂).2.1).trans (by linarith only [hs_pos]))
                  (by nlinarith only [hN21, Real.pi_pos]) (by nlinarith only [hN3, Real.pi_pos])
                have him := congrArg Complex.im (ds.injOn₂ hρ'_dom ht_dom hEq)
                simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one, add_zero, zero_add] at him
                nlinarith only [him, hθ.2, hN21, Real.pi_pos]
              · exact (sp.U_high_eq ▸ ht_Uh).2 hcl)
        hρ_lo hρ_hi hη_pos
      refine ⟨w, hw, hre, ⟨?_, ?_, Or.inr (by simpa using him)⟩, q, by rwa [union_comm], hed⟩
      · intro z hz hz' hpos; exact absurd hpos (not_lt_of_ge ((hsign_u₂ z hz hz').1 hL_nn))
      · intro _ _ _ _; simpa using him
  · push Not at hL_nn
    have hSM : SigmaMinus = sp.U_high := by simp [SigmaMinus, not_le_of_gt hL_nn]
    rw [hSM]
    constructor
    · obtain ⟨w, hw, hre, him, q, hq, hed⟩ := thinSlab_edge_pushoff hp hε_pos hε_milli hN hC₂ hscale sp
        (by omega : 4 ≤ N) (by positivity) (by linarith only [hs_pos]) hR5_lt_R2
        (by positivity) (by linarith only [hs_pos]) hR5_lt_R4 hε_pos.le hε_milli
        ds.mg_norm hmg₂_norm g.injOn ds.disjoint_graphs (fun z hz => thinSlab_dist_sq_g_eq ds hz) htight₁
        hα_opp₁ sp.U_high_open (fun p hp' => sp.W_high_sub_D (sp.U_high_eq ▸ hp').1) hfr_Uh_sheets
        (sp.disj_U_high_E.mono_right subset_union_left) false
        (fun r' hr' θ hθ => sp.g_top_in_U_high r' hr' θ (by simpa using hθ))
        (fun r' hr' θ hθ => by
          simp only [Bool.false_eq_true, ↓reduceIte] at hθ
          have hθ_full : θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)) := ⟨by nlinarith only [hθ.1, hN24, hN1, Real.pi_pos], hθ.2⟩
          by_cases hgt3 : 3 * s < r'
          · exact fun hh => hU_disj_lh _ (hg_dist_gt3 r' hr' θ hθ_full hgt3) (sp.g_bot_in_U_low r' hr' θ hθ) hh
          · push Not at hgt3
            refine hconn_not_mem (γ := fun t => g.Ψ ((Real.log t : ℂ) + (θ : ℂ) * I)) (a := r') (b := 4 * s)
              (by linarith only [hgt3, hs_pos]) sp.U_high_open ?_ ?_
              (fun hh => hU_disj_lh _ (hg_dist_gt3 (4 * s) ⟨by linarith only [hs_pos], h4s_lt5⟩ θ hθ_full (by linarith only [hs_pos]))
                (sp.g_bot_in_U_low (4 * s) ⟨by linarith only [hs_pos], h4s_lt5⟩ θ hθ) hh)
            · exact g.mg.continuous.comp
                (((Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith only [ht.1, hr'.1, hs_pos]))).add continuousOn_const))
                (fun t ht => hpolar_g (by linarith only [ht.1, hr'.1, hs_pos])
                  ((ht.2.trans_lt h4s_lt5).trans hR5_lt_R2) hθ_full.1 hθ_full.2)
            · intro t ht hfr
              have ht_mem : t ∈ Ioo (2 * s) (R_loc / (5 * C₂)) := ⟨hr'.1.trans_le ht.1, ht.2.trans_lt h4s_lt5⟩
              have ht_Ul : g.Ψ ((Real.log t : ℂ) + (θ : ℂ) * I) ∈ sp.U_low := sp.g_bot_in_U_low t ht_mem θ hθ
              have ht_lt : dist (coordinateToEuclidean (Y (g.Ψ ((Real.log t : ℂ) + (θ : ℂ) * I)))) (coordinateToEuclidean (Y y)) < base.R_out :=
                mem_ball.mp (base.D_maps (sp.W_low_sub_D (sp.U_low_eq ▸ ht_Ul).1))
              have ht_dom := hpolar_g (by linarith only [ht_mem.1, hs_pos])
                (ht_mem.2.trans hR5_lt_R2) hθ_full.1 hθ_full.2
              rcases sp.frontier_U_high_in_D _ hfr ht_lt with (⟨ρ', hρ', hEq⟩ | ⟨ρ', hρ', hEq⟩) | hcl
              · have ht₁ : g.α + 2 * Real.pi ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) :=
                  ⟨by linarith only [Real.pi_pos], by nlinarith only [hN24, Real.pi_pos]⟩
                have hρ'_dom := hpolar_g (θ := g.α + 2 * Real.pi) (by linarith only [hρ'.1, hs_pos])
                  ((hρ'.2.trans_lt (base.rStar₁_spec _ ht₁).2.1).trans hR3_lt2) (by linarith only [Real.pi_pos]) (by nlinarith only [hN24, Real.pi_pos])
                have him := congrArg Complex.im (g.injOn hρ'_dom ht_dom hEq)
                simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one, add_zero, zero_add] at him
                nlinarith only [him, hθ.1, hN24, hN1, Real.pi_pos]
              · have ht₂ : ds.α₂ + 2 * Real.pi ∈
                    Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) :=
                  ⟨by linarith only [Real.pi_pos], by nlinarith only [hN22, Real.pi_pos]⟩
                have hρ'_dom := hpolar₂ (θ := ds.α₂ + 2 * Real.pi) (by linarith only [hρ'.1, hs_pos])
                  ((hρ'.2.trans_lt (base.rStar₂_spec _ ht₂).2.1).trans (by linarith only [hs_pos]))
                  (by linarith only [Real.pi_pos]) (by nlinarith only [hN22, Real.pi_pos])
                exact disjoint_left.mp ds.disjoint_graphs ⟨_, ht_dom, rfl⟩ ⟨_, hρ'_dom, hEq⟩
              · exact (sp.U_low_eq ▸ ht_Ul).2 hcl)
        hρ_lo hρ_hi hη_pos
      refine ⟨w, hw, hre, ⟨?_, ?_, Or.inl (by simpa using him)⟩, q, hq, hed⟩
      · intro _ _ _ _; simpa using him
      · intro z hz hz' hneg; exact absurd hneg (not_lt_of_gt ((hsign_g z hz hz').2 hL_nn))
    · obtain ⟨w, hw, hre, him, q, hq, hed⟩ := thinSlab_edge_pushoff hp hε_pos hε_milli hN hC₂ hscale sp
        (by omega : 4 ≤ N - 2) (by positivity) (by linarith only [hs_pos]) hR5_lt_R4
        (by positivity) (by linarith only [hs_pos]) hR5_lt_R2 (by norm_num) le_rfl
        hmg₂_norm ds.mg_norm ds.injOn₂ ds.disjoint_graphs.symm
        (fun z hz => thinSlab_dist_sq_Ψ₂_eq ds (hreg₂_sub_ext z hz)) (fun z hz => htight.2 z (hreg₂_sub_ext z hz))
        hα_opp₂ sp.U_high_open (fun p hp' => sp.W_high_sub_D (sp.U_high_eq ▸ hp').1)
        (fun p hpfr hlt => by rcases hfr_Uh_sheets p hpfr hlt with (h1 | h2) | h3; exact Or.inl (Or.inr h1); exact Or.inl (Or.inl h2); exact Or.inr h3)
        (sp.disj_U_high_E.mono_right subset_union_right) false
        (fun r' hr' θ hθ => sp.Ψ₂_top_in_U_high r' hr' θ (by simpa using hθ))
        (fun r' hr' θ hθ => by
          have hN3_eq : N - 2 - 1 = N - 3 := by omega
          simp only [Bool.false_eq_true, ↓reduceIte, hN3_eq] at hθ
          have hθ_full : θ ∈ Ioo ds.α₂ (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ)) := ⟨by nlinarith only [hθ.1, hN21, Real.pi_pos], hθ.2⟩
          by_cases hgt3 : 3 * s < r'
          · exact fun hh => hU_disj_lh _ (hΨ₂_dist_gt3 r' hr' θ hθ_full hgt3) (sp.Ψ₂_bot_in_U_low r' hr' θ hθ) hh
          · push Not at hgt3
            refine hconn_not_mem (γ := fun t => ds.Ψ₂ ((Real.log t : ℂ) + (θ : ℂ) * I)) (a := r') (b := 4 * s)
              (by linarith only [hgt3, hs_pos]) sp.U_high_open ?_ ?_
              (fun hh => hU_disj_lh _ (hΨ₂_dist_gt3 (4 * s) ⟨by linarith only [hs_pos], h4s_lt5⟩ θ hθ_full (by linarith only [hs_pos]))
                (sp.Ψ₂_bot_in_U_low (4 * s) ⟨by linarith only [hs_pos], h4s_lt5⟩ θ hθ) hh)
            · exact hmg₂_norm.continuous.comp
                (((Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith only [ht.1, hr'.1, hs_pos]))).add continuousOn_const))
                (fun t ht => hpolar₂ (by linarith only [ht.1, hr'.1, hs_pos])
                  ((ht.2.trans_lt h4s_lt5).trans hR5_lt_R4) hθ_full.1 hθ_full.2)
            · intro t ht hfr
              have ht_mem : t ∈ Ioo (2 * s) (R_loc / (5 * C₂)) := ⟨hr'.1.trans_le ht.1, ht.2.trans_lt h4s_lt5⟩
              have ht_Ul : ds.Ψ₂ ((Real.log t : ℂ) + (θ : ℂ) * I) ∈ sp.U_low := sp.Ψ₂_bot_in_U_low t ht_mem θ hθ
              have ht_lt : dist (coordinateToEuclidean (Y (ds.Ψ₂ ((Real.log t : ℂ) + (θ : ℂ) * I)))) (coordinateToEuclidean (Y y)) < base.R_out :=
                mem_ball.mp (base.D_maps (sp.W_low_sub_D (sp.U_low_eq ▸ ht_Ul).1))
              have ht_dom := hpolar₂ (by linarith only [ht_mem.1, hs_pos])
                (ht_mem.2.trans hR5_lt_R4) hθ_full.1 hθ_full.2
              rcases sp.frontier_U_high_in_D _ hfr ht_lt with (⟨ρ', hρ', hEq⟩ | ⟨ρ', hρ', hEq⟩) | hcl
              · have ht₁ : g.α + 2 * Real.pi ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) :=
                  ⟨by linarith only [Real.pi_pos], by nlinarith only [hN24, Real.pi_pos]⟩
                have hρ'_dom := hpolar_g (θ := g.α + 2 * Real.pi) (by linarith only [hρ'.1, hs_pos])
                  ((hρ'.2.trans_lt (base.rStar₁_spec _ ht₁).2.1).trans hR3_lt2) (by linarith only [Real.pi_pos]) (by nlinarith only [hN24, Real.pi_pos])
                exact disjoint_left.mp ds.disjoint_graphs ⟨_, hρ'_dom, hEq⟩ ⟨_, ht_dom, rfl⟩
              · have ht₂ : ds.α₂ + 2 * Real.pi ∈
                    Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) :=
                  ⟨by linarith only [Real.pi_pos], by nlinarith only [hN22, Real.pi_pos]⟩
                have hρ'_dom := hpolar₂ (θ := ds.α₂ + 2 * Real.pi) (by linarith only [hρ'.1, hs_pos])
                  ((hρ'.2.trans_lt (base.rStar₂_spec _ ht₂).2.1).trans (by linarith only [hs_pos]))
                  (by linarith only [Real.pi_pos]) (by nlinarith only [hN22, Real.pi_pos])
                have him := congrArg Complex.im (ds.injOn₂ hρ'_dom ht_dom hEq)
                simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one, add_zero, zero_add] at him
                nlinarith only [him, hθ.1, hN21, Real.pi_pos]
              · exact (sp.U_low_eq ▸ ht_Ul).2 hcl)
        hρ_lo hρ_hi hη_pos
      refine ⟨w, hw, hre, ⟨?_, ?_, Or.inl (by simpa using him)⟩, q, by rwa [union_comm], hed⟩
      · intro _ _ _ _; simpa using him
      · intro z hz hz' hneg; exact absurd hneg (not_lt_of_gt ((hsign_u₂ z hz hz').2 hL_nn))

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_bottom_seam_in_SigmaMinus
