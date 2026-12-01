import TwoAxisHelicoid.ThinSlabPropII13DiskBase
import TwoAxisHelicoid.ThinSlabPropII13DiskCore

/-!
# Thin-slab CM IV Prop II.1.3 disk split: buffer-turn containment

Proves `thinSlab_disk_split_buf_in`: the outer buffer turns of `g.Ψ` and `ds.Ψ₂` lie in `U_low`
and `U_high`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

private lemma mem_almostFlatLogRegion_polar (r₁ r₂ a : ℝ) (K : ℕ) {ρ θ : ℝ}
    (hr₁ : 0 < r₁) (h1 : r₁ < ρ) (h2 : ρ < r₂)
    (h3 : a < θ) (h4 : θ < a + 2 * Real.pi * (K : ℝ)) :
    (Real.log ρ : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion r₁ r₂ a K := by
  have hρp : 0 < ρ := hr₁.trans h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero] using Real.log_lt_log hr₁ h1
  · simpa only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero] using Real.log_lt_log hρp h2
  · simpa only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add] using h3
  · simpa only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add] using h4

private lemma not_mem_closure_Core_of_dist_gt
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s : ℝ} {q : M}
    (hgt : 2 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y))) :
    q ∉ closure (thinSlabExtrinsicBallComponent Y V y (2 * s)) := by
  intro hcl
  have hsub : closure (thinSlabExtrinsicBallComponent Y V y (2 * s)) ⊆
      {p : M | dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y)) ≤ 2 * s} :=
    closure_minimal (fun p hp => (mem_ball.mp (connectedComponentIn_subset _ _ hp).2).le)
      (isClosed_le ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const) continuous_const)
  have hle : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ≤ 2 * s := hsub hcl
  linarith only [hle, hgt]

private lemma clopen_subset_of_disjoint_frontier
    {M : Type} [TopologicalSpace M] {U S : Set M}
    (hUo : IsOpen U) (hSp : IsPreconnected S)
    (hne : (S ∩ U).Nonempty) (hdisj : Disjoint S (frontier U)) : S ⊆ U := by
  have hsub : S ⊆ U ∪ (closure U)ᶜ := fun q hq => by
    by_cases hqU : q ∈ U
    · exact Or.inl hqU
    · right; intro hcl; exact disjoint_left.mp hdisj hq ⟨hcl, by rwa [hUo.interior_eq]⟩
  exact hSp.subset_left_of_subset_union hUo isClosed_closure.isOpen_compl
    (disjoint_compl_right_iff_subset.mpr subset_closure) hsub hne

private lemma g_dist_bounds_buf
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000)
    (hC₂ : 8 ≤ C₂) (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {ds : ThinSlabDoubleSpiralData d g}
    (base : ThinSlabDiskBaseData d g ds)
    {ρ θ : ℝ} (hρ : ρ ∈ Ioo (2 * s) (R_loc / (5 * C₂)))
    (hθ : θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ))) :
    2 * s < dist (coordinateToEuclidean (Y (g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I)))) (coordinateToEuclidean (Y y)) ∧
    dist (coordinateToEuclidean (Y (g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I)))) (coordinateToEuclidean (Y y)) < base.R_out := by
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hR_pos : 0 < R_loc := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)).mp hs_out; nlinarith only [h, hs_pos, hC₂_pos]
  have hR5_lt_out : R_loc / (5 * C₂) + 4 * s < base.R_out := by
    have h1 : R_loc / (4 * C₂) - R_loc / (5 * C₂) = (1 / 20 : ℝ) * (R_loc / C₂) := by ring
    have h2 : 200 * s < R_loc / C₂ := by
      have hhalf : R_loc / (2 * C₂) = (1 / 2 : ℝ) * (R_loc / C₂) := by ring
      linarith only [hs_out, hhalf]
    linarith only [base.R_out_mem.1, h1, h2, hs_pos]
  have hρp : 0 < ρ := by linarith only [hρ.1, hs_pos]
  have hρ_lt2 : ρ < R_loc / (2 * C₂) := hρ.2.trans (by
    have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
    linarith only [hpos, show R_loc / (5 * C₂) = (1 / 5 : ℝ) * (R_loc / C₂) by ring,
      show R_loc / (2 * C₂) = (1 / 2 : ℝ) * (R_loc / C₂) by ring])
  have hdom := mem_almostFlatLogRegion_polar (s / 4) (R_loc / (2 * C₂)) g.α N
    (by positivity) (by linarith only [hρ.1, hs_pos]) hρ_lt2 hθ.1 hθ.2
  have hsq := thinSlab_dist_sq_g_eq ds hdom
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, Real.exp_log hρp] at hsq
  have htight := thinSlab_doubleSpiral_tight_height hp hε_pos hε_milli hN hC₂ hscale ds
  have hu := htight.1 ρ ⟨by linarith only [hρ.1, hs_pos], hρ_lt2⟩ θ hθ
  have habs : |ρ - s| ≤ ρ := abs_le.mpr ⟨by linarith only [hρ.1, hs_pos], by linarith only [hρ.1, hs_pos]⟩
  have hu_le : |ds.u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I)| ≤ 2 * s + (1 / 1000 : ℝ) * ρ := by linarith only [hu, habs, hs_pos]
  set dist_q := dist (coordinateToEuclidean (Y (g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I)))) (coordinateToEuclidean (Y y))
  have h2 : (2 * s) ^ 2 < dist_q ^ 2 := by
    nlinarith only [hsq, hρ.1, sq_nonneg (ds.u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I)), hs_pos]
  have hlt : dist_q ^ 2 < base.R_out ^ 2 := by
    have hu2 : ds.u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I) ^ 2 ≤ (2 * s + (1 / 1000 : ℝ) * ρ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu_le 2
    have hsum : ρ + (2 * s + (1 / 1000 : ℝ) * ρ) < base.R_out := by
      have h1 : R_loc / (4 * C₂) - (1001 / 1000 : ℝ) * (R_loc / (5 * C₂)) = (249 / 5000 : ℝ) * (R_loc / C₂) := by ring
      have h2 : 200 * s < R_loc / C₂ := by
        have hhalf : R_loc / (2 * C₂) = (1 / 2 : ℝ) * (R_loc / C₂) := by ring
        linarith only [hs_out, hhalf]
      linarith only [base.R_out_mem.1, h1, h2, hρ.2, hs_pos]
    nlinarith only [hsq, hu2, hsum, hρp, hs_pos]
  have hnn : 0 ≤ dist_q := dist_nonneg
  exact ⟨by nlinarith only [h2, hnn, hs_pos], by nlinarith only [hlt, hnn, hs_pos, hR5_lt_out, hρ.1, hρ.2]⟩

private lemma Ψ₂_dist_bounds_buf
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000)
    (hC₂ : 8 ≤ C₂) (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {ds : ThinSlabDoubleSpiralData d g}
    (base : ThinSlabDiskBaseData d g ds)
    {ρ θ : ℝ} (hρ : ρ ∈ Ioo (2 * s) (R_loc / (5 * C₂)))
    (hθ : θ ∈ Ioo ds.α₂ (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ))) :
    2 * s < dist (coordinateToEuclidean (Y (ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I)))) (coordinateToEuclidean (Y y)) ∧
    dist (coordinateToEuclidean (Y (ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I)))) (coordinateToEuclidean (Y y)) < base.R_out := by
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
  have hR5_lt_out : R_loc / (5 * C₂) + 4 * s < base.R_out := by
    have h1 : R_loc / (4 * C₂) - R_loc / (5 * C₂) = (1 / 20 : ℝ) * (R_loc / C₂) := by ring
    have h2 : 200 * s < R_loc / C₂ := by
      have hhalf : R_loc / (2 * C₂) = (1 / 2 : ℝ) * (R_loc / C₂) := by ring
      linarith only [hs_out, hhalf]
    linarith only [base.R_out_mem.1, h1, h2, hs_pos]
  have hN2 : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 1)
  have hρp : 0 < ρ := by linarith only [hρ.1, hs_pos]
  have hρ_lt4 : ρ < R_loc / (4 * C₂) := hρ.2.trans (by
    have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
    linarith only [hpos, show R_loc / (5 * C₂) = (1 / 5 : ℝ) * (R_loc / C₂) by ring,
      show R_loc / (4 * C₂) = (1 / 4 : ℝ) * (R_loc / C₂) by ring])
  have hdom := mem_almostFlatLogRegion_polar (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2)
    (by positivity) (by linarith only [hρ.1, hs_pos]) hρ_lt4 hθ.1 hθ.2
  have hext : (Real.log ρ : ℂ) + (θ : ℂ) * I ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N := by
    have h1 : R_loc / (4 * C₂) < (7 / 24 : ℝ) * R_loc / C₂ := by
      have hpos : 0 < R_loc / (4 * C₂) := by linarith only [hs_out4, hs_pos]
      linarith only [hpos, show (7 / 24 : ℝ) * R_loc / C₂ = (7 / 6 : ℝ) * (R_loc / (4 * C₂)) by ring]
    exact ⟨(Real.log_lt_log (by positivity) (by linarith only [hs_pos])).trans hdom.1,
           hdom.2.1.trans (Real.log_lt_log (by linarith only [hs_out4, hs_pos]) h1),
           by rw [ds.α₂_eq] at hdom; linarith only [hdom.2.2.1, Real.pi_pos],
           by rw [ds.α₂_eq] at hdom; nlinarith only [hdom.2.2.2, hN2, Real.pi_pos]⟩
  have hsq := thinSlab_dist_sq_Ψ₂_eq ds hext
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, Real.exp_log hρp] at hsq
  have htight := thinSlab_doubleSpiral_tight_height hp hε_pos hε_milli hN hC₂ hscale ds
  have hu := htight.2 _ hext
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, Real.exp_log hρp] at hu
  have habs : |ρ - s| ≤ ρ := abs_le.mpr ⟨by linarith only [hρ.1, hs_pos], by linarith only [hρ.1, hs_pos]⟩
  have hu_le : |ds.u₂_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I)| ≤ 2 * s + (1 / 1000 : ℝ) * ρ := by linarith only [hu, habs, hs_pos]
  set dist_q := dist (coordinateToEuclidean (Y (ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I)))) (coordinateToEuclidean (Y y))
  have h2 : (2 * s) ^ 2 < dist_q ^ 2 := by
    nlinarith only [hsq, hρ.1, sq_nonneg (ds.u₂_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I)), hs_pos]
  have hlt : dist_q ^ 2 < base.R_out ^ 2 := by
    have hu2 : ds.u₂_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I) ^ 2 ≤ (2 * s + (1 / 1000 : ℝ) * ρ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu_le 2
    have hsum : ρ + (2 * s + (1 / 1000 : ℝ) * ρ) < base.R_out := by
      have h1 : R_loc / (4 * C₂) - (1001 / 1000 : ℝ) * (R_loc / (5 * C₂)) = (249 / 5000 : ℝ) * (R_loc / C₂) := by ring
      have h2 : 200 * s < R_loc / C₂ := by
        have hhalf : R_loc / (2 * C₂) = (1 / 2 : ℝ) * (R_loc / C₂) := by ring
        linarith only [hs_out, hhalf]
      linarith only [base.R_out_mem.1, h1, h2, hρ.2, hs_pos]
    nlinarith only [hsq, hu2, hsum, hρp, hs_pos]
  have hnn : 0 ≤ dist_q := dist_nonneg
  exact ⟨by nlinarith only [h2, hnn, hs_pos], by nlinarith only [hlt, hnn, hs_pos, hR5_lt_out, hρ.1, hρ.2]⟩

private lemma buf_arc_g_in_U
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000)
    (hC₂ : 8 ≤ C₂) (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {ds : ThinSlabDoubleSpiralData d g}
    (base : ThinSlabDiskBaseData d g ds)
    {U : Set M} (hU_open : IsOpen U) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi))
    (ht₂ : t₂ ∈ Ioo (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2))
    (hfr_U : ∀ q ∈ frontier U, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < base.R_out →
      q ∈ (fun ρ => g.Ψ ((Real.log ρ : ℂ) + (t₁ : ℂ) * I)) '' Icc ((4 / 5 : ℝ) * s) (base.rStar₁ t₁) ∪
          (fun ρ => ds.Ψ₂ ((Real.log ρ : ℂ) + (t₂ : ℂ) * I)) '' Icc ((4 / 5 : ℝ) * s) (base.rStar₂ t₂) ∪
          closure (thinSlabExtrinsicBallComponent Y V y (2 * s)))
    {ρ θ₀ θ : ℝ} (hρ : ρ ∈ Ioo (2 * s) (R_loc / (5 * C₂)))
    (hθ₀ : θ₀ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)))
    (hθ : θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)))
    (h0_U : g.Ψ ((Real.log ρ : ℂ) + (θ₀ : ℂ) * I) ∈ U)
    (havoid : ∀ φ ∈ Icc (min θ₀ θ) (max θ₀ θ), φ ≠ t₁) :
    g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ U := by
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hR_pos : 0 < R_loc := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)).mp hs_out; nlinarith only [h, hs_pos, hC₂_pos]
  have hR3_lt2 : R_loc / (3 * C₂) < R_loc / (2 * C₂) := by
    have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
    linarith only [hpos, show R_loc / (3 * C₂) = (1 / 3 : ℝ) * (R_loc / C₂) by ring,
      show R_loc / (2 * C₂) = (1 / 2 : ℝ) * (R_loc / C₂) by ring]
  have hρ_lt2 : ρ < R_loc / (2 * C₂) := hρ.2.trans (by
    have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
    linarith only [hpos, show R_loc / (5 * C₂) = (1 / 5 : ℝ) * (R_loc / C₂) by ring,
      show R_loc / (2 * C₂) = (1 / 2 : ℝ) * (R_loc / C₂) by ring])
  let arc : ℝ → M := fun φ => g.Ψ ((Real.log ρ : ℂ) + (φ : ℂ) * I)
  have hφ_in_of : ∀ φ ∈ Icc (min θ₀ θ) (max θ₀ θ), φ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)) := fun φ hφ =>
    ⟨(lt_min hθ₀.1 hθ.1).trans_le hφ.1, hφ.2.trans_lt (max_lt hθ₀.2 hθ.2)⟩
  have harc_cont : ContinuousOn arc (Icc (min θ₀ θ) (max θ₀ θ)) :=
    ds.mg_norm.continuous.comp
      (fun φ _ => (continuousAt_const.add ((Complex.continuous_ofReal.continuousAt).mul continuousAt_const)).continuousWithinAt)
      (fun φ hφ => mem_almostFlatLogRegion_polar (s / 4) (R_loc / (2 * C₂)) g.α N
        (by positivity) (by linarith only [hρ.1, hs_pos]) hρ_lt2 (hφ_in_of φ hφ).1 (hφ_in_of φ hφ).2)
  have harc_disj : Disjoint (arc '' Icc (min θ₀ θ) (max θ₀ θ)) (frontier U) := by
    rw [disjoint_left]; rintro _ ⟨φ, hφ, rfl⟩ hfr
    have hφ_in := hφ_in_of φ hφ
    have hd := g_dist_bounds_buf hp hN hε_pos hε_milli hC₂ hscale base hρ hφ_in
    rcases hfr_U _ hfr hd.2 with (⟨r', hr', hEq⟩ | ⟨r', hr', hEq⟩) | hcl
    · have him := congrArg Complex.im (g.injOn
        (mem_almostFlatLogRegion_polar (s / 4) (R_loc / (2 * C₂)) g.α N (by positivity) (by linarith only [hr'.1, hs_pos])
          (hr'.2.trans_lt ((base.rStar₁_spec t₁ (Ioo_subset_Icc_self ht₁)).2.1.trans hR3_lt2))
          (by linarith only [ht₁.1, Real.pi_pos]) (by linarith only [ht₁.2, Real.pi_pos]))
        (mem_almostFlatLogRegion_polar (s / 4) (R_loc / (2 * C₂)) g.α N (by positivity)
          (by linarith only [hρ.1, hs_pos]) hρ_lt2 hφ_in.1 hφ_in.2) hEq)
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add] at him
      exact havoid φ hφ him.symm
    · exact disjoint_left.mp ds.disjoint_graphs
        ⟨_, mem_almostFlatLogRegion_polar (s / 4) (R_loc / (2 * C₂)) g.α N (by positivity)
          (by linarith only [hρ.1, hs_pos]) hρ_lt2 hφ_in.1 hφ_in.2, rfl⟩
        ⟨_, mem_almostFlatLogRegion_polar (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) (by positivity)
          (by linarith only [hr'.1, hs_pos])
          (hr'.2.trans_lt ((base.rStar₂_spec t₂ (Ioo_subset_Icc_self ht₂)).2.1.trans (by linarith only [hs_pos])))
          (by linarith only [ht₂.1, Real.pi_pos]) (by linarith only [ht₂.2, Real.pi_pos]), hEq⟩
    · exact not_mem_closure_Core_of_dist_gt d hd.1 hcl
  exact clopen_subset_of_disjoint_frontier hU_open (isPreconnected_Icc.image arc harc_cont)
    ⟨arc θ₀, ⟨θ₀, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩, h0_U⟩ harc_disj
    ⟨θ, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩

private lemma buf_arc_Ψ₂_in_U
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000)
    (hC₂ : 8 ≤ C₂) (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {ds : ThinSlabDoubleSpiralData d g}
    (base : ThinSlabDiskBaseData d g ds)
    {U : Set M} (hU_open : IsOpen U) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi))
    (ht₂ : t₂ ∈ Ioo (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2))
    (hfr_U : ∀ q ∈ frontier U, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < base.R_out →
      q ∈ (fun ρ => g.Ψ ((Real.log ρ : ℂ) + (t₁ : ℂ) * I)) '' Icc ((4 / 5 : ℝ) * s) (base.rStar₁ t₁) ∪
          (fun ρ => ds.Ψ₂ ((Real.log ρ : ℂ) + (t₂ : ℂ) * I)) '' Icc ((4 / 5 : ℝ) * s) (base.rStar₂ t₂) ∪
          closure (thinSlabExtrinsicBallComponent Y V y (2 * s)))
    {ρ θ₀ θ : ℝ} (hρ : ρ ∈ Ioo (2 * s) (R_loc / (5 * C₂)))
    (hθ₀ : θ₀ ∈ Ioo ds.α₂ (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ)))
    (hθ : θ ∈ Ioo ds.α₂ (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ)))
    (h0_U : ds.Ψ₂ ((Real.log ρ : ℂ) + (θ₀ : ℂ) * I) ∈ U)
    (havoid : ∀ φ ∈ Icc (min θ₀ θ) (max θ₀ θ), φ ≠ t₂) :
    ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ U := by
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hR_pos : 0 < R_loc := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)).mp hs_out; nlinarith only [h, hs_pos, hC₂_pos]
  have hR3_lt2 : R_loc / (3 * C₂) < R_loc / (2 * C₂) := by
    have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
    linarith only [hpos, show R_loc / (3 * C₂) = (1 / 3 : ℝ) * (R_loc / C₂) by ring,
      show R_loc / (2 * C₂) = (1 / 2 : ℝ) * (R_loc / C₂) by ring]
  have hρ_lt4 : ρ < R_loc / (4 * C₂) := hρ.2.trans (by
    have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
    linarith only [hpos, show R_loc / (5 * C₂) = (1 / 5 : ℝ) * (R_loc / C₂) by ring,
      show R_loc / (4 * C₂) = (1 / 4 : ℝ) * (R_loc / C₂) by ring])
  let arc : ℝ → M := fun φ => ds.Ψ₂ ((Real.log ρ : ℂ) + (φ : ℂ) * I)
  have hφ_in_of : ∀ φ ∈ Icc (min θ₀ θ) (max θ₀ θ), φ ∈ Ioo ds.α₂ (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ)) := fun φ hφ =>
    ⟨(lt_min hθ₀.1 hθ.1).trans_le hφ.1, hφ.2.trans_lt (max_lt hθ₀.2 hθ.2)⟩
  have harc_cont : ContinuousOn arc (Icc (min θ₀ θ) (max θ₀ θ)) :=
    ds.mg₂.continuous.comp
      (fun φ _ => (continuousAt_const.add ((Complex.continuous_ofReal.continuousAt).mul continuousAt_const)).continuousWithinAt)
      (fun φ hφ => mem_almostFlatLogRegion_polar (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2)
        (by positivity) (by linarith only [hρ.1, hs_pos]) hρ_lt4 (hφ_in_of φ hφ).1 (hφ_in_of φ hφ).2)
  have harc_disj : Disjoint (arc '' Icc (min θ₀ θ) (max θ₀ θ)) (frontier U) := by
    rw [disjoint_left]; rintro _ ⟨φ, hφ, rfl⟩ hfr
    have hφ_in := hφ_in_of φ hφ
    have hd := Ψ₂_dist_bounds_buf hp hN hε_pos hε_milli hC₂ hscale base hρ hφ_in
    rcases hfr_U _ hfr hd.2 with (⟨r', hr', hEq⟩ | ⟨r', hr', hEq⟩) | hcl
    · exact disjoint_left.mp ds.disjoint_graphs
        ⟨_, mem_almostFlatLogRegion_polar (s / 4) (R_loc / (2 * C₂)) g.α N (by positivity)
          (by linarith only [hr'.1, hs_pos])
          (hr'.2.trans_lt ((base.rStar₁_spec t₁ (Ioo_subset_Icc_self ht₁)).2.1.trans hR3_lt2))
          (by linarith only [ht₁.1, Real.pi_pos]) (by linarith only [ht₁.2, Real.pi_pos]), hEq⟩
        ⟨_, mem_almostFlatLogRegion_polar (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) (by positivity)
          (by linarith only [hρ.1, hs_pos]) hρ_lt4 hφ_in.1 hφ_in.2, rfl⟩
    · have him := congrArg Complex.im (ds.injOn₂
        (mem_almostFlatLogRegion_polar (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) (by positivity)
          (by linarith only [hr'.1, hs_pos])
          (hr'.2.trans_lt ((base.rStar₂_spec t₂ (Ioo_subset_Icc_self ht₂)).2.1.trans (by linarith only [hs_pos])))
          (by linarith only [ht₂.1, Real.pi_pos]) (by linarith only [ht₂.2, Real.pi_pos]))
        (mem_almostFlatLogRegion_polar (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) (by positivity)
          (by linarith only [hρ.1, hs_pos]) hρ_lt4 hφ_in.1 hφ_in.2) hEq)
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add] at him
      exact havoid φ hφ him.symm
    · exact not_mem_closure_Core_of_dist_gt d hd.1 hcl
  exact clopen_subset_of_disjoint_frontier hU_open (isPreconnected_Icc.image arc harc_cont)
    ⟨arc θ₀, ⟨θ₀, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩, h0_U⟩ harc_disj
    ⟨θ, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩

/-- Buffer-turn containment of `g.Ψ` and `ds.Ψ₂` in `U_low` and `U_high`. -/
theorem thinSlab_disk_split_buf_in
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000)
    (hC₂ : 8 ≤ C₂) (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {ds : ThinSlabDoubleSpiralData d g}
    (base : ThinSlabDiskBaseData d g ds)
    {W_low W_high : Set M}
    (hWl_open : IsOpen W_low) (hWh_open : IsOpen W_high)
    (hside_l_g : ∀ θ ∈ Ioc (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi),
      ∀ ρ ∈ Ico ((4 / 5 : ℝ) * s) (base.rStar₁ θ),
        g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∉ thinSlabExtrinsicBallComponent Y V y (2 * s) →
        g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ W_low)
    (hside_l_2 : ∀ θ ∈ Ioc (ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2),
      ∀ ρ ∈ Ico ((4 / 5 : ℝ) * s) (base.rStar₂ θ),
        ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∉ thinSlabExtrinsicBallComponent Y V y (2 * s) →
        ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ W_low)
    (hside_h_g : ∀ θ ∈ Ico (g.α + Real.pi) (g.α + 2 * Real.pi),
      ∀ ρ ∈ Ico ((4 / 5 : ℝ) * s) (base.rStar₁ θ),
        g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∉ thinSlabExtrinsicBallComponent Y V y (2 * s) →
        g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ W_high)
    (hside_h_2 : ∀ θ ∈ Ico (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi),
      ∀ ρ ∈ Ico ((4 / 5 : ℝ) * s) (base.rStar₂ θ),
        ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∉ thinSlabExtrinsicBallComponent Y V y (2 * s) →
        ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ W_high)
    (hfr_Ul_D : ∀ q ∈ frontier (W_low \ closure (thinSlabExtrinsicBallComponent Y V y (2 * s))),
      dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < base.R_out →
      q ∈ (fun ρ => g.Ψ ((Real.log ρ : ℂ) + ((g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) : ℝ) : ℂ) * I)) ''
            Icc ((4 / 5 : ℝ) * s) (base.rStar₁ (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ))) ∪
          (fun ρ => ds.Ψ₂ ((Real.log ρ : ℂ) + ((ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ) : ℝ) : ℂ) * I)) ''
            Icc ((4 / 5 : ℝ) * s) (base.rStar₂ (ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ))) ∪
          closure (thinSlabExtrinsicBallComponent Y V y (2 * s)))
    (hfr_Uh_D : ∀ q ∈ frontier (W_high \ closure (thinSlabExtrinsicBallComponent Y V y (2 * s))),
      dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < base.R_out →
      q ∈ (fun ρ => g.Ψ ((Real.log ρ : ℂ) + ((g.α + 2 * Real.pi : ℝ) : ℂ) * I)) ''
            Icc ((4 / 5 : ℝ) * s) (base.rStar₁ (g.α + 2 * Real.pi)) ∪
          (fun ρ => ds.Ψ₂ ((Real.log ρ : ℂ) + ((ds.α₂ + 2 * Real.pi : ℝ) : ℂ) * I)) ''
            Icc ((4 / 5 : ℝ) * s) (base.rStar₂ (ds.α₂ + 2 * Real.pi)) ∪
          closure (thinSlabExtrinsicBallComponent Y V y (2 * s))) :
    let Core := thinSlabExtrinsicBallComponent Y V y (2 * s)
    let U_low := W_low \ closure Core
    let U_high := W_high \ closure Core
    (∀ ρ ∈ Ioo (2 * s) (R_loc / (5 * C₂)),
      ∀ θ ∈ Ioo (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) (g.α + 2 * Real.pi * (N : ℝ)),
        g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ U_low) ∧
    (∀ ρ ∈ Ioo (2 * s) (R_loc / (5 * C₂)),
      ∀ θ ∈ Ioo (ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ)),
        ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ U_low) ∧
    (∀ ρ ∈ Ioo (2 * s) (R_loc / (5 * C₂)),
      ∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi),
        g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ U_high) ∧
    (∀ ρ ∈ Ioo (2 * s) (R_loc / (5 * C₂)),
      ∀ θ ∈ Ioo ds.α₂ (ds.α₂ + 2 * Real.pi),
        ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I) ∈ U_high) := by
  intro Core U_low U_high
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
  have hR5_lt_out : R_loc / (5 * C₂) + 4 * s < base.R_out := by
    have h1 : R_loc / (4 * C₂) - R_loc / (5 * C₂) = (1 / 20 : ℝ) * (R_loc / C₂) := by ring
    have h2 : 200 * s < R_loc / C₂ := by
      have hhalf : R_loc / (2 * C₂) = (1 / 2 : ℝ) * (R_loc / C₂) := by ring
      linarith only [hs_out, hhalf]
    linarith only [base.R_out_mem.1, h1, h2, hs_pos]
  have hN24 : (24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
  have hN2 : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 1)
  have hN3 : ((N - 3 : ℕ) : ℝ) + 1 = ((N - 2 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 2)
  have hN22 : (22 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (show 22 ≤ N - 2 by omega)
  have hN21 : (21 : ℝ) ≤ ((N - 3 : ℕ) : ℝ) := by exact_mod_cast (show 21 ≤ N - 3 by omega)
  set t₁_low := g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)
  set t₂_low := ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)
  set t₁_high := g.α + 2 * Real.pi
  set t₂_high := ds.α₂ + 2 * Real.pi
  have ht₁_low : t₁_low ∈ Ioo (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) :=
    ⟨by dsimp [t₁_low]; nlinarith only [hN24, hN1, Real.pi_pos], by dsimp [t₁_low]; nlinarith only [hN1, Real.pi_pos]⟩
  have ht₂_low : t₂_low ∈ Ioo (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) :=
    ⟨by dsimp [t₂_low]; nlinarith only [hN21, Real.pi_pos], by dsimp [t₂_low]; nlinarith only [hN3, Real.pi_pos]⟩
  have ht₁_high : t₁_high ∈ Ioo (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) :=
    ⟨by dsimp [t₁_high]; linarith only [Real.pi_pos], by dsimp [t₁_high]; nlinarith only [hN24, Real.pi_pos]⟩
  have ht₂_high : t₂_high ∈ Ioo (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) :=
    ⟨by dsimp [t₂_high]; linarith only [Real.pi_pos], by dsimp [t₂_high]; nlinarith only [hN22, Real.pi_pos]⟩
  have hUl_open : IsOpen U_low := hWl_open.sdiff isClosed_closure
  have hUh_open : IsOpen U_high := hWh_open.sdiff isClosed_closure
  have hreg₂_sub_ext : ∀ z ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2),
      z ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N := fun z hz => by
    have h1 : R_loc / (4 * C₂) < (7 / 24 : ℝ) * R_loc / C₂ := by
      have hpos : 0 < R_loc / (4 * C₂) := by linarith only [hs_out4, hs_pos]
      linarith only [hpos, show (7 / 24 : ℝ) * R_loc / C₂ = (7 / 6 : ℝ) * (R_loc / (4 * C₂)) by ring]
    exact ⟨(Real.log_lt_log (by positivity) (by linarith only [hs_pos])).trans hz.1,
           hz.2.1.trans (Real.log_lt_log (by linarith only [hs_out4, hs_pos]) h1),
           by rw [ds.α₂_eq] at hz; linarith only [hz.2.2.1, Real.pi_pos],
           by rw [ds.α₂_eq] at hz; nlinarith only [hz.2.2.2, hN2, Real.pi_pos]⟩
  have hrS₁_lt : ∀ ρ ∈ Ioo (2 * s) (R_loc / (5 * C₂)),
      ∀ θ₀ ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi),
      ρ < base.rStar₁ θ₀ := fun ρ hρ θ₀ hθ₀_cc => by
    have hρp : 0 < ρ := by linarith only [hρ.1, hs_pos]
    have hρ_le_R3 : ρ ≤ R_loc / (3 * C₂) := by
      have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
      linarith only [hρ.2, hpos, show R_loc / (5 * C₂) = (1 / 5 : ℝ) * (R_loc / C₂) by ring,
        show R_loc / (3 * C₂) = (1 / 3 : ℝ) * (R_loc / C₂) by ring]
    have hd := g_dist_bounds_buf hp hN hε_pos hε_milli hC₂ hscale base hρ (θ := θ₀)
      ⟨by linarith only [hθ₀_cc.1, Real.pi_pos], by linarith only [hθ₀_cc.2, Real.pi_pos]⟩
    refine (base.rStar₁_lt_iff θ₀ hθ₀_cc ρ ⟨by linarith only [hρ.1, hs_pos], hρ_le_R3⟩).mp ?_
    have hsq := thinSlab_dist_sq_g_eq ds (mem_almostFlatLogRegion_polar (s / 4) (R_loc / (2 * C₂)) g.α N (ρ := ρ) (θ := θ₀)
      (by positivity) (by linarith only [hρ.1, hs_pos]) (hρ_le_R3.trans_lt hR3_lt2)
      (by linarith only [hθ₀_cc.1, Real.pi_pos]) (by linarith only [hθ₀_cc.2, Real.pi_pos]))
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, Real.exp_log hρp] at hsq
    rw [← hsq]
    exact sq_lt_sq' (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y (g.Ψ ((Real.log ρ : ℂ) + (θ₀ : ℂ) * I)))) (y := coordinateToEuclidean (Y y)), hs_pos, base.R_out_mem.1, hs_out4]) hd.2
  have hrS₂_lt : ∀ ρ ∈ Ioo (2 * s) (R_loc / (5 * C₂)),
      ∀ θ₀ ∈ Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2),
      ρ < base.rStar₂ θ₀ := fun ρ hρ θ₀ hθ₀_cc => by
    have hρp : 0 < ρ := by linarith only [hρ.1, hs_pos]
    have hρ_le_rhi : ρ ≤ R_loc / (4 * C₂) - s / 4 := by linarith only [hρ.2, hR5_lt_out, base.R_out_mem.2, hs_pos]
    have hd := Ψ₂_dist_bounds_buf hp hN hε_pos hε_milli hC₂ hscale base hρ (θ := θ₀)
      ⟨by linarith only [hθ₀_cc.1, Real.pi_pos], by linarith only [hθ₀_cc.2, Real.pi_pos]⟩
    refine (base.rStar₂_lt_iff θ₀ hθ₀_cc ρ ⟨by linarith only [hρ.1, hs_pos], hρ_le_rhi⟩).mp ?_
    have hsq := thinSlab_dist_sq_Ψ₂_eq ds (hreg₂_sub_ext _ (mem_almostFlatLogRegion_polar (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) (ρ := ρ) (θ := θ₀)
      (by positivity) (by linarith only [hρ.1, hs_pos]) (by linarith only [hρ_le_rhi, hs_pos])
      (by linarith only [hθ₀_cc.1, Real.pi_pos]) (by linarith only [hθ₀_cc.2, Real.pi_pos])))
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, Real.exp_log hρp] at hsq
    rw [← hsq]
    exact sq_lt_sq' (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y (ds.Ψ₂ ((Real.log ρ : ℂ) + (θ₀ : ℂ) * I)))) (y := coordinateToEuclidean (Y y)), hs_pos, base.R_out_mem.1, hs_out4]) hd.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ρ hρ θ hθ
    set θ₀ := t₁_low + Real.pi / 2
    have hθ₀_ioc : θ₀ ∈ Ioc t₁_low (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) :=
      ⟨by dsimp [θ₀]; linarith only [Real.pi_pos], by dsimp [θ₀, t₁_low]; nlinarith only [hN1, Real.pi_pos]⟩
    have hθ₀_cc : θ₀ ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) := ⟨ht₁_low.1.le.trans hθ₀_ioc.1.le, hθ₀_ioc.2⟩
    have hθ₀_oo : θ₀ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)) := ⟨by linarith only [hθ₀_cc.1, Real.pi_pos], by linarith only [hθ₀_cc.2, Real.pi_pos]⟩
    have hd0 := g_dist_bounds_buf hp hN hε_pos hε_milli hC₂ hscale base hρ hθ₀_oo
    have h0_Ul : g.Ψ ((Real.log ρ : ℂ) + (θ₀ : ℂ) * I) ∈ U_low :=
      ⟨hside_l_g θ₀ hθ₀_ioc ρ ⟨by linarith only [hρ.1, hs_pos], hrS₁_lt ρ hρ θ₀ hθ₀_cc⟩
        (fun hc => not_mem_closure_Core_of_dist_gt d hd0.1 (subset_closure hc)), not_mem_closure_Core_of_dist_gt d hd0.1⟩
    exact buf_arc_g_in_U hp hN hε_pos hε_milli hC₂ hscale base hUl_open ht₁_low ht₂_low hfr_Ul_D hρ hθ₀_oo
      ⟨by dsimp [t₁_low] at hθ; nlinarith only [hθ.1, hN24, hN1, Real.pi_pos], hθ.2⟩ h0_Ul
      (fun φ hφ => ne_of_gt ((lt_min hθ₀_ioc.1 hθ.1).trans_le hφ.1))
  · intro ρ hρ θ hθ
    set θ₀ := t₂_low + Real.pi / 4
    have hθ₀_ioc : θ₀ ∈ Ioc t₂_low (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) :=
      ⟨by dsimp [θ₀]; linarith only [Real.pi_pos], by dsimp [θ₀, t₂_low]; nlinarith only [hN3, Real.pi_pos]⟩
    have hθ₀_cc : θ₀ ∈ Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) := ⟨ht₂_low.1.le.trans hθ₀_ioc.1.le, hθ₀_ioc.2⟩
    have hθ₀_oo : θ₀ ∈ Ioo ds.α₂ (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ)) := ⟨by linarith only [hθ₀_cc.1, Real.pi_pos], by linarith only [hθ₀_cc.2, Real.pi_pos]⟩
    have hd0 := Ψ₂_dist_bounds_buf hp hN hε_pos hε_milli hC₂ hscale base hρ hθ₀_oo
    have h0_Ul : ds.Ψ₂ ((Real.log ρ : ℂ) + (θ₀ : ℂ) * I) ∈ U_low :=
      ⟨hside_l_2 θ₀ hθ₀_ioc ρ ⟨by linarith only [hρ.1, hs_pos], hrS₂_lt ρ hρ θ₀ hθ₀_cc⟩
        (fun hc => not_mem_closure_Core_of_dist_gt d hd0.1 (subset_closure hc)), not_mem_closure_Core_of_dist_gt d hd0.1⟩
    exact buf_arc_Ψ₂_in_U hp hN hε_pos hε_milli hC₂ hscale base hUl_open ht₁_low ht₂_low hfr_Ul_D hρ hθ₀_oo
      ⟨by dsimp [t₂_low] at hθ; nlinarith only [hθ.1, hN21, Real.pi_pos], hθ.2⟩ h0_Ul
      (fun φ hφ => ne_of_gt ((lt_min hθ₀_ioc.1 hθ.1).trans_le hφ.1))
  · intro ρ hρ θ hθ
    set θ₀ := g.α + 3 * Real.pi / 2
    have hθ₀_ico : θ₀ ∈ Ico (g.α + Real.pi) t₁_high := ⟨by dsimp [θ₀]; linarith only [Real.pi_pos], by dsimp [θ₀, t₁_high]; linarith only [Real.pi_pos]⟩
    have hθ₀_cc : θ₀ ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) := ⟨hθ₀_ico.1, hθ₀_ico.2.le.trans ht₁_high.2.le⟩
    have hθ₀_oo : θ₀ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)) := ⟨by linarith only [hθ₀_cc.1, Real.pi_pos], by linarith only [hθ₀_cc.2, Real.pi_pos]⟩
    have hd0 := g_dist_bounds_buf hp hN hε_pos hε_milli hC₂ hscale base hρ hθ₀_oo
    have h0_Uh : g.Ψ ((Real.log ρ : ℂ) + (θ₀ : ℂ) * I) ∈ U_high :=
      ⟨hside_h_g θ₀ hθ₀_ico ρ ⟨by linarith only [hρ.1, hs_pos], hrS₁_lt ρ hρ θ₀ hθ₀_cc⟩
        (fun hc => not_mem_closure_Core_of_dist_gt d hd0.1 (subset_closure hc)), not_mem_closure_Core_of_dist_gt d hd0.1⟩
    exact buf_arc_g_in_U hp hN hε_pos hε_milli hC₂ hscale base hUh_open ht₁_high ht₂_high hfr_Uh_D hρ hθ₀_oo
      ⟨hθ.1, by dsimp [t₁_high] at hθ; nlinarith only [hθ.2, hN24, Real.pi_pos]⟩ h0_Uh
      (fun φ hφ => ne_of_lt (hφ.2.trans_lt (max_lt hθ₀_ico.2 hθ.2)))
  · intro ρ hρ θ hθ
    set θ₀ := ds.α₂ + Real.pi
    have hθ₀_ico : θ₀ ∈ Ico (ds.α₂ + Real.pi / 2) t₂_high := ⟨by dsimp [θ₀]; linarith only [Real.pi_pos], by dsimp [θ₀, t₂_high]; linarith only [Real.pi_pos]⟩
    have hθ₀_cc : θ₀ ∈ Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) := ⟨hθ₀_ico.1, hθ₀_ico.2.le.trans ht₂_high.2.le⟩
    have hθ₀_oo : θ₀ ∈ Ioo ds.α₂ (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ)) := ⟨by linarith only [hθ₀_cc.1, Real.pi_pos], by linarith only [hθ₀_cc.2, Real.pi_pos]⟩
    have hd0 := Ψ₂_dist_bounds_buf hp hN hε_pos hε_milli hC₂ hscale base hρ hθ₀_oo
    have h0_Uh : ds.Ψ₂ ((Real.log ρ : ℂ) + (θ₀ : ℂ) * I) ∈ U_high :=
      ⟨hside_h_2 θ₀ hθ₀_ico ρ ⟨by linarith only [hρ.1, hs_pos], hrS₂_lt ρ hρ θ₀ hθ₀_cc⟩
        (fun hc => not_mem_closure_Core_of_dist_gt d hd0.1 (subset_closure hc)), not_mem_closure_Core_of_dist_gt d hd0.1⟩
    exact buf_arc_Ψ₂_in_U hp hN hε_pos hε_milli hC₂ hscale base hUh_open ht₁_high ht₂_high hfr_Uh_D hρ hθ₀_oo
      ⟨hθ.1, by dsimp [t₂_high] at hθ; nlinarith only [hθ.2, hN22, Real.pi_pos]⟩ h0_Uh
      (fun φ hφ => ne_of_lt (hφ.2.trans_lt (max_lt hθ₀_ico.2 hθ.2)))

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_disk_split_buf_in
