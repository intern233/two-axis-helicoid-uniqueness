import TwoAxisHelicoid.ThinSlabPropII13DoubleSpiral
import TwoAxisHelicoid.PStarDirectT5Assembly

/-!
# Thin-slab CM IV Prop II.1.3 tight height bounds and capped continuous `C2` separator

Provides the height, band-uniqueness, and capped-separator primitives for `ThinSlabPropII13SepOrder`
and `ThinSlabPropII13DiskSplit`:

1. `thinSlab_doubleSpiral_tight_height`: global radial MVT height bound
   `|u_norm (log ρ + θ i)| ≤ (175 / 100) * s + (1 / 1000) * |ρ - s|` (and identically for `u₂_norm`).
2. `thinSlab_u_norm_iter_decr`: strict `2π k`-step decrease of `ds.u_norm`.
3. `thinSlab_band_point_eq_Ψ₂`: any `q ∈ V` lying strictly between `u_norm(ρ, θ + 2π)` and
   `u_norm(ρ, θ)` over `(ρ, θ) ∈ U_ext` equals `ds.Ψ₂ (log ρ + θ i)`.
4. `thinSlabCappedSep`, `thinSlab_cappedSep_continuous`, `thinSlab_cappedSep_properties`:
   globally continuous `2π`-periodic separator on `M` with exact zero-set characterization in `E`
   and strict ordering against `g.Ψ` and `ds.Ψ₂`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Tight global height bound, multi-step decrease, and band uniqueness -/

/-- Global radial MVT height bound on `u_norm` (and hence `u₂_norm` on `U_ext`):
`|u_norm (log ρ + θ i)| ≤ (175 / 100) * s + (1 / 1000) * |ρ - s|`. -/
theorem thinSlab_doubleSpiral_tight_height
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000)
    (hN : 24 ≤ N) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    (ds : ThinSlabDoubleSpiralData d g) :
    (∀ ρ ∈ Ioo (s / 4) (R_loc / (2 * C₂)), ∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
      |ds.u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I)| ≤ (175 / 100 : ℝ) * s + (1 / 1000 : ℝ) * |ρ - s|) ∧
    (∀ w ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N,
      |ds.u₂_norm w| ≤ (175 / 100 : ℝ) * s + (1 / 1000 : ℝ) * |Real.exp w.re - s|) := by
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hbound₁ : ∀ ρ ∈ Ioo (s / 4) (R_loc / (2 * C₂)), ∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
      |ds.u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I)| ≤ (175 / 100 : ℝ) * s + (1 / 1000 : ℝ) * |ρ - s| := by
    intro ρ hρ θ hθ
    let f : ℝ → ℝ := fun t => ds.u_norm ((Real.log t : ℂ) + (θ : ℂ) * I)
    let a : ℝ := min s ρ
    let b : ℝ := max s ρ
    have ha_lo : s / 4 < a := lt_min (by linarith only [hs_pos]) hρ.1
    have hb_hi : b < R_loc / (2 * C₂) := max_lt (by linarith only [hs_out, hs_pos]) hρ.2
    have hmem : ∀ t ∈ Icc a b, (Real.log t : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
      intro t ht
      have ht_pos : 0 < t := (by positivity : (0 : ℝ) < s / 4).trans (ha_lo.trans_le ht.1)
      exact ⟨by simp; exact Real.log_lt_log (by positivity) (ha_lo.trans_le ht.1),
             by simp; exact Real.log_lt_log ht_pos (ht.2.trans_lt hb_hi),
             by simp; exact hθ.1, by simp; exact hθ.2⟩
    have hderiv : ∀ t ∈ Icc a b,
        HasDerivAt f (t⁻¹ * fderiv ℝ ds.u_norm ((Real.log t : ℂ) + (θ : ℂ) * I) 1) t := by
      intro t ht
      have ht_pos : 0 < t := (by positivity : (0 : ℝ) < s / 4).trans (ha_lo.trans_le ht.1)
      have hdu := (ds.mg_norm.smooth _ (hmem t ht)).differentiableAt (by simp)
      have hγd : HasDerivAt (fun x : ℝ => (Real.log x : ℂ) + (θ : ℂ) * I) ((t⁻¹ : ℝ) • (1 : ℂ)) t := by
        simpa [Complex.real_smul] using (Real.hasDerivAt_log ht_pos.ne').ofReal_comp.add_const ((θ : ℂ) * I)
      have hc := hdu.hasFDerivAt.comp_hasDerivAt t hγd
      rw [map_smul, smul_eq_mul] at hc
      exact hc
    have hlip : ∀ t ∈ Icc a b, ‖deriv f t‖ ≤ 1 / 1000 := by
      intro t ht
      have ht_pos : 0 < t := (by positivity : (0 : ℝ) < s / 4).trans (ha_lo.trans_le ht.1)
      rw [(hderiv t ht).deriv, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos ht_pos]
      have hgr := ds.mg_norm.gradient _ (hmem t ht)
      have hre : ((Real.log t : ℂ) + (θ : ℂ) * I).re = Real.log t := by simp
      have hexp : Real.exp (2 * Real.log t) = t ^ 2 := by
        rw [show 2 * Real.log t = Real.log t * 2 by ring, Real.exp_mul, Real.exp_log ht_pos]; norm_num
      rw [hre, hexp] at hgr
      have hfd_abs : |fderiv ℝ ds.u_norm ((Real.log t : ℂ) + (θ : ℂ) * I) 1| ≤ ε * t := by
        apply abs_le_of_sq_le_sq _ (mul_nonneg hε_pos.le ht_pos.le)
        nlinarith only [hgr, sq_nonneg (fderiv ℝ ds.u_norm ((Real.log t : ℂ) + (θ : ℂ) * I) I)]
      calc t⁻¹ * |fderiv ℝ ds.u_norm ((Real.log t : ℂ) + (θ : ℂ) * I) 1|
          ≤ t⁻¹ * (ε * t) := mul_le_mul_of_nonneg_left hfd_abs (inv_nonneg.mpr ht_pos.le)
        _ = ε := by field_simp [ht_pos.ne']
        _ ≤ 1 / 1000 := hε_milli
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc a b)
      (fun t ht => (hderiv t ht).differentiableAt) hlip (convex_Icc a b)
      ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have htri : |f ρ| ≤ |f s| + |f ρ - f s| := by
      have := abs_add_le (f s) (f ρ - f s); simpa [add_sub_cancel] using this
    exact htri.trans (add_le_add (ds.height_s θ hθ) hmvt)
  refine ⟨hbound₁, fun w hw => ?_⟩
  have hbt := ds.Ψ₂_between_ext w hw
  have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
  have hr_in_pos : (0 : ℝ) < (21 / 32 : ℝ) * s := by positivity
  have hR_pos : 0 < R_loc := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)).mp hs_out
    nlinarith only [h, hs_pos, hC₂_pos]
  have hr_out_lt : (7 / 24 : ℝ) * R_loc / C₂ < R_loc / (2 * C₂) := by
    have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
    have e1 : (7 / 24 : ℝ) * R_loc / C₂ = (7 / 24 : ℝ) * (R_loc / C₂) := by ring
    have e2 : R_loc / (2 * C₂) = (1 / 2 : ℝ) * (R_loc / C₂) := by ring
    linarith only [hpos, e1, e2]
  have hρ_mem : Real.exp w.re ∈ Ioo (s / 4) (R_loc / (2 * C₂)) :=
    ⟨by have h1 : (21 / 32 : ℝ) * s < Real.exp w.re := by
          rw [← Real.exp_log hr_in_pos]; exact Real.exp_lt_exp.mpr hw.1
        linarith only [h1, hs_pos],
     by have h2 : Real.exp w.re < (7 / 24 : ℝ) * R_loc / C₂ := by
          have hpos : 0 < (7 / 24 : ℝ) * R_loc / C₂ := by positivity
          rw [← Real.exp_log hpos]; exact Real.exp_lt_exp.mpr hw.2.1
        exact h2.trans hr_out_lt⟩
  have hθ1 : w.im ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)) :=
    ⟨by linarith only [hw.2.2.1, Real.pi_pos], by nlinarith only [hw.2.2.2, hN1, Real.pi_pos]⟩
  have hθ2 : w.im + 2 * Real.pi ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)) :=
    ⟨by linarith only [hw.2.2.1, Real.pi_pos], by nlinarith only [hw.2.2.2, hN1, Real.pi_pos]⟩
  have hu1 := hbound₁ (Real.exp w.re) hρ_mem w.im hθ1
  have hu2 := hbound₁ (Real.exp w.re) hρ_mem (w.im + 2 * Real.pi) hθ2
  have heq1 : (Real.log (Real.exp w.re) : ℂ) + (w.im : ℂ) * I = w := by
    rw [Real.log_exp]; exact Complex.re_add_im w
  have heq2 : (Real.log (Real.exp w.re) : ℂ) + ((w.im + 2 * Real.pi : ℝ) : ℂ) * I = w + logarithmicGraphStep := by
    rw [Real.log_exp]; simp [logarithmicGraphStep]; linear_combination Complex.re_add_im w
  rw [heq1] at hu1; rw [heq2] at hu2
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hu2).1, hbt.1], by linarith only [(abs_le.mp hu1).2, hbt.2]⟩

/-- Strict multi-step (`2π k`, `k ≥ 1`) decrease of `ds.u_norm` at fixed radius `ρ ∈ (s / 4, R_loc / (2 C₂))`. -/
theorem thinSlab_u_norm_iter_decr
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    (ds : ThinSlabDoubleSpiralData d g) (hs_pos : 0 < s)
    {k : ℕ} (hk : 1 ≤ k) {ρ θ : ℝ}
    (hρ : ρ ∈ Ioo (s / 4) (R_loc / (2 * C₂)))
    (hθ : θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)))
    (hθk : θ + (k : ℝ) * (2 * Real.pi) ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ))) :
    ds.u_norm ((Real.log ρ : ℂ) + ((θ + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I) <
      ds.u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I) := by
  have hρ_pos : 0 < ρ := (by positivity : (0 : ℝ) < s / 4).trans hρ.1
  have hdom : ∀ φ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
      (Real.log ρ : ℂ) + (φ : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := fun φ hφ =>
    ⟨by simp; exact Real.log_lt_log (by positivity) hρ.1,
     by simp; exact Real.log_lt_log hρ_pos hρ.2, by simp; exact hφ.1, by simp; exact hφ.2⟩
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have heq : (Real.log ρ : ℂ) + (θ : ℂ) * I + logarithmicGraphStep =
          (Real.log ρ : ℂ) + ((θ + ((1 : ℕ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I := by
        push_cast; simp [logarithmicGraphStep]; ring
      have hst := ds.sep_norm _ (hdom θ hθ) (heq ▸ hdom _ hθk)
      rwa [heq] at hst
    · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hθm : θ + (m : ℝ) * (2 * Real.pi) ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)) :=
        ⟨by nlinarith only [hθ.1, hm_pos, Real.pi_pos],
         by have h2 := hθk.2; push_cast at h2; linarith only [h2, Real.pi_pos]⟩
      have h1 := ih hm hθm
      have heq : (Real.log ρ : ℂ) + ((θ + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I + logarithmicGraphStep =
          (Real.log ρ : ℂ) + ((θ + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I := by
        push_cast; simp [logarithmicGraphStep]; ring
      have hst := ds.sep_norm _ (hdom _ hθm) (heq ▸ hdom _ hθk)
      rw [heq] at hst
      exact hst.trans h1

/-- Band uniqueness: any `q ∈ V` projecting to `ρ * exp(θ i)` (`(log ρ + θ i) ∈ U_ext`) with
`u_norm (log ρ + (θ + 2π) i) < Y_norm q 2 < u_norm (log ρ + θ i)` equals `ds.Ψ₂ (log ρ + θ i)`. -/
theorem thinSlab_band_point_eq_Ψ₂
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hN : 24 ≤ N) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    (ds : ThinSlabDoubleSpiralData d g)
    {q : M} (hqV : q ∈ V) {ρ θ : ℝ}
    (hρ : ρ ∈ Ioo ((21 / 32 : ℝ) * s) ((7 / 24 : ℝ) * R_loc / C₂))
    (hθ : θ ∈ Ioo (g.α + Real.pi / 2) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) - Real.pi / 2))
    (hproj : spatialGraphProjection 0 1 (ds.L_norm (Y q - Y y)) = (ρ : ℂ) * Complex.exp ((θ : ℂ) * I))
    (hlo : ds.u_norm ((Real.log ρ : ℂ) + ((θ + 2 * Real.pi : ℝ) : ℂ) * I) < ds.L_norm (Y q - Y y) 2)
    (hhi : ds.L_norm (Y q - Y y) 2 < ds.u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I)) :
    q = ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I) := by
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
  have hR_pos : 0 < R_loc := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)).mp hs_out
    nlinarith only [h, hs_pos, hC₂_pos]
  have hr_out_lt : (7 / 24 : ℝ) * R_loc / C₂ < R_loc / (2 * C₂) := by
    have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
    have e1 : (7 / 24 : ℝ) * R_loc / C₂ = (7 / 24 : ℝ) * (R_loc / C₂) := by ring
    have e2 : R_loc / (2 * C₂) = (1 / 2 : ℝ) * (R_loc / C₂) := by ring
    linarith only [hpos, e1, e2]
  have hρ_pos : 0 < ρ := (by positivity : (0 : ℝ) < (21 / 32 : ℝ) * s).trans hρ.1
  have hρ_g : ρ ∈ Ioo (s / 4) (R_loc / (2 * C₂)) :=
    ⟨by linarith only [hρ.1, hs_pos], hρ.2.trans hr_out_lt⟩
  have hY_norm_emb : IsClosedEmbedding (fun m => ds.L_norm (Y m - Y y)) :=
    ds.L_norm.toHomeomorph.isClosedEmbedding.comp
      ((Homeomorph.subRight (Y y)).isClosedEmbedding.comp d.closedEmbedding)
  have hre_proj : ∀ v : Fin 3 → ℝ, (spatialGraphProjection 0 1 v).re = v 0 := fun v => by simp [spatialGraphProjection]
  have him_proj : ∀ v : Fin 3 → ℝ, (spatialGraphProjection 0 1 v).im = v 1 := fun v => by simp [spatialGraphProjection]
  let P := ds.L_norm (Y q - Y y)
  have hP_map : P = otherHalfBandMap (ρ, θ, P 2) := by
    ext j; fin_cases j
    · have hre := congrArg Complex.re hproj
      rw [hre_proj] at hre
      simpa [P, otherHalfBandMap, Complex.exp_ofReal_mul_I_re] using hre
    · have him := congrArg Complex.im hproj
      rw [him_proj] at him
      simpa [P, otherHalfBandMap, Complex.exp_ofReal_mul_I_im] using him
    · simp [otherHalfBandMap]
  have hP_band : P ∈ otherHalfBandSpace ((21 / 32 : ℝ) * s) ((7 / 24 : ℝ) * R_loc / C₂)
      (g.α + Real.pi / 2) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) - Real.pi / 2)
      (fun x => ds.u_norm ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)) ∩
      (fun m => ds.L_norm (Y m - Y y)) '' V :=
    ⟨⟨(ρ, θ, P 2), ⟨hρ, hθ, hlo, hhi⟩, hP_map.symm⟩, ⟨q, hqV, rfl⟩⟩
  rw [ds.band_eq_ext] at hP_band
  obtain ⟨⟨ρ', φ'⟩, hst', hEq'⟩ := hP_band
  dsimp only at hEq'
  have hρ'_pos : 0 < ρ' := (by positivity : (0 : ℝ) < (21 / 32 : ℝ) * s).trans hst'.1.1
  have hw'_ext : (Real.log ρ' : ℂ) + (φ' : ℂ) * I ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N :=
    ⟨by simp; exact Real.log_lt_log (by positivity) hst'.1.1,
     by simp; exact Real.log_lt_log hρ'_pos hst'.1.2,
     by simp; exact hst'.2.1, by simp; exact hst'.2.2⟩
  have hproj_eq : spatialGraphProjection 0 1 (otherHalfBandMap (ρ', φ', ds.u₂_norm ((Real.log ρ' : ℂ) + (φ' : ℂ) * I))) =
      spatialGraphProjection 0 1 (otherHalfBandMap (ρ, θ, P 2)) := by rw [hEq', ← hP_map]
  rw [spatialGraphProjection_otherHalfBandMap, spatialGraphProjection_otherHalfBandMap] at hproj_eq
  have hρ_eq : ρ' = ρ := by
    have hn := congrArg norm hproj_eq
    simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ'_pos.le,
      Real.norm_of_nonneg hρ_pos.le, Complex.norm_exp_ofReal_mul_I] using hn
  have hexp_φ : Complex.exp ((φ' : ℂ) * I) = Complex.exp ((θ : ℂ) * I) :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hρ_pos.ne') (by simpa [hρ_eq] using hproj_eq)
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_φ
  have hφ_diff : φ' - θ = (k : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im (show ((φ' - θ : ℝ) : ℂ) * I =
        (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I by push_cast; linear_combination hk)
    simpa using him
  have hz_eq2 : ds.u₂_norm ((Real.log ρ : ℂ) + (φ' : ℂ) * I) = P 2 := by
    have := congrArg (fun Q : Fin 3 → ℝ => Q 2) hEq'
    simpa [otherHalfBandMap, hρ_eq] using this
  have hk0 : k = 0 := by
    by_contra hne
    have hφ_in_g : φ' ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)) :=
      ⟨by linarith only [hst'.2.1, Real.pi_pos], by nlinarith only [hst'.2.2, hN1, Real.pi_pos]⟩
    have hθ_in_g : θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)) :=
      ⟨by linarith only [hθ.1, Real.pi_pos], by nlinarith only [hθ.2, hN1, Real.pi_pos]⟩
    have hφ2_in_g : φ' + 2 * Real.pi ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)) :=
      ⟨by linarith only [hst'.2.1, Real.pi_pos], by nlinarith only [hst'.2.2, hN1, Real.pi_pos]⟩
    have hθ2_in_g : θ + 2 * Real.pi ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)) :=
      ⟨by linarith only [hθ.1, Real.pi_pos], by nlinarith only [hθ.2, hN1, Real.pi_pos]⟩
    have hbt' := ds.Ψ₂_between_ext _ (hρ_eq ▸ hw'_ext)
    have hstep_eq : (Real.log ρ : ℂ) + (φ' : ℂ) * I + logarithmicGraphStep =
        (Real.log ρ : ℂ) + ((φ' + 2 * Real.pi : ℝ) : ℂ) * I := by simp [logarithmicGraphStep]; ring
    rw [hstep_eq] at hbt'
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let m : ℕ := (-k).toNat
      have hm_pos : 1 ≤ m := by omega
      have hm_eq : (m : ℝ) = -(k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -k by omega)
      have hθ_eq : θ = φ' + (m : ℝ) * (2 * Real.pi) := by rw [hm_eq]; linarith only [hφ_diff]
      rcases eq_or_lt_of_le hm_pos with hm1 | hm2
      · rw [← hm1] at hθ_eq; simp at hθ_eq; rw [← hθ_eq] at hbt'; linarith only [hbt'.1, hhi, hz_eq2]
      · have hsub_eq : θ = (φ' + 2 * Real.pi) + ((m - 1 : ℕ) : ℝ) * (2 * Real.pi) := by
          have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm_pos
          nlinarith only [hθ_eq, hcast, Real.pi_pos]
        have hdec := thinSlab_u_norm_iter_decr ds hs_pos (by omega : 1 ≤ m - 1) hρ_g hφ2_in_g (hsub_eq ▸ hθ_in_g)
        rw [← hsub_eq] at hdec; linarith only [hbt'.1, hdec, hhi, hz_eq2]
    · let m : ℕ := k.toNat
      have hm_pos : 1 ≤ m := by omega
      have hm_eq : (m : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ k by omega)
      have hφ_eq : φ' = θ + (m : ℝ) * (2 * Real.pi) := by rw [hm_eq]; linarith only [hφ_diff]
      rcases eq_or_lt_of_le hm_pos with hm1 | hm2
      · rw [← hm1] at hφ_eq; simp at hφ_eq; rw [← hφ_eq] at hlo; linarith only [hbt'.2, hlo, hz_eq2]
      · have hsub_eq : φ' = (θ + 2 * Real.pi) + ((m - 1 : ℕ) : ℝ) * (2 * Real.pi) := by
          have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm_pos
          nlinarith only [hφ_eq, hcast, Real.pi_pos]
        have hdec := thinSlab_u_norm_iter_decr ds hs_pos (by omega : 1 ≤ m - 1) hρ_g hθ2_in_g (hsub_eq ▸ hφ_in_g)
        rw [← hsub_eq] at hdec; linarith only [hbt'.2, hdec, hlo, hz_eq2]
  subst hk0
  have hφ_eq : φ' = θ := by simp at hφ_diff; linarith only [hφ_diff]
  apply hY_norm_emb.injective
  change P = ds.L_norm (Y (ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I)) - Y y)
  rw [← hEq', hρ_eq, hφ_eq, ds.Ψ₂_graph_ext _ (hφ_eq ▸ hρ_eq ▸ hw'_ext)]
  have hexp_pol : Complex.exp ((Real.log ρ : ℂ) + (θ : ℂ) * I) = (ρ : ℂ) * Complex.exp ((θ : ℂ) * I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ_pos]
  ext j; fin_cases j
  · simp [otherHalfBandMap, logarithmicGraph, hexp_pol, Complex.exp_ofReal_mul_I_re]
  · simp [otherHalfBandMap, logarithmicGraph, hexp_pol, Complex.exp_ofReal_mul_I_im]
  · simp [otherHalfBandMap, logarithmicGraph]

/-! ## 2. Globally continuous capped `2π`-periodic separator `thinSlabCappedSep` -/

/-- Angular convex-combination formula on `τ ∈ (-π, π]` for a single turn `[θ₀, θ₀ + 2π]`. -/
def thinSlabSepFormula (u_norm : ℂ → ℝ) (θ₀ r τ : ℝ) : ℝ :=
  ((Real.pi - τ) / (2 * Real.pi)) * u_norm ((Real.log r : ℂ) + ((θ₀ + Real.pi + τ + 2 * Real.pi : ℝ) : ℂ) * I) +
  ((τ + Real.pi) / (2 * Real.pi)) * u_norm ((Real.log r : ℂ) + ((θ₀ + Real.pi + τ : ℝ) : ℂ) * I)

/-- Globally continuous capped separator on `ℂ`. -/
def thinSlabCappedSepPlane (u_norm : ℂ → ℝ) (s R_cap θ₀ : ℝ) (z : ℂ) : ℝ :=
  let χ : ℝ := max 0 (min 1 ((2 * ‖z‖ - s) / s))
  let r_cl : ℝ := max s (min ‖z‖ R_cap)
  let τ : ℝ := Complex.arg (z * Complex.exp (-(((θ₀ + Real.pi : ℝ) : ℂ) * I)))
  χ * thinSlabSepFormula u_norm θ₀ r_cl τ

/-- Globally continuous capped separator lifted to `M`. -/
def thinSlabCappedSep {M : Type*} (Y : M → Fin 3 → ℝ) (L_norm : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (y : M) (u_norm : ℂ → ℝ) (s R_cap θ₀ : ℝ) (q : M) : ℝ :=
  thinSlabCappedSepPlane u_norm s R_cap θ₀ (spatialGraphProjection 0 1 (L_norm (Y q - Y y)))

/-- Continuity of `thinSlabCappedSepPlane` on all of `ℂ`. -/
theorem thinSlab_cappedSepPlane_continuous {u_norm : ℂ → ℝ} {s R_cap θ₀ : ℝ}
    (hs_pos : 0 < s) (hR_le : s ≤ R_cap)
    (hu_cont : ContinuousOn u_norm {w : ℂ | Real.log s ≤ w.re ∧ w.re ≤ Real.log R_cap ∧
      θ₀ ≤ w.im ∧ w.im ≤ θ₀ + 4 * Real.pi}) :
    Continuous (thinSlabCappedSepPlane u_norm s R_cap θ₀) := by
  let rot : ℂ := Complex.exp (-(((θ₀ + Real.pi : ℝ) : ℂ) * I))
  have hrot_ne : rot ≠ 0 := Complex.exp_ne_zero _
  let χ_fn : ℂ → ℝ := fun z => max 0 (min 1 ((2 * ‖z‖ - s) / s))
  let rcl_fn : ℂ → ℝ := fun z => max s (min ‖z‖ R_cap)
  have hχ_cont : Continuous χ_fn :=
    continuous_const.max (continuous_const.min (((continuous_const.mul continuous_norm).sub continuous_const).div_const s))
  have hrcl_cont : Continuous rcl_fn := continuous_const.max (continuous_norm.min continuous_const)
  have hrcl_mem : ∀ z : ℂ, rcl_fn z ∈ Icc s R_cap := fun z =>
    ⟨le_max_left _ _, max_le hR_le (min_le_right _ _)⟩
  have hform_cont : ContinuousOn (fun p : ℝ × ℝ => thinSlabSepFormula u_norm θ₀ p.1 p.2)
      (Icc s R_cap ×ˢ Icc (-Real.pi) Real.pi) := by
    intro p hp
    have hr_pos : 0 < p.1 := hs_pos.trans_le hp.1.1
    have hmem1 : (Real.log p.1 : ℂ) + ((θ₀ + Real.pi + p.2 + 2 * Real.pi : ℝ) : ℂ) * I ∈
        {w : ℂ | Real.log s ≤ w.re ∧ w.re ≤ Real.log R_cap ∧ θ₀ ≤ w.im ∧ w.im ≤ θ₀ + 4 * Real.pi} :=
      ⟨by simp; exact Real.log_le_log hs_pos hp.1.1, by simp; exact Real.log_le_log hr_pos hp.1.2,
       by simp; linarith only [hp.2.1, Real.pi_pos], by simp; linarith only [hp.2.2, Real.pi_pos]⟩
    have hmem2 : (Real.log p.1 : ℂ) + ((θ₀ + Real.pi + p.2 : ℝ) : ℂ) * I ∈
        {w : ℂ | Real.log s ≤ w.re ∧ w.re ≤ Real.log R_cap ∧ θ₀ ≤ w.im ∧ w.im ≤ θ₀ + 4 * Real.pi} :=
      ⟨by simp; exact Real.log_le_log hs_pos hp.1.1, by simp; exact Real.log_le_log hr_pos hp.1.2,
       by simp; linarith only [hp.2.1, Real.pi_pos], by simp; linarith only [hp.2.2, Real.pi_pos]⟩
    have hc_log : ContinuousWithinAt (fun q : ℝ × ℝ => (Real.log q.1 : ℂ))
        (Icc s R_cap ×ˢ Icc (-Real.pi) Real.pi) p :=
      (Complex.continuous_ofReal.continuousAt.comp ((Real.continuousAt_log hr_pos.ne').comp
        continuous_fst.continuousAt)).continuousWithinAt
    have hc_u1 : ContinuousWithinAt
        (fun q : ℝ × ℝ => u_norm ((Real.log q.1 : ℂ) + ((θ₀ + Real.pi + q.2 + 2 * Real.pi : ℝ) : ℂ) * I))
        (Icc s R_cap ×ˢ Icc (-Real.pi) Real.pi) p := by
      let f₁ : ℝ × ℝ → ℂ := fun q => (Real.log q.1 : ℂ) + ((θ₀ + Real.pi + q.2 + 2 * Real.pi : ℝ) : ℂ) * I
      have hc_arg : ContinuousWithinAt f₁ (Icc s R_cap ×ˢ Icc (-Real.pi) Real.pi) p :=
        hc_log.add ((Complex.continuous_ofReal.comp
          ((continuous_const.add continuous_snd).add continuous_const)).mul continuous_const).continuousWithinAt
      exact ContinuousWithinAt.comp (g := u_norm) (f := f₁) (hu_cont (f₁ p) hmem1) hc_arg (fun q hq => by
        have hqr : 0 < q.1 := hs_pos.trans_le hq.1.1
        exact ⟨by simp [f₁]; exact Real.log_le_log hs_pos hq.1.1, by simp [f₁]; exact Real.log_le_log hqr hq.1.2,
               by simp [f₁]; linarith only [hq.2.1, Real.pi_pos], by simp [f₁]; linarith only [hq.2.2, Real.pi_pos]⟩)
    have hc_u2 : ContinuousWithinAt
        (fun q : ℝ × ℝ => u_norm ((Real.log q.1 : ℂ) + ((θ₀ + Real.pi + q.2 : ℝ) : ℂ) * I))
        (Icc s R_cap ×ˢ Icc (-Real.pi) Real.pi) p := by
      let f₂ : ℝ × ℝ → ℂ := fun q => (Real.log q.1 : ℂ) + ((θ₀ + Real.pi + q.2 : ℝ) : ℂ) * I
      have hc_arg : ContinuousWithinAt f₂ (Icc s R_cap ×ˢ Icc (-Real.pi) Real.pi) p :=
        hc_log.add ((Complex.continuous_ofReal.comp (continuous_const.add continuous_snd)).mul continuous_const).continuousWithinAt
      exact ContinuousWithinAt.comp (g := u_norm) (f := f₂) (hu_cont (f₂ p) hmem2) hc_arg (fun q hq => by
        have hqr : 0 < q.1 := hs_pos.trans_le hq.1.1
        exact ⟨by simp [f₂]; exact Real.log_le_log hs_pos hq.1.1, by simp [f₂]; exact Real.log_le_log hqr hq.1.2,
               by simp [f₂]; linarith only [hq.2.1, Real.pi_pos], by simp [f₂]; linarith only [hq.2.2, Real.pi_pos]⟩)
    have hc_w1 : ContinuousWithinAt (fun q : ℝ × ℝ => (Real.pi - q.2) / (2 * Real.pi))
        (Icc s R_cap ×ˢ Icc (-Real.pi) Real.pi) p :=
      ((continuous_const.sub continuous_snd).div_const _).continuousWithinAt
    have hc_w2 : ContinuousWithinAt (fun q : ℝ × ℝ => (q.2 + Real.pi) / (2 * Real.pi))
        (Icc s R_cap ×ˢ Icc (-Real.pi) Real.pi) p :=
      ((continuous_snd.add continuous_const).div_const _).continuousWithinAt
    exact (hc_w1.mul hc_u1).add (hc_w2.mul hc_u2)
  rw [continuous_iff_continuousAt]
  intro z₀
  by_cases hsmall : ‖z₀‖ < s / 2
  · have hev : thinSlabCappedSepPlane u_norm s R_cap θ₀ =ᶠ[𝓝 z₀] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hsmall] with z hz
      have hχ0 : χ_fn z = 0 := by
        dsimp [χ_fn]
        have hneg : (2 * ‖z‖ - s) / s ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [hz]) hs_pos.le
        exact max_eq_left (le_trans (min_le_right _ _) hneg)
      change χ_fn z * _ = 0; rw [hχ0, zero_mul]
    exact continuousAt_const.congr hev.symm
  · push Not at hsmall
    have hz₀_ne : z₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hsmall; linarith only [hsmall, hs_pos]
    let w₀ : ℂ := z₀ * rot
    have hw₀_ne : w₀ ≠ 0 := mul_ne_zero hz₀_ne hrot_ne
    by_cases hcut : w₀.re < 0 ∧ w₀.im = 0
    · let α : ℂ → ℝ := fun z => Real.arccos ((z * rot).re / ‖z * rot‖)
      have hα_cont : ContinuousAt α z₀ :=
        Real.continuous_arccos.continuousAt.comp
          ((Complex.continuous_re.comp (continuous_id.mul continuous_const)).continuousAt.div
            (continuous_norm.comp (continuous_id.mul continuous_const)).continuousAt (norm_ne_zero_iff.mpr hw₀_ne))
      have hα_mem : ∀ z : ℂ, α z ∈ Icc 0 Real.pi := fun z => ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      have hα_z₀ : α z₀ = Real.pi := by
        have hre_eq : w₀.re = -‖w₀‖ := by
          have hsq : w₀.re ^ 2 = ‖w₀‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply, hcut.2]; ring
          nlinarith only [hsq, hcut.1, norm_nonneg w₀]
        dsimp [α]; change Real.arccos (w₀.re / ‖w₀‖) = Real.pi
        rw [hre_eq, neg_div, div_self (norm_ne_zero_iff.mpr hw₀_ne), Real.arccos_neg_one]
      let f_pos : ℂ → ℝ := fun z => thinSlabSepFormula u_norm θ₀ (rcl_fn z) (α z)
      let f_neg : ℂ → ℝ := fun z => thinSlabSepFormula u_norm θ₀ (rcl_fn z) (-(α z))
      let Fform : ℝ × ℝ → ℝ := fun p => thinSlabSepFormula u_norm θ₀ p.1 p.2
      have hfp_cont : ContinuousAt f_pos z₀ :=
        (ContinuousWithinAt.comp (g := Fform) (f := fun z => (rcl_fn z, α z))
          (hform_cont (rcl_fn z₀, α z₀)
            ⟨hrcl_mem z₀, ⟨by linarith only [(hα_mem z₀).1, Real.pi_pos], (hα_mem z₀).2⟩⟩)
          (hrcl_cont.continuousAt.prodMk hα_cont).continuousWithinAt
          (fun z _ => ⟨hrcl_mem z, ⟨by linarith only [(hα_mem z).1, Real.pi_pos], (hα_mem z).2⟩⟩)).continuousAt
          Filter.univ_mem
      have hfn_cont : ContinuousAt f_neg z₀ :=
        (ContinuousWithinAt.comp (g := Fform) (f := fun z => (rcl_fn z, -(α z)))
          (hform_cont (rcl_fn z₀, -(α z₀))
            ⟨hrcl_mem z₀, ⟨by linarith only [(hα_mem z₀).2], by linarith only [(hα_mem z₀).1, Real.pi_pos]⟩⟩)
          (hrcl_cont.continuousAt.prodMk hα_cont.neg).continuousWithinAt
          (fun z _ => ⟨hrcl_mem z, ⟨by linarith only [(hα_mem z).2], by linarith only [(hα_mem z).1, Real.pi_pos]⟩⟩)).continuousAt
          Filter.univ_mem
      have hval_eq : f_pos z₀ = f_neg z₀ := by
        dsimp [f_pos, f_neg, thinSlabSepFormula]; rw [hα_z₀]
        have h1 : (Real.pi - Real.pi) / (2 * Real.pi) = 0 := by ring
        have h2 : (Real.pi + Real.pi) / (2 * Real.pi) = 1 := by field_simp [Real.pi_ne_zero]; ring
        have h3 : (Real.pi - -Real.pi) / (2 * Real.pi) = 1 := by field_simp [Real.pi_ne_zero]; ring
        have h4 : (-Real.pi + Real.pi) / (2 * Real.pi) = 0 := by ring
        have harg : θ₀ + Real.pi + -Real.pi + 2 * Real.pi = θ₀ + Real.pi + Real.pi := by ring
        rw [h1, h2, h3, h4, harg]; ring
      have harg_z₀ : Complex.arg w₀ = Real.pi := Complex.arg_eq_pi_iff.mpr hcut
      have hbase_cont : ContinuousAt (fun z => thinSlabSepFormula u_norm θ₀ (rcl_fn z) (Complex.arg (z * rot))) z₀ := by
        rw [Metric.continuousAt_iff]; intro η hη
        obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp hfp_cont η hη
        obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp hfn_cont η hη
        set δ : ℝ := min (min δ₁ δ₂) (‖z₀‖ / 2)
        refine ⟨δ, lt_min (lt_min hδ₁ hδ₂) (half_pos (norm_pos_iff.mpr hz₀_ne)), fun z hz => ?_⟩
        have hz_ne : z ≠ 0 := by
          intro h0; rw [h0, dist_zero_left] at hz
          have hle : δ ≤ ‖z₀‖ / 2 := min_le_right _ _
          have hpos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀_ne
          linarith only [hz, hle, hpos]
        have hw_ne : z * rot ≠ 0 := mul_ne_zero hz_ne hrot_ne
        have hcos : Real.cos (Complex.arg (z * rot)) = (z * rot).re / ‖z * rot‖ := Complex.cos_arg hw_ne
        have hval0 : thinSlabSepFormula u_norm θ₀ (rcl_fn z₀) (Complex.arg (z₀ * rot)) = f_pos z₀ := by
          change thinSlabSepFormula u_norm θ₀ (rcl_fn z₀) (Complex.arg w₀) = f_pos z₀; rw [harg_z₀, ← hα_z₀]
        by_cases him : 0 ≤ (z * rot).im
        · have harg_eq : Complex.arg (z * rot) = α z := by
            dsimp [α]; rw [← hcos, Real.arccos_cos (Complex.arg_nonneg_iff.mpr him) (Complex.arg_le_pi _)]
          rw [harg_eq, hval0]; exact h1 (hz.trans_le (le_trans (min_le_left _ _) (min_le_left _ _)))
        · push Not at him
          have harg_neg : Complex.arg (z * rot) < 0 := Complex.arg_neg_iff.mpr him
          have harg_eq : Complex.arg (z * rot) = -(α z) := by
            dsimp [α]
            have hc2 : Real.cos (-Complex.arg (z * rot)) = (z * rot).re / ‖z * rot‖ := by rw [Real.cos_neg, hcos]
            rw [← hc2, Real.arccos_cos (by linarith only [harg_neg]) (by linarith only [Complex.neg_pi_lt_arg (z * rot)])]; ring
          rw [harg_eq, hval0, hval_eq]; exact h2 (hz.trans_le (le_trans (min_le_left _ _) (min_le_right _ _)))
      exact hχ_cont.continuousAt.mul hbase_cont
    · have harg_cont : ContinuousAt (fun z : ℂ => Complex.arg (z * rot)) z₀ := by
        have hnot_slit : w₀ ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff]
          by_cases him0 : w₀.im = 0
          · left; by_contra hle; push Not at hle
            rcases lt_or_eq_of_le hle with hlt | hre0
            · exact hcut ⟨hlt, him0⟩
            · exact hw₀_ne (Complex.ext hre0 him0)
          · exact Or.inr him0
        exact ContinuousAt.comp (g := Complex.arg) (f := fun z : ℂ => z * rot)
          (Complex.continuousAt_arg hnot_slit) (show Continuous (fun z : ℂ => z * rot) by fun_prop).continuousAt
      let Fform : ℝ × ℝ → ℝ := fun p => thinSlabSepFormula u_norm θ₀ p.1 p.2
      have hbase_cont : ContinuousAt (fun z => thinSlabSepFormula u_norm θ₀ (rcl_fn z) (Complex.arg (z * rot))) z₀ :=
        (ContinuousWithinAt.comp (g := Fform) (f := fun z => (rcl_fn z, Complex.arg (z * rot)))
          (hform_cont (rcl_fn z₀, Complex.arg w₀)
            ⟨hrcl_mem z₀, ⟨(Complex.neg_pi_lt_arg w₀).le, Complex.arg_le_pi w₀⟩⟩)
          (hrcl_cont.continuousAt.prodMk harg_cont).continuousWithinAt
          (fun z _ => ⟨hrcl_mem z, ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩⟩)).continuousAt
          Filter.univ_mem
      exact hχ_cont.continuousAt.mul hbase_cont

/-- Global continuity of `thinSlabCappedSep` on `M`. -/
theorem thinSlab_cappedSep_continuous
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hC₂ : 8 ≤ C₂) (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    (ds : ThinSlabDoubleSpiralData d g)
    {θ₀ : ℝ} (hθ₀_lo : g.α < θ₀) (hθ₀_hi : θ₀ + 4 * Real.pi < g.α + 2 * Real.pi * (N : ℝ)) :
    Continuous (thinSlabCappedSep Y ds.L_norm y ds.u_norm s (R_loc / (4 * C₂)) θ₀) := by
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hs_out4 : 50 * s < R_loc / (4 * C₂) := by
    linarith only [hs_out, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hR_cap_pos : 0 < R_loc / (4 * C₂) := by linarith only [hs_out4, hs_pos]
  have hR_cap_lt : R_loc / (4 * C₂) < R_loc / (2 * C₂) := by
    linarith only [hR_cap_pos, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hu_cont : ContinuousOn ds.u_norm {w : ℂ | Real.log s ≤ w.re ∧ w.re ≤ Real.log (R_loc / (4 * C₂)) ∧
      θ₀ ≤ w.im ∧ w.im ≤ θ₀ + 4 * Real.pi} := fun w hw =>
    (ds.mg_norm.smooth w ⟨(Real.log_lt_log (by positivity) (by linarith only [hs_pos])).trans_le hw.1,
      hw.2.1.trans_lt (Real.log_lt_log hR_cap_pos hR_cap_lt),
      hθ₀_lo.trans_le hw.2.2.1, hw.2.2.2.trans_lt hθ₀_hi⟩).continuousAt.continuousWithinAt
  have hproj_cont : Continuous (fun q : M => spatialGraphProjection 0 1 (ds.L_norm (Y q - Y y))) := by
    have hYn : Continuous (fun q : M => ds.L_norm (Y q - Y y)) :=
      ds.L_norm.continuous.comp (d.closedEmbedding.continuous.sub continuous_const)
    exact (spatialGraphProjection 0 1).continuous.comp hYn
  exact (thinSlab_cappedSepPlane_continuous hs_pos (by linarith only [hs_out4, hs_pos]) hu_cont).comp hproj_cont

/-! ## 3. Exact zero-set characterization and strict ordering on `g.Ψ` and `Ψ₂` -/

theorem thinSlab_cappedSep_properties
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hN : 24 ≤ N) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    (ds : ThinSlabDoubleSpiralData d g)
    {θ₀ : ℝ} (hθ₀_lo : g.α + Real.pi ≤ θ₀)
    (hθ₀_hi : θ₀ + 2 * Real.pi ≤ g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) - Real.pi) :
    let h := thinSlabCappedSep Y ds.L_norm y ds.u_norm s (R_loc / (4 * C₂)) θ₀
    (∀ q ∈ V, 3 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) →
      dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < R_loc / (4 * C₂) →
      ds.L_norm (Y q - Y y) 2 = h q →
      ∃ ρ ∈ Ioo s (R_loc / (4 * C₂)),
        q = g.Ψ ((Real.log ρ : ℂ) + ((θ₀ + 2 * Real.pi : ℝ) : ℂ) * I) ∨
        ∃ θ ∈ Ioo θ₀ (θ₀ + 2 * Real.pi), q = ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I)) ∧
    (∀ ρ ∈ Icc s (R_loc / (4 * C₂)), ∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
      (θ₀ + 2 * Real.pi < θ →
        ds.u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I) < h (g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I))) ∧
      (θ < θ₀ →
        h (g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I)) < ds.u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I))) ∧
    (∀ ρ ∈ Icc s (R_loc / (4 * C₂)), ∀ θ ∈ Ioo ds.α₂ (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ)),
      (θ₀ + 2 * Real.pi < θ →
        ds.u₂_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I) < h (ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I))) ∧
      (θ < θ₀ →
        h (ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I)) < ds.u₂_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I))) := by
  intro h
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
  have hN2 : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 1)
  have hs_out4 : 50 * s < R_loc / (4 * C₂) := by
    linarith only [hs_out, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hR_cap_pos : 0 < R_loc / (4 * C₂) := by linarith only [hs_out4, hs_pos]
  have hR_cap_lt : R_loc / (4 * C₂) < R_loc / (2 * C₂) := by
    linarith only [hR_cap_pos, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hR_cap_ext : R_loc / (4 * C₂) < (7 / 24 : ℝ) * R_loc / C₂ := by
    linarith only [hR_cap_pos, show (7 / 24 : ℝ) * R_loc / C₂ = (7 / 6 : ℝ) * (R_loc / (4 * C₂)) by ring]
  have hY_norm_emb : IsClosedEmbedding (fun q => ds.L_norm (Y q - Y y)) :=
    ds.L_norm.toHomeomorph.isClosedEmbedding.comp
      ((Homeomorph.subRight (Y y)).isClosedEmbedding.comp d.closedEmbedding)
  have hsep_eval : ∀ ρ ∈ Icc s (R_loc / (4 * C₂)), ∀ z : ℂ, ‖z‖ = ρ →
      ∃ τ ∈ Ioc (-Real.pi) Real.pi,
        z = (ρ : ℂ) * Complex.exp (((θ₀ + Real.pi + τ : ℝ) : ℂ) * I) ∧
        thinSlabCappedSepPlane ds.u_norm s (R_loc / (4 * C₂)) θ₀ z = thinSlabSepFormula ds.u_norm θ₀ ρ τ := by
    intro ρ hρ z hz_norm
    set w : ℂ := z * Complex.exp (-(((θ₀ + Real.pi : ℝ) : ℂ) * I))
    set τ : ℝ := Complex.arg w
    have hw_norm : ‖w‖ = ρ := by
      dsimp [w]
      rw [norm_mul, hz_norm, show -(((θ₀ + Real.pi : ℝ) : ℂ) * I) = ((-(θ₀ + Real.pi) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hz_eq : z = (ρ : ℂ) * Complex.exp (((θ₀ + Real.pi + τ : ℝ) : ℂ) * I) := by
      have hw_pol : w = (ρ : ℂ) * Complex.exp ((τ : ℂ) * I) := by
        have := Complex.norm_mul_exp_arg_mul_I w; rw [hw_norm] at this; exact this.symm
      calc z = w * Complex.exp (((θ₀ + Real.pi : ℝ) : ℂ) * I) := by dsimp [w]; rw [mul_assoc, ← Complex.exp_add]; simp
        _ = (ρ : ℂ) * (Complex.exp ((τ : ℂ) * I) * Complex.exp (((θ₀ + Real.pi : ℝ) : ℂ) * I)) := by rw [hw_pol, mul_assoc]
        _ = (ρ : ℂ) * Complex.exp (((θ₀ + Real.pi + τ : ℝ) : ℂ) * I) := by rw [← Complex.exp_add]; congr 2; push_cast; ring
    have hχ1 : max 0 (min 1 ((2 * ‖z‖ - s) / s)) = 1 := by
      rw [hz_norm, min_eq_left (by rw [le_div_iff₀ hs_pos]; linarith only [hρ.1]), max_eq_right zero_le_one]
    have hrcl : max s (min ‖z‖ (R_loc / (4 * C₂))) = ρ := by
      rw [hz_norm, min_eq_left hρ.2, max_eq_right hρ.1]
    refine ⟨τ, ⟨Complex.neg_pi_lt_arg w, Complex.arg_le_pi w⟩, hz_eq, ?_⟩
    dsimp only [thinSlabCappedSepPlane]; rw [hχ1, hrcl, one_mul]
  have hform_bounds : ∀ ρ ∈ Icc s (R_loc / (4 * C₂)), ∀ τ ∈ Ioc (-Real.pi) Real.pi,
      (τ = Real.pi → thinSlabSepFormula ds.u_norm θ₀ ρ τ =
        ds.u_norm ((Real.log ρ : ℂ) + ((θ₀ + 2 * Real.pi : ℝ) : ℂ) * I)) ∧
      (τ < Real.pi →
        ds.u_norm ((Real.log ρ : ℂ) + ((θ₀ + Real.pi + τ + 2 * Real.pi : ℝ) : ℂ) * I) <
          thinSlabSepFormula ds.u_norm θ₀ ρ τ ∧
        thinSlabSepFormula ds.u_norm θ₀ ρ τ <
          ds.u_norm ((Real.log ρ : ℂ) + ((θ₀ + Real.pi + τ : ℝ) : ℂ) * I)) := by
    intro ρ hρ τ hτ
    refine ⟨fun hpi => ?_, fun hlt => ?_⟩
    · subst hpi; dsimp [thinSlabSepFormula]
      have h1 : (Real.pi - Real.pi) / (2 * Real.pi) = 0 := by ring
      have h2 : (Real.pi + Real.pi) / (2 * Real.pi) = 1 := by field_simp [Real.pi_ne_zero]; ring
      rw [h1, h2, show θ₀ + Real.pi + Real.pi = θ₀ + 2 * Real.pi by ring]; ring
    · have hstep := thinSlab_u_norm_iter_decr ds hs_pos (k := 1) (θ := θ₀ + Real.pi + τ) le_rfl
        ⟨by linarith only [hρ.1, hs_pos], hρ.2.trans_lt hR_cap_lt⟩
        ⟨by linarith only [hθ₀_lo, hτ.1, Real.pi_pos], by nlinarith only [hθ₀_hi, hlt, hN1, Real.pi_pos]⟩
        ⟨by simp; linarith only [hθ₀_lo, hτ.1, Real.pi_pos], by simp; nlinarith only [hθ₀_hi, hlt, hN1, Real.pi_pos]⟩
      simp only [Nat.cast_one, one_mul] at hstep
      set w₁ := (Real.pi - τ) / (2 * Real.pi); set w₂ := (τ + Real.pi) / (2 * Real.pi)
      have hw₁ : 0 < w₁ := div_pos (by linarith only [hlt]) (by positivity)
      have hw₂ : 0 < w₂ := div_pos (by linarith only [hτ.1]) (by positivity)
      have hsum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp [Real.pi_ne_zero]; ring
      dsimp [thinSlabSepFormula]
      set a := ds.u_norm ((Real.log ρ : ℂ) + ((θ₀ + Real.pi + τ + 2 * Real.pi : ℝ) : ℂ) * I)
      set b := ds.u_norm ((Real.log ρ : ℂ) + ((θ₀ + Real.pi + τ : ℝ) : ℂ) * I)
      have ha_eq : a = w₁ * a + w₂ * a := by linear_combination -a * hsum
      have hb_eq : b = w₁ * b + w₂ * b := by linear_combination -b * hsum
      exact ⟨by nlinarith only [ha_eq, hw₂, hstep], by nlinarith only [hb_eq, hw₁, hstep]⟩
  have hg_order : ∀ ρ ∈ Icc s (R_loc / (4 * C₂)), ∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
      (θ₀ + 2 * Real.pi < θ →
        ds.u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I) < h (g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I))) ∧
      (θ < θ₀ →
        h (g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I)) < ds.u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I)) ∧
      (θ < θ₀ + 2 * Real.pi →
        h (g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I)) ≤ ds.u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I)) := by
    intro ρ hρ θ hθ
    have hρ_pos : 0 < ρ := hs_pos.trans_le hρ.1
    have hρ_g : ρ ∈ Ioo (s / 4) (R_loc / (2 * C₂)) := ⟨by linarith only [hρ.1, hs_pos], hρ.2.trans_lt hR_cap_lt⟩
    have hdom : (Real.log ρ : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
      ⟨by simp; exact Real.log_lt_log (by positivity) hρ_g.1,
       by simp; exact Real.log_lt_log hρ_pos hρ_g.2, by simp; exact hθ.1, by simp; exact hθ.2⟩
    have hproj : spatialGraphProjection 0 1 (ds.L_norm (Y (g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I)) - Y y)) =
        (ρ : ℂ) * Complex.exp ((θ : ℂ) * I) := by
      rw [ds.mg_norm.graph _ hdom]
      have hexp : Complex.exp ((Real.log ρ : ℂ) + (θ : ℂ) * I) = (ρ : ℂ) * Complex.exp ((θ : ℂ) * I) := by
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ_pos]
      apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph, hexp,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hz_norm : ‖spatialGraphProjection 0 1 (ds.L_norm (Y (g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I)) - Y y))‖ = ρ := by
      rw [hproj, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    obtain ⟨τ, hτ_mem, hz_eq, hsep_eq⟩ := hsep_eval ρ hρ _ hz_norm
    have hexp_eq : Complex.exp ((θ : ℂ) * I) = Complex.exp (((θ₀ + Real.pi + τ : ℝ) : ℂ) * I) :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hρ_pos.ne') (hproj.symm.trans hz_eq)
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have hdiff : θ - (θ₀ + Real.pi + τ) = (k : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im (show ((θ - (θ₀ + Real.pi + τ) : ℝ) : ℂ) * I =
          (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I by push_cast at hk ⊢; linear_combination hk)
      simpa using him
    have hfb := hform_bounds ρ hρ τ hτ_mem
    change (θ₀ + 2 * Real.pi < θ → ds.u_norm _ < thinSlabCappedSepPlane _ _ _ _ _) ∧
      (θ < θ₀ → thinSlabCappedSepPlane _ _ _ _ _ < ds.u_norm _) ∧
      (θ < θ₀ + 2 * Real.pi → thinSlabCappedSepPlane _ _ _ _ _ ≤ ds.u_norm _)
    rw [hsep_eq]
    refine ⟨fun hgt => ?_, fun hlt => ?_, fun hlt2 => ?_⟩
    · have hk_pos : 1 ≤ k := by
        by_contra hle; push Not at hle
        have hkr : (k : ℝ) ≤ 0 := by exact_mod_cast Int.le_of_lt_add_one (by omega : k < 1)
        nlinarith only [hdiff, hkr, hτ_mem.2, hgt, Real.pi_pos]
      let m : ℕ := k.toNat
      have hm_eq : (m : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ k by omega)
      have hθ_eq : θ = (θ₀ + Real.pi + τ) + (m : ℝ) * (2 * Real.pi) := by rw [hm_eq]; linarith only [hdiff]
      rcases lt_or_eq_of_le hτ_mem.2 with hτ_lt | rfl
      · rcases eq_or_lt_of_le (show 1 ≤ m by omega) with hm1 | hm2
        · have hθ_eq' : θ = θ₀ + Real.pi + τ + 2 * Real.pi := by rw [← hm1] at hθ_eq; simp at hθ_eq; linarith only [hθ_eq]
          rw [hθ_eq']; exact (hfb.2 hτ_lt).1
        · have hsub : θ = (θ₀ + Real.pi + τ + 2 * Real.pi) + ((m - 1 : ℕ) : ℝ) * (2 * Real.pi) := by
            have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ m)
            nlinarith only [hθ_eq, hcast, Real.pi_pos]
          have hdec := thinSlab_u_norm_iter_decr ds hs_pos (by omega : 1 ≤ m - 1) hρ_g
            ⟨by linarith only [hθ₀_lo, hτ_mem.1, Real.pi_pos], by nlinarith only [hθ₀_hi, hτ_lt, hN1, Real.pi_pos]⟩
            (hsub ▸ hθ)
          rw [← hsub] at hdec; exact hdec.trans (hfb.2 hτ_lt).1
      · rw [hfb.1 rfl]
        have hθ_eq' : θ = (θ₀ + 2 * Real.pi) + (m : ℝ) * (2 * Real.pi) := by linarith only [hθ_eq]
        have hdec := thinSlab_u_norm_iter_decr ds hs_pos (by omega : 1 ≤ m) hρ_g
          ⟨by linarith only [hθ₀_lo, Real.pi_pos], by nlinarith only [hθ₀_hi, hN1, Real.pi_pos]⟩ (hθ_eq' ▸ hθ)
        rwa [← hθ_eq'] at hdec
    · have hk_neg : k ≤ -1 := by
        by_contra hge; push Not at hge
        have hkr : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 0 ≤ k by omega)
        nlinarith only [hdiff, hkr, hτ_mem.1, hlt, Real.pi_pos]
      let m : ℕ := (-k).toNat
      have hm_eq : (m : ℝ) = -(k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -k by omega)
      have hbase_eq : θ₀ + Real.pi + τ = θ + (m : ℝ) * (2 * Real.pi) := by rw [hm_eq]; linarith only [hdiff]
      rcases lt_or_eq_of_le hτ_mem.2 with hτ_lt | rfl
      · have hdec := thinSlab_u_norm_iter_decr ds hs_pos (by omega : 1 ≤ m) hρ_g hθ
          (hbase_eq ▸ ⟨by linarith only [hθ₀_lo, hτ_mem.1, Real.pi_pos], by nlinarith only [hθ₀_hi, hτ_lt, hN1, Real.pi_pos]⟩)
        rw [← hbase_eq] at hdec; exact (hfb.2 hτ_lt).2.trans hdec
      · rw [hfb.1 rfl]
        have hbase_eq' : θ₀ + 2 * Real.pi = θ + (m : ℝ) * (2 * Real.pi) := by linarith only [hbase_eq]
        have hdec := thinSlab_u_norm_iter_decr ds hs_pos (by omega : 1 ≤ m) hρ_g hθ
          (hbase_eq' ▸ ⟨by linarith only [hθ₀_lo, Real.pi_pos], by nlinarith only [hθ₀_hi, hN1, Real.pi_pos]⟩)
        rwa [← hbase_eq'] at hdec
    · have hk_le : k ≤ 0 := by
        by_contra hgt; push Not at hgt
        have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
        nlinarith only [hdiff, hkr, hτ_mem.1, hlt2, Real.pi_pos]
      rcases eq_or_lt_of_le hk_le with rfl | hk_neg
      · simp at hdiff
        have hθ_eq : θ = θ₀ + Real.pi + τ := by linarith only [hdiff]
        rcases lt_or_eq_of_le hτ_mem.2 with hτ_lt | rfl
        · rw [hθ_eq]; exact (hfb.2 hτ_lt).2.le
        · rw [hfb.1 rfl, show θ = θ₀ + 2 * Real.pi by linarith only [hθ_eq]]
      · let m : ℕ := (-k).toNat
        have hm_eq : (m : ℝ) = -(k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -k by omega)
        have hbase_eq : θ₀ + Real.pi + τ = θ + (m : ℝ) * (2 * Real.pi) := by rw [hm_eq]; linarith only [hdiff]
        rcases lt_or_eq_of_le hτ_mem.2 with hτ_lt | rfl
        · have hdec := thinSlab_u_norm_iter_decr ds hs_pos (by omega : 1 ≤ m) hρ_g hθ
            (hbase_eq ▸ ⟨by linarith only [hθ₀_lo, hτ_mem.1, Real.pi_pos], by nlinarith only [hθ₀_hi, hτ_lt, hN1, Real.pi_pos]⟩)
          rw [← hbase_eq] at hdec; exact ((hfb.2 hτ_lt).2.trans hdec).le
        · rw [hfb.1 rfl]
          have hbase_eq' : θ₀ + 2 * Real.pi = θ + (m : ℝ) * (2 * Real.pi) := by linarith only [hbase_eq]
          have hdec := thinSlab_u_norm_iter_decr ds hs_pos (by omega : 1 ≤ m) hρ_g hθ
            (hbase_eq' ▸ ⟨by linarith only [hθ₀_lo, Real.pi_pos], by nlinarith only [hθ₀_hi, hN1, Real.pi_pos]⟩)
          rw [← hbase_eq'] at hdec; exact hdec.le
  refine ⟨?_, fun ρ hρ θ hθ => ⟨(hg_order ρ hρ θ hθ).1, (hg_order ρ hρ θ hθ).2.1⟩, ?_⟩
  -- Part 1: zero-set characterization via `thinSlab_band_point_eq_Ψ₂`
  · intro q hqV hgt4 hltR heq_h
    let P := ds.L_norm (Y q - Y y)
    let z := spatialGraphProjection 0 1 P
    set ρ := ‖z‖
    have hdist_sq : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ^ 2 = ρ ^ 2 + P 2 ^ 2 := by
      have hd : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) = ‖coordinateToEuclidean P‖ := by
        rw [orthogonal_coord_norm_eq ds.L_orth, map_sub, dist_eq_norm]
      rw [hd, ← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, star_trivial]
      simp only [dotProduct, Fin.sum_univ_three]
      have hz2 : ρ ^ 2 = P 0 ^ 2 + P 1 ^ 2 := by
        dsimp [ρ, z, spatialGraphProjection]; rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
      linarith only [hz2]
    have hρ_gt_s : s < ρ := by
      by_contra hle; push Not at hle
      have hrcl : max s (min ρ (R_loc / (4 * C₂))) = s := by
        rw [min_eq_left (hle.trans (by linarith only [hs_out4, hs_pos])), max_eq_left hle]
      have hχ_abs : |max 0 (min 1 ((2 * ρ - s) / s))| ≤ 1 := by
        rw [abs_of_nonneg (le_max_left _ _)]; exact max_le zero_le_one (min_le_left _ _)
      set τ := Complex.arg (z * Complex.exp (-(((θ₀ + Real.pi : ℝ) : ℂ) * I)))
      have hτ_mem : τ ∈ Ioc (-Real.pi) Real.pi := ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
      have hu1 := ds.height_s (θ₀ + Real.pi + τ + 2 * Real.pi)
        ⟨by linarith only [hθ₀_lo, hτ_mem.1, Real.pi_pos], by nlinarith only [hθ₀_hi, hτ_mem.2, hN1, Real.pi_pos]⟩
      have hu2 := ds.height_s (θ₀ + Real.pi + τ)
        ⟨by linarith only [hθ₀_lo, hτ_mem.1, Real.pi_pos], by nlinarith only [hθ₀_hi, hτ_mem.2, hN1, Real.pi_pos]⟩
      have hform_abs : |thinSlabSepFormula ds.u_norm θ₀ s τ| ≤ (175 / 100 : ℝ) * s := by
        dsimp [thinSlabSepFormula]
        set w₁ := (Real.pi - τ) / (2 * Real.pi); set w₂ := (τ + Real.pi) / (2 * Real.pi)
        have hw₁ : 0 ≤ w₁ := div_nonneg (by linarith only [hτ_mem.2]) (by positivity)
        have hw₂ : 0 ≤ w₂ := div_nonneg (by linarith only [hτ_mem.1]) (by positivity)
        have hsum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp [Real.pi_ne_zero]; ring
        have htri := abs_add_le (w₁ * ds.u_norm ((Real.log s : ℂ) + ((θ₀ + Real.pi + τ + 2 * Real.pi : ℝ) : ℂ) * I))
          (w₂ * ds.u_norm ((Real.log s : ℂ) + ((θ₀ + Real.pi + τ : ℝ) : ℂ) * I))
        rw [abs_mul, abs_mul, abs_of_nonneg hw₁, abs_of_nonneg hw₂] at htri
        have h1 := mul_le_mul_of_nonneg_left hu1 hw₁; have h2 := mul_le_mul_of_nonneg_left hu2 hw₂
        have h3 : w₁ * ((175 / 100 : ℝ) * s) + w₂ * ((175 / 100 : ℝ) * s) = (175 / 100 : ℝ) * s := by
          linear_combination ((175 / 100 : ℝ) * s) * hsum
        linarith only [htri, h1, h2, h3]
      have hP2_abs : |P 2| ≤ (175 / 100 : ℝ) * s := by
        change P 2 = thinSlabCappedSepPlane ds.u_norm s (R_loc / (4 * C₂)) θ₀ z at heq_h
        rw [heq_h]; dsimp only [thinSlabCappedSepPlane]
        change |max 0 (min 1 ((2 * ρ - s) / s)) * thinSlabSepFormula ds.u_norm θ₀ (max s (min ρ (R_loc / (4 * C₂)))) τ| ≤ _
        rw [hrcl, abs_mul]
        exact (mul_le_mul hχ_abs hform_abs (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hP2_sq : P 2 ^ 2 ≤ ((175 / 100 : ℝ) * s) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hP2_abs 2
      have hρ_sq : ρ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hle 2
      have h4_sq : (3 * s) ^ 2 < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ^ 2 :=
        sq_lt_sq' (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y q)) (y := coordinateToEuclidean (Y y)), hs_pos]) hgt4
      nlinarith only [hdist_sq, hP2_sq, hρ_sq, h4_sq, sq_pos_of_pos hs_pos]
    have hρ_lt_R : ρ < R_loc / (4 * C₂) := by
      have hlt_sq : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ^ 2 < (R_loc / (4 * C₂)) ^ 2 :=
        sq_lt_sq' (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y q)) (y := coordinateToEuclidean (Y y)),
          hR_cap_pos]) hltR
      nlinarith only [hdist_sq, hlt_sq, sq_nonneg (P 2), norm_nonneg z, hR_cap_pos]
    obtain ⟨τ, hτ_mem, hz_eq, hsep_eq⟩ := hsep_eval ρ ⟨hρ_gt_s.le, hρ_lt_R.le⟩ z rfl
    have hP2_eq : P 2 = thinSlabSepFormula ds.u_norm θ₀ ρ τ := by
      change P 2 = thinSlabCappedSepPlane ds.u_norm s (R_loc / (4 * C₂)) θ₀ z at heq_h; exact heq_h.trans hsep_eq
    have hfb := hform_bounds ρ ⟨hρ_gt_s.le, hρ_lt_R.le⟩ τ hτ_mem
    refine ⟨ρ, ⟨hρ_gt_s, hρ_lt_R⟩, ?_⟩
    rcases lt_or_eq_of_le hτ_mem.2 with hτ_lt | rfl
    · right
      set θ : ℝ := θ₀ + Real.pi + τ
      have hθ_Ioo : θ ∈ Ioo θ₀ (θ₀ + 2 * Real.pi) := ⟨by dsimp [θ]; linarith only [hτ_mem.1], by dsimp [θ]; linarith only [hτ_lt]⟩
      have hbt := hfb.2 hτ_lt
      exact ⟨θ, hθ_Ioo, thinSlab_band_point_eq_Ψ₂ hp hN hC₂ hscale ds hqV
        ⟨by linarith only [hρ_gt_s, hs_pos], hρ_lt_R.trans hR_cap_ext⟩
        ⟨by linarith only [hθ_Ioo.1, hθ₀_lo, Real.pi_pos], by linarith only [hθ_Ioo.2, hθ₀_hi, Real.pi_pos]⟩
        hz_eq (by change _ < P 2; rw [hP2_eq]; exact hbt.1) (by change P 2 < _; rw [hP2_eq]; exact hbt.2)⟩
    · left
      have hρ_pos : 0 < ρ := hs_pos.trans hρ_gt_s
      have hdom : (Real.log ρ : ℂ) + ((θ₀ + 2 * Real.pi : ℝ) : ℂ) * I ∈
          almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
        ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ_gt_s, hs_pos]),
         by simp; exact Real.log_lt_log hρ_pos (hρ_lt_R.trans hR_cap_lt),
         by simp; linarith only [hθ₀_lo, Real.pi_pos], by simp; nlinarith only [hθ₀_hi, hN1, Real.pi_pos]⟩
      apply hY_norm_emb.injective
      change P = ds.L_norm (Y (g.Ψ ((Real.log ρ : ℂ) + ((θ₀ + 2 * Real.pi : ℝ) : ℂ) * I)) - Y y)
      rw [ds.mg_norm.graph _ hdom]
      have hz_pi : z = (ρ : ℂ) * Complex.exp (((θ₀ + 2 * Real.pi : ℝ) : ℂ) * I) := by
        simpa [show θ₀ + Real.pi + Real.pi = θ₀ + 2 * Real.pi by ring] using hz_eq
      have hexp_pi : Complex.exp ((Real.log ρ : ℂ) + ((θ₀ + 2 * Real.pi : ℝ) : ℂ) * I) =
          (ρ : ℂ) * Complex.exp (((θ₀ + 2 * Real.pi : ℝ) : ℂ) * I) := by
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ_pos]
      have hre_proj : ∀ v : Fin 3 → ℝ, (spatialGraphProjection 0 1 v).re = v 0 := fun v => by simp [spatialGraphProjection]
      have him_proj : ∀ v : Fin 3 → ℝ, (spatialGraphProjection 0 1 v).im = v 1 := fun v => by simp [spatialGraphProjection]
      ext j; fin_cases j
      · have hre := congrArg Complex.re hz_pi
        dsimp only [z] at hre; rw [hre_proj] at hre
        change P 0 = (Complex.exp ((Real.log ρ : ℂ) + ((θ₀ + 2 * Real.pi : ℝ) : ℂ) * I)).re
        rw [hexp_pi]; exact hre
      · have him := congrArg Complex.im hz_pi
        dsimp only [z] at him; rw [him_proj] at him
        change P 1 = (Complex.exp ((Real.log ρ : ℂ) + ((θ₀ + 2 * Real.pi : ℝ) : ℂ) * I)).im
        rw [hexp_pi]; exact him
      · exact hP2_eq.trans (hfb.1 rfl)
  -- Part 3: strict ordering on `ds.Ψ₂` (15 lines from `hg_order`!)
  · intro ρ hρ θ hθ
    have hρ_pos : 0 < ρ := hs_pos.trans_le hρ.1
    have hα₂ := ds.α₂_eq
    have hw_ext : (Real.log ρ : ℂ) + (θ : ℂ) * I ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N :=
      ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos]),
       by simp; exact Real.log_lt_log hρ_pos (hρ.2.trans_lt hR_cap_ext),
       by simp; rw [hα₂] at hθ; linarith only [hθ.1, Real.pi_pos],
       by simp; rw [hα₂] at hθ; nlinarith only [hθ.2, hN2, Real.pi_pos]⟩
    have hbt := ds.Ψ₂_between_ext _ hw_ext
    have hstep_eq : (Real.log ρ : ℂ) + (θ : ℂ) * I + logarithmicGraphStep =
        (Real.log ρ : ℂ) + ((θ + 2 * Real.pi : ℝ) : ℂ) * I := by simp [logarithmicGraphStep]; ring
    rw [hstep_eq] at hbt
    have hθ1 : θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)) :=
      ⟨by rw [hα₂] at hθ; linarith only [hθ.1, Real.pi_pos], by rw [hα₂] at hθ; nlinarith only [hθ.2, hN2, hN1, Real.pi_pos]⟩
    have hθ2 : θ + 2 * Real.pi ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)) :=
      ⟨by rw [hα₂] at hθ; linarith only [hθ.1, Real.pi_pos], by rw [hα₂] at hθ; nlinarith only [hθ.2, hN2, hN1, Real.pi_pos]⟩
    have hdom1 : (Real.log ρ : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
      ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos]),
       by simp; exact Real.log_lt_log hρ_pos (hρ.2.trans_lt hR_cap_lt), by simp; exact hθ1.1, by simp; exact hθ1.2⟩
    have hdom2 : (Real.log ρ : ℂ) + ((θ + 2 * Real.pi : ℝ) : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
      ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos]),
       by simp; exact Real.log_lt_log hρ_pos (hρ.2.trans_lt hR_cap_lt), by simp; exact hθ2.1, by simp; exact hθ2.2⟩
    have hh_eq1 : h (ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I)) = h (g.Ψ ((Real.log ρ : ℂ) + (θ : ℂ) * I)) := by
      apply congrArg (thinSlabCappedSepPlane ds.u_norm s (R_loc / (4 * C₂)) θ₀)
      rw [ds.Ψ₂_graph_ext _ hw_ext, ds.mg_norm.graph _ hdom1]
      apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
    have hh_eq2 : h (ds.Ψ₂ ((Real.log ρ : ℂ) + (θ : ℂ) * I)) =
        h (g.Ψ ((Real.log ρ : ℂ) + ((θ + 2 * Real.pi : ℝ) : ℂ) * I)) := by
      apply congrArg (thinSlabCappedSepPlane ds.u_norm s (R_loc / (4 * C₂)) θ₀)
      rw [ds.Ψ₂_graph_ext _ hw_ext, ds.mg_norm.graph _ hdom2]
      have hexp : Complex.exp ((Real.log ρ : ℂ) + ((θ + 2 * Real.pi : ℝ) : ℂ) * I) =
          Complex.exp ((Real.log ρ : ℂ) + (θ : ℂ) * I) := by
        rw [show (Real.log ρ : ℂ) + ((θ + 2 * Real.pi : ℝ) : ℂ) * I =
            ((Real.log ρ : ℂ) + (θ : ℂ) * I) + 2 * Real.pi * I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      have hre_proj : ∀ v : Fin 3 → ℝ, (spatialGraphProjection 0 1 v).re = v 0 := fun v => by simp [spatialGraphProjection]
      have him_proj : ∀ v : Fin 3 → ℝ, (spatialGraphProjection 0 1 v).im = v 1 := fun v => by simp [spatialGraphProjection]
      apply Complex.ext
      · rw [hre_proj, hre_proj]; dsimp [logarithmicGraph]; rw [hexp]
      · rw [him_proj, him_proj]; dsimp [logarithmicGraph]; rw [hexp]
    exact ⟨fun hgt => by rw [hh_eq1]; exact hbt.2.trans ((hg_order ρ hρ θ hθ1).1 hgt),
           fun hlt => by rw [hh_eq2]; exact lt_of_le_of_lt ((hg_order ρ hρ _ hθ2).2.2 (by linarith only [hlt])) hbt.1⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_doubleSpiral_tight_height
#print axioms TwoAxisHelicoid.thinSlab_u_norm_iter_decr
#print axioms TwoAxisHelicoid.thinSlab_band_point_eq_Ψ₂
#print axioms TwoAxisHelicoid.thinSlab_cappedSep_continuous
#print axioms TwoAxisHelicoid.thinSlab_cappedSep_properties
