import TwoAxisHelicoid.ThinSlabPropII13Sep
import TwoAxisHelicoid.ThinSlabPropII13CircleTwoArcs

/-!
# Thin-slab CM IV Prop II.1.3 radial sphere-exit graph helpers

Builds `rStar₁` and `rStar₂` via `thinSlab_sphere_radial_graph_arc` and provides the
strict radial monotonicity helper `thinSlab_radial_strict_mono_sq` for `ThinSlabPropII13DiskBase`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

theorem thinSlab_polar_hasDerivAt_of_mg
    {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    {L : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ : ℂ → M} {u : ℂ → ℝ}
    {r_in r_out α ε : ℝ} {N : ℕ}
    (hmg : AlmostFlatMultigraph Y (surfaceCurvatureScale Y) L Ψ u r_in r_out α N ε)
    (hε_nn : 0 ≤ ε) {ρ θ : ℝ} (hρ : 0 < ρ)
    (hw : (Real.log ρ : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion r_in r_out α N) :
    DifferentiableAt ℝ (fun r => u ((Real.log r : ℂ) + (θ : ℂ) * I)) ρ ∧
    |deriv (fun r => u ((Real.log r : ℂ) + (θ : ℂ) * I)) ρ| ≤ ε := by
  have hdu : DifferentiableAt ℝ u ((Real.log ρ : ℂ) + (θ : ℂ) * I) :=
    (hmg.smooth _ hw).differentiableAt (by simp)
  have hγd : HasDerivAt (fun r : ℝ => (Real.log r : ℂ) + (θ : ℂ) * I) ((ρ⁻¹ : ℝ) : ℂ) ρ := by
    have h1 : HasDerivAt (fun r : ℝ => (Real.log r : ℂ)) ((ρ⁻¹ : ℝ) : ℂ) ρ :=
      (Real.hasDerivAt_log hρ.ne').ofReal_comp
    simpa using h1.add_const ((θ : ℂ) * I)
  have hc : HasDerivAt (fun r : ℝ => u ((Real.log r : ℂ) + (θ : ℂ) * I))
      (ρ⁻¹ * (fderiv ℝ u ((Real.log ρ : ℂ) + (θ : ℂ) * I)) 1) ρ := by
    have h1 := hdu.hasFDerivAt.comp_hasDerivAt ρ hγd
    rw [show ((ρ⁻¹ : ℝ) : ℂ) = ρ⁻¹ • (1 : ℂ) by simp [Complex.real_smul], map_smul, smul_eq_mul] at h1
    exact h1
  refine ⟨hc.differentiableAt, ?_⟩
  rw [hc.deriv, abs_mul, abs_of_pos (inv_pos.mpr hρ)]
  have hgrad := hmg.gradient _ hw
  have hre : ((Real.log ρ : ℂ) + (θ : ℂ) * I).re = Real.log ρ := by simp
  rw [hre, show 2 * Real.log ρ = Real.log ρ + Real.log ρ by ring, Real.exp_add, Real.exp_log hρ] at hgrad
  have h1_sq : |(fderiv ℝ u ((Real.log ρ : ℂ) + (θ : ℂ) * I)) 1| ^ 2 ≤ (ε * ρ) ^ 2 := by
    rw [sq_abs]
    nlinarith only [hgrad, sq_nonneg ((fderiv ℝ u ((Real.log ρ : ℂ) + (θ : ℂ) * I)) I)]
  have h1 : |(fderiv ℝ u ((Real.log ρ : ℂ) + (θ : ℂ) * I)) 1| ≤ ε * ρ :=
    by nlinarith only [h1_sq, abs_nonneg ((fderiv ℝ u ((Real.log ρ : ℂ) + (θ : ℂ) * I)) 1),
      mul_nonneg hε_nn hρ.le]
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hρ).le
  have hrew : ρ⁻¹ * (ε * ρ) = ε := by field_simp [hρ.ne']
  linarith only [h2, hrew]

theorem thinSlab_radial_strict_mono_sq
    {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    {L : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ : ℂ → M} {u : ℂ → ℝ}
    {r_in r_out α ε : ℝ} {N : ℕ}
    (hmg : AlmostFlatMultigraph Y (surfaceCurvatureScale Y) L Ψ u r_in r_out α N ε)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 1000)
    {θ r₁ r₂ : ℝ} (hr₁_pos : 0 < r₁)
    (hdom : ∀ r ∈ Icc r₁ r₂, (Real.log r : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion r_in r_out α N)
    (hu4 : ∀ r ∈ Ioo r₁ r₂, |u ((Real.log r : ℂ) + (θ : ℂ) * I)| ≤ 4 * r) :
    StrictMonoOn (fun r => r ^ 2 + u ((Real.log r : ℂ) + (θ : ℂ) * I) ^ 2) (Icc r₁ r₂) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
  · refine (continuousOn_id.pow 2).add (ContinuousOn.pow (fun r hr => ?_) 2)
    have hrp : 0 < r := hr₁_pos.trans_le hr.1
    have harg : ContinuousAt (fun t : ℝ => (Real.log t : ℂ) + (θ : ℂ) * I) r :=
      (Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hrp.ne')).add continuousAt_const
    exact ((hmg.smooth _ (hdom r hr)).continuousAt.comp (f := fun t : ℝ => (Real.log t : ℂ) + (θ : ℂ) * I) harg).continuousWithinAt
  · rw [interior_Icc]; intro r hr
    have hrp : 0 < r := hr₁_pos.trans hr.1
    have hdw := thinSlab_polar_hasDerivAt_of_mg hmg hε_nn hrp (hdom r (Ioo_subset_Icc_self hr))
    have hd : HasDerivAt (fun t => t ^ 2 + u ((Real.log t : ℂ) + (θ : ℂ) * I) ^ 2)
        (2 * r + 2 * u ((Real.log r : ℂ) + (θ : ℂ) * I) *
          deriv (fun t => u ((Real.log t : ℂ) + (θ : ℂ) * I)) r) r := by
      have h1' : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
      have h2' := hdw.1.hasDerivAt.fun_pow 2
      exact h1'.fun_add (by simpa [mul_assoc] using h2')
    rw [hd.deriv]
    have hprod : |u ((Real.log r : ℂ) + (θ : ℂ) * I) *
        deriv (fun t => u ((Real.log t : ℂ) + (θ : ℂ) * I)) r| ≤ (4 * r) * ε := by
      rw [abs_mul]; exact mul_le_mul (hu4 r hr) hdw.2 (abs_nonneg _) (by positivity)
    nlinarith only [(abs_le.mp hprod).1, hε_le, hrp]

theorem thinSlab_build_rStar₁
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s) (hR_pos : 0 < R_loc)
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000)
    (hC₂ : 8 ≤ C₂) (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    (ds : ThinSlabDoubleSpiralData d g)
    {R_out : ℝ} (hR_out_mem : R_out ∈ Ioo (R_loc / (4 * C₂) - s) (R_loc / (4 * C₂) - s / 2)) :
    ∃ rStar₁ : ℝ → ℝ,
      ContinuousOn rStar₁ (Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi)) ∧
      (∀ θ ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi),
        rStar₁ θ ∈ Ioc ((4 / 5 : ℝ) * s) R_out ∧ rStar₁ θ < R_loc / (3 * C₂) ∧
        rStar₁ θ ^ 2 + ds.u_norm ((Real.log (rStar₁ θ) : ℂ) + (θ : ℂ) * I) ^ 2 = R_out ^ 2) ∧
      (∀ θ ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi),
        ∀ ρ ∈ Icc ((4 / 5 : ℝ) * s) (R_loc / (3 * C₂)),
          ρ ^ 2 + ds.u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I) ^ 2 < R_out ^ 2 ↔ ρ < rStar₁ θ) := by
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hs_out4 : 50 * s < R_loc / (4 * C₂) := by
    linarith only [hs_out, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hR_out_pos : 0 < R_out := by linarith only [hR_out_mem.1, hs_out4, hs_pos]
  have hR_out_gt48 : 48 * s < R_out := by linarith only [hR_out_mem.1, hs_out4, hs_pos]
  have hN24 : (24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have htight := (thinSlab_doubleSpiral_tight_height hp hε_pos hε_milli hN hC₂ hscale ds).1
  let θ₁_a := g.α + Real.pi
  let θ₁_b := g.α + 2 * Real.pi * (N : ℝ) - Real.pi
  have hR3_gt : R_out < R_loc / (3 * C₂) := by
    have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
    linarith only [hR_out_mem.2, hs_pos, hpos, show R_loc / (4 * C₂) = (1 / 4 : ℝ) * (R_loc / C₂) by ring,
      show R_loc / (3 * C₂) = (1 / 3 : ℝ) * (R_loc / C₂) by ring]
  have hR3_lt2 : R_loc / (3 * C₂) < R_loc / (2 * C₂) := by
    have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
    linarith only [hpos, show R_loc / (3 * C₂) = (1 / 3 : ℝ) * (R_loc / C₂) by ring,
      show R_loc / (2 * C₂) = (1 / 2 : ℝ) * (R_loc / C₂) by ring]
  have hdom₁ : ∀ p ∈ Icc ((4 / 5 : ℝ) * s) (R_loc / (3 * C₂)) ×ˢ Icc θ₁_a θ₁_b,
      (Real.log p.1 : ℂ) + (p.2 : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := fun p hp' =>
    ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hp'.1.1, hs_pos]),
     by simp; exact Real.log_lt_log (by linarith only [hp'.1.1, hs_pos]) (hp'.1.2.trans_lt hR3_lt2),
     by simp; dsimp [θ₁_a] at hp'; linarith only [hp'.2.1, Real.pi_pos],
     by simp; dsimp [θ₁_b] at hp'; linarith only [hp'.2.2, Real.pi_pos]⟩
  have hmg₁_self : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale (fun q => Y q - Y y))
      ds.L_norm g.Ψ ds.u_norm (s / 4) (R_loc / (2 * C₂)) g.α N ε := by
    refine ⟨ds.mg_norm.orthogonal, ds.mg_norm.continuous, ds.mg_norm.graph, ds.mg_norm.smooth,
      ds.mg_norm.minimal, ds.mg_norm.gradient, fun w hw => ?_⟩
    have hcurv := ds.mg_norm.curvature w hw
    have heq : (fun q => Y q - Y y) = fun q => (-Y y) + (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) (Y q) := by
      funext q; simp [sub_eq_add_neg, add_comm]
    rw [heq, thinSlab_surfaceCurvatureScale_orthogonal_affine _ (fun _ _ => rfl) (-Y y)]
    exact hcurv
  obtain ⟨rStar₁, hr₁_cont, hr₁_spec, hr₁_iff, -, -, -⟩ :=
    thinSlab_sphere_radial_graph_arc (r_lo := (4 / 5 : ℝ) * s) (r_hi := R_loc / (3 * C₂))
      (θ_a := θ₁_a) (θ_b := θ₁_b) (t := R_out) (by positivity)
      (by dsimp [θ₁_a, θ₁_b]; nlinarith only [hN24, Real.pi_pos]) hR_out_pos hR3_gt
      (u := fun x => ds.u_norm ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I))
      (fun p hp' => by
        have hρp : 0 < p.1 := by linarith only [hp'.1.1, hs_pos]
        have hlogc : ContinuousAt (fun q : ℝ × ℝ => Real.log q.1) p :=
          (Real.continuousAt_log hρp.ne').comp (f := Prod.fst) continuousAt_fst
        have harg : ContinuousAt (fun q : ℝ × ℝ => (Real.log q.1 : ℂ) + (q.2 : ℂ) * I) p :=
          (Complex.continuous_ofReal.continuousAt.comp hlogc).add
            ((Complex.continuous_ofReal.continuousAt.comp (f := Prod.snd) continuousAt_snd).mul continuousAt_const)
        exact ((ds.mg_norm.smooth _ (hdom₁ p hp')).continuousAt.comp (f := fun q : ℝ × ℝ => (Real.log q.1 : ℂ) + (q.2 : ℂ) * I) harg).continuousWithinAt)
      (fun θ hθ ρ hρ => (thinSlab_polar_hasDerivAt_of_mg hmg₁_self hε_pos.le (by linarith only [hρ.1, hs_pos])
        (hdom₁ (ρ, θ) ⟨Ioo_subset_Icc_self hρ, hθ⟩)).1)
      (fun θ hθ ρ hρ => (thinSlab_polar_hasDerivAt_of_mg hmg₁_self hε_pos.le (by linarith only [hρ.1, hs_pos])
        (hdom₁ (ρ, θ) ⟨Ioo_subset_Icc_self hρ, hθ⟩)).2.trans (by linarith only [hε_milli]))
      (fun ρ hρ θ hθ => by
        have hw1 := hdom₁ (ρ, θ) ⟨hρ, ⟨hθ.1, by linarith only [hθ.2, Real.pi_pos]⟩⟩
        have hw2 : (Real.log ρ : ℂ) + (θ : ℂ) * I + logarithmicGraphStep =
            (Real.log ρ : ℂ) + ((θ + 2 * Real.pi : ℝ) : ℂ) * I := by simp [logarithmicGraphStep]; ring
        have hw2_mem : (Real.log ρ : ℂ) + (θ : ℂ) * I + logarithmicGraphStep ∈
            almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
          rw [hw2]
          exact hdom₁ (ρ, θ + 2 * Real.pi) ⟨hρ, ⟨by linarith only [hθ.1, Real.pi_pos], by linarith only [hθ.2]⟩⟩
        have hstep := ds.sep_norm _ hw1 hw2_mem
        rwa [hw2] at hstep)
      (fun θ hθ => by
        have hu := ds.height_3s ((4 / 5 : ℝ) * s) ⟨by linarith only [hs_pos], by linarith only [hs_pos]⟩ θ
          ⟨by dsimp [θ₁_a] at hθ; linarith only [hθ.1, Real.pi_pos],
           by dsimp [θ₁_b] at hθ; linarith only [hθ.2, Real.pi_pos]⟩
        have hu_sq : ds.u_norm ((Real.log ((4 / 5 : ℝ) * s) : ℂ) + (θ : ℂ) * I) ^ 2 ≤ ((176 / 100 : ℝ) * s) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
        nlinarith only [hu_sq, hR_out_gt48, hs_pos])
      (fun ρ hρ θ hθ => by
        have hu := htight ρ ⟨by linarith only [hρ.1, hs_pos], hρ.2.trans_lt hR3_lt2⟩ θ
          ⟨by dsimp [θ₁_a] at hθ; linarith only [hθ.1, Real.pi_pos],
           by dsimp [θ₁_b] at hθ; linarith only [hθ.2, Real.pi_pos]⟩
        have h1 : |ρ - s| ≤ R_loc / (3 * C₂) := abs_le.mpr ⟨by linarith only [hρ.1, hR_out_gt48, hR3_gt, hs_pos],
          by linarith only [hρ.2, hs_pos]⟩
        have h2 : R_loc / (3 * C₂) ≤ 2 * R_out := by
          have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
          linarith only [hR_out_mem.1, hs_out4, hs_pos, hpos, show R_loc / (3 * C₂) = (1 / 3 : ℝ) * (R_loc / C₂) by ring,
            show R_loc / (4 * C₂) = (1 / 4 : ℝ) * (R_loc / C₂) by ring]
        linarith only [hu, h1, h2, hR_out_gt48, hs_pos])
      (fun ρ hρ θ hθ => by
        have hρp : 0 < ρ := by linarith only [hρ.1, hs_pos]
        have hu := ds.height_3ρ _ (hdom₁ (ρ, θ) ⟨hρ, hθ⟩)
          (by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
                Real.exp_log hρp]; linarith only [hρ.1, hs_pos])
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
          Real.exp_log hρp] at hu
        linarith only [hu, hρp])
  exact ⟨rStar₁, hr₁_cont, hr₁_spec, hr₁_iff⟩

theorem thinSlab_build_rStar₂
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000)
    (hC₂ : 8 ≤ C₂) (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    (ds : ThinSlabDoubleSpiralData d g)
    {R_out : ℝ} (hR_out_mem : R_out ∈ Ioo (R_loc / (4 * C₂) - s) (R_loc / (4 * C₂) - s / 2)) :
    ∃ rStar₂ : ℝ → ℝ,
      ContinuousOn rStar₂ (Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2)) ∧
      (∀ θ ∈ Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2),
        rStar₂ θ ∈ Ioc ((4 / 5 : ℝ) * s) R_out ∧ rStar₂ θ < R_loc / (4 * C₂) - s / 4 ∧
        rStar₂ θ ^ 2 + ds.u₂_norm ((Real.log (rStar₂ θ) : ℂ) + (θ : ℂ) * I) ^ 2 = R_out ^ 2) ∧
      (∀ θ ∈ Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2),
        ∀ ρ ∈ Icc ((4 / 5 : ℝ) * s) (R_loc / (4 * C₂) - s / 4),
          ρ ^ 2 + ds.u₂_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I) ^ 2 < R_out ^ 2 ↔ ρ < rStar₂ θ) := by
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hs_out4 : 50 * s < R_loc / (4 * C₂) := by
    linarith only [hs_out, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hR_out_pos : 0 < R_out := by linarith only [hR_out_mem.1, hs_out4, hs_pos]
  have hR_out_gt48 : 48 * s < R_out := by linarith only [hR_out_mem.1, hs_out4, hs_pos]
  have hN2 : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 1)
  have hN2_ge22 : (22 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (show 22 ≤ N - 2 by omega)
  have htight := (thinSlab_doubleSpiral_tight_height hp hε_pos hε_milli hN hC₂ hscale ds).2
  let θ₂_a := ds.α₂ + Real.pi / 2
  let θ₂_b := ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2
  let r_hi₂ := R_loc / (4 * C₂) - s / 4
  have hr_hi₂_lt : r_hi₂ < R_loc / (4 * C₂) := by dsimp [r_hi₂]; linarith only [hs_pos]
  have hR_out_lt₂ : R_out < r_hi₂ := by dsimp [r_hi₂]; linarith only [hR_out_mem.2, hs_pos]
  have hdom₂ : ∀ p ∈ Icc ((4 / 5 : ℝ) * s) r_hi₂ ×ˢ Icc θ₂_a θ₂_b,
      (Real.log p.1 : ℂ) + (p.2 : ℂ) * I ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) := fun p hp' =>
    ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hp'.1.1, hs_pos]),
     by simp; exact Real.log_lt_log (by linarith only [hp'.1.1, hs_pos]) (hp'.1.2.trans_lt hr_hi₂_lt),
     by simp; dsimp [θ₂_a] at hp'; linarith only [hp'.2.1, Real.pi_pos],
     by simp; dsimp [θ₂_b] at hp'; linarith only [hp'.2.2, Real.pi_pos]⟩
  have hreg₂_sub_ext : ∀ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2),
      w ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N := fun w hw => by
    have h1 : R_loc / (4 * C₂) < (7 / 24 : ℝ) * R_loc / C₂ := by
      have hpos : 0 < R_loc / (4 * C₂) := by linarith only [hs_out4, hs_pos]
      linarith only [hpos, show (7 / 24 : ℝ) * R_loc / C₂ = (7 / 6 : ℝ) * (R_loc / (4 * C₂)) by ring]
    exact ⟨(Real.log_lt_log (by positivity) (by linarith only [hs_pos])).trans hw.1,
           hw.2.1.trans (Real.log_lt_log (by linarith only [hs_out4, hs_pos]) h1),
           by rw [ds.α₂_eq] at hw; linarith only [hw.2.2.1, Real.pi_pos],
           by rw [ds.α₂_eq] at hw; nlinarith only [hw.2.2.2, hN2, Real.pi_pos]⟩
  have hmg₂_norm_self : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale (fun q => Y q - Y y))
      ds.L_norm ds.Ψ₂ ds.u₂_norm (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) (1 / 1000) := by
    have hbase : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) ds.L_norm
        ds.Ψ₂ ds.u₂_norm (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) (1 / 1000) := by
      rcases ds.choice with ⟨hff, hL, _⟩ | ⟨hft, hL, _⟩
      · rw [hL, ds.u₂_norm_eq.1 hff]; exact ds.mg₂
      · rw [hL, ds.u₂_norm_eq.2 hft]; exact almostFlatMultigraph_flip_sign ds.mg₂
    refine ⟨hbase.orthogonal, hbase.continuous, hbase.graph, hbase.smooth, hbase.minimal, hbase.gradient, fun w hw => ?_⟩
    have hcurv := hbase.curvature w hw
    have heq : (fun q => Y q - Y y) = fun q => (-Y y) + (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) (Y q) := by
      funext q; simp [sub_eq_add_neg, add_comm]
    rw [heq, thinSlab_surfaceCurvatureScale_orthogonal_affine _ (fun _ _ => rfl) (-Y y)]
    exact hcurv
  have htight₂ : ∀ ρ ∈ Icc ((4 / 5 : ℝ) * s) r_hi₂, ∀ θ ∈ Icc θ₂_a θ₂_b,
      |ds.u₂_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I)| ≤ (175 / 100 : ℝ) * s + (1 / 1000 : ℝ) * |ρ - s| := by
    intro ρ hρ θ hθ
    have hρp : 0 < ρ := by linarith only [hρ.1, hs_pos]
    have h := htight _ (hreg₂_sub_ext _ (hdom₂ (ρ, θ) ⟨hρ, hθ⟩))
    have hre : ((Real.log ρ : ℂ) + (θ : ℂ) * I).re = Real.log ρ := by simp
    rw [hre, Real.exp_log hρp] at h; exact h
  obtain ⟨rStar₂, hr₂_cont, hr₂_spec, hr₂_iff, -, -, -⟩ :=
    thinSlab_sphere_radial_graph_arc (r_lo := (4 / 5 : ℝ) * s) (r_hi := r_hi₂)
      (θ_a := θ₂_a) (θ_b := θ₂_b) (t := R_out) (by positivity)
      (by dsimp [θ₂_a, θ₂_b]; nlinarith only [hN2_ge22, Real.pi_pos]) hR_out_pos hR_out_lt₂
      (u := fun x => ds.u₂_norm ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I))
      (fun p hp' => by
        have hρp : 0 < p.1 := by linarith only [hp'.1.1, hs_pos]
        have hlogc : ContinuousAt (fun q : ℝ × ℝ => Real.log q.1) p :=
          (Real.continuousAt_log hρp.ne').comp (f := Prod.fst) continuousAt_fst
        have harg : ContinuousAt (fun q : ℝ × ℝ => (Real.log q.1 : ℂ) + (q.2 : ℂ) * I) p :=
          (Complex.continuous_ofReal.continuousAt.comp hlogc).add
            ((Complex.continuous_ofReal.continuousAt.comp (f := Prod.snd) continuousAt_snd).mul continuousAt_const)
        exact ((hmg₂_norm_self.smooth _ (hdom₂ p hp')).continuousAt.comp (f := fun q : ℝ × ℝ => (Real.log q.1 : ℂ) + (q.2 : ℂ) * I) harg).continuousWithinAt)
      (fun θ hθ ρ hρ => (thinSlab_polar_hasDerivAt_of_mg hmg₂_norm_self (by norm_num) (by linarith only [hρ.1, hs_pos])
        (hdom₂ (ρ, θ) ⟨Ioo_subset_Icc_self hρ, hθ⟩)).1)
      (fun θ hθ ρ hρ => (thinSlab_polar_hasDerivAt_of_mg hmg₂_norm_self (by norm_num) (by linarith only [hρ.1, hs_pos])
        (hdom₂ (ρ, θ) ⟨Ioo_subset_Icc_self hρ, hθ⟩)).2.trans (by norm_num))
      (fun ρ hρ θ hθ => by
        have hw1 := hreg₂_sub_ext _ (hdom₂ (ρ, θ) ⟨hρ, ⟨hθ.1, by linarith only [hθ.2, Real.pi_pos]⟩⟩)
        have hw2 := hreg₂_sub_ext _ (hdom₂ (ρ, θ + 2 * Real.pi) ⟨hρ, ⟨by linarith only [hθ.1, Real.pi_pos], by linarith only [hθ.2]⟩⟩)
        have hbt1 := (ds.Ψ₂_between_ext _ hw1).1
        have hbt2 := (ds.Ψ₂_between_ext _ hw2).2
        have hstep : (Real.log ρ : ℂ) + (θ : ℂ) * I + logarithmicGraphStep =
            (Real.log ρ : ℂ) + ((θ + 2 * Real.pi : ℝ) : ℂ) * I := by simp [logarithmicGraphStep]; ring
        rw [hstep] at hbt1
        exact hbt2.trans hbt1)
      (fun θ hθ => by
        have hu := htight₂ ((4 / 5 : ℝ) * s) ⟨le_rfl, by linarith only [hR_out_gt48, hR_out_lt₂, hs_pos]⟩ θ hθ
        have habs : |(4 / 5 : ℝ) * s - s| ≤ s := abs_le.mpr ⟨by linarith only [hs_pos], by linarith only [hs_pos]⟩
        have hu_le : |ds.u₂_norm ((Real.log ((4 / 5 : ℝ) * s) : ℂ) + (θ : ℂ) * I)| ≤ 2 * s := by
          linarith only [hu, habs, hs_pos]
        have hu_sq : ds.u₂_norm ((Real.log ((4 / 5 : ℝ) * s) : ℂ) + (θ : ℂ) * I) ^ 2 ≤ (2 * s) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu_le 2
        nlinarith only [hu_sq, hR_out_gt48, hs_pos])
      (fun ρ hρ θ hθ => by
        have hu := htight₂ ρ hρ θ hθ
        have h1 : |ρ - s| ≤ R_loc / (4 * C₂) := abs_le.mpr ⟨by linarith only [hρ.1, hs_out4, hs_pos],
          by linarith only [hρ.2, hr_hi₂_lt, hs_pos]⟩
        linarith only [hu, h1, hR_out_mem.1, hR_out_gt48, hs_pos])
      (fun ρ hρ θ hθ => by
        have hρp : 0 < ρ := by linarith only [hρ.1, hs_pos]
        have hu := htight₂ ρ hρ θ hθ
        have h1 : |ρ - s| ≤ ρ + s := abs_le.mpr ⟨by linarith only [hρp, hs_pos], by linarith only [hρp, hs_pos]⟩
        linarith only [hu, h1, hρ.1, hs_pos])
  exact ⟨rStar₂, hr₂_cont, hr₂_spec, hr₂_iff⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_radial_strict_mono_sq
#print axioms TwoAxisHelicoid.thinSlab_build_rStar₁
#print axioms TwoAxisHelicoid.thinSlab_build_rStar₂
