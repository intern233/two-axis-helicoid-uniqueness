import TwoAxisHelicoid.CM2Thm04Sectors
import TwoAxisHelicoid.MinimalNonpositiveCurvatureDisk
import TwoAxisHelicoid.AlmostFlatSubsectorScaleSector

/-!
# CM II Theorem 0.4, Steps 8b & 9a: Riccati comparison `(4.11)`, Gronwall ratio bound,
2D finite `ε`-net compactness, and Lipschitz 2D sector parametrization

Provides the quantitative analytical machinery bridging Steps 5–8 (`CM2Thm04Sectors`) and Step 9b:

* `cm2_riccati_log_deriv_upper`: 1D Riccati comparison (`f'' ≤ λ² f` on `[a, b]` with `f, f' > 0`
  implies `f'(b) / f(b) ≤ max (2 λ) (2 / (b - a))`), giving the upper bound of CM II `(4.11)`.
* `cm2_gronwall_jacobi_ratio`: 1D Gronwall bound (`f'' ≤ λ² f` and `f'(a) ≤ μ f(a)` implies
  `f(r) ≤ (1 + μ / λ) exp(λ (r - a)) f(a)`), controlling angular stretching across the sector.
* `cm2_sector_geodesic_curvature_and_ratio`: both sides of CM II `(4.11)`
  (`1 / (2 R₃) ≤ k_g ≤ C₄ / R₃`) and the uniform ratio bound `J(r, θ) ≤ C_lip * J(2 R₃, θ)`.
* `cm2_finite_net_lipschitz_maps_2d`: constructive finite `ε`-net pigeonhole extracting two
  `α`-close maps from any sufficiently large finite family of uniformly bounded, uniformly
  Lipschitz maps `[U_lo, U_hi] × [0, T_hi] → ℝ³`.
* `cm2_sector_arclength_map`: constructs the strictly increasing continuous arclength
  reparametrization `θ_of_t` of an angular sector at radius `2 R₃`, together with the uniform
  boundedness and Lipschitz estimate for the rescaled 2D sector map `Φ(u, t)`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
section CM2Thm04RiccatiNet

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ### 1D Riccati and Gronwall ODE comparisons -/

/-- **1D Riccati comparison**: if `f` is `C²` on `[a, b]` (`a < b`) with `f > 0`, `f' > 0`, and
`f'' ≤ λ² f` (`λ > 0`), then `f'(b) / f(b) ≤ max (2 * λ) (2 / (b - a))`. -/
theorem cm2_riccati_log_deriv_upper {f f' f'' : ℝ → ℝ} {a b lam : ℝ}
    (hab : a < b) (hlam : 0 < lam)
    (hdf : ∀ r ∈ Icc a b, HasDerivAt f (f' r) r)
    (hdf' : ∀ r ∈ Icc a b, HasDerivAt f' (f'' r) r)
    (hfpos : ∀ r ∈ Icc a b, 0 < f r)
    (hf'pos : ∀ r ∈ Icc a b, 0 < f' r)
    (hcurv : ∀ r ∈ Ioo a b, f'' r ≤ lam ^ 2 * f r) :
    f' b / f b ≤ max (2 * lam) (2 / (b - a)) := by
  let g : ℝ → ℝ := fun r => f' r / f r
  let g' : ℝ → ℝ := fun r => (f'' r * f r - f' r * f' r) / f r ^ 2
  have hgDeriv : ∀ r ∈ Icc a b, HasDerivAt g (g' r) r := fun r hr =>
    (hdf' r hr).div (hdf r hr) (hfpos r hr).ne'
  have hgCont : ContinuousOn g (Icc a b) :=
    fun r hr => (hgDeriv r hr).continuousAt.continuousWithinAt
  have hgPos : ∀ r ∈ Icc a b, 0 < g r := fun r hr => div_pos (hf'pos r hr) (hfpos r hr)
  have hg'le : ∀ r ∈ Ioo a b, g' r ≤ lam ^ 2 - g r ^ 2 := by
    intro r hr
    have hrIcc : r ∈ Icc a b := Ioo_subset_Icc_self hr
    have hf0 : 0 < f r := hfpos r hrIcc
    have hc := hcurv r hr
    have hmul : f'' r * f r ≤ lam ^ 2 * f r ^ 2 := by nlinarith
    have hsub : f'' r * f r - f' r * f' r ≤ lam ^ 2 * f r ^ 2 - f' r ^ 2 := by nlinarith
    have hdiv := div_le_div_of_nonneg_right hsub (sq_nonneg (f r))
    have hident : (lam ^ 2 * f r ^ 2 - f' r ^ 2) / f r ^ 2 = lam ^ 2 - g r ^ 2 := by
      dsimp only [g]
      field_simp [hf0.ne']
    exact hdiv.trans_eq hident
  by_contra hcontra
  have hgt : max (2 * lam) (2 / (b - a)) < g b := not_le.mp hcontra
  have hgtLam : 2 * lam < g b := lt_of_le_of_lt (le_max_left _ _) hgt
  have hgtInv : 2 / (b - a) < g b := lt_of_le_of_lt (le_max_right _ _) hgt
  by_cases hex : ∃ r₁ ∈ Icc a b, g r₁ ≤ 2 * lam
  · -- Case 1: `g` dips to `≤ 2 * lam`; take the last such point `r₀ < b`
    let S : Set ℝ := Icc a b ∩ g ⁻¹' Iic (2 * lam)
    have hSclosed : IsClosed S :=
      hgCont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hScomp : IsCompact S := isCompact_Icc.of_isClosed_subset hSclosed inter_subset_left
    obtain ⟨r₁, hr₁Icc, hr₁le⟩ := hex
    have hSne : S.Nonempty := ⟨r₁, hr₁Icc, hr₁le⟩
    have hr₀mem : sSup S ∈ S := hScomp.sSup_mem hSne
    set r₀ := sSup S with hr₀def
    have hr₀lt : r₀ < b := by
      rcases eq_or_lt_of_le hr₀mem.1.2 with heq | hlt
      · exfalso
        have h1 : g b ≤ 2 * lam := by rw [← heq]; exact hr₀mem.2
        linarith
      · exact hlt
    have hsub : Icc r₀ b ⊆ Icc a b := Icc_subset_Icc_left hr₀mem.1.1
    have hanti : AntitoneOn g (Icc r₀ b) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc r₀ b) (hgCont.mono hsub) ?_ ?_
      · intro r hr
        rw [interior_Icc] at hr
        exact (hgDeriv r (hsub (Ioo_subset_Icc_self hr))).differentiableAt.differentiableWithinAt
      · intro r hr
        rw [interior_Icc] at hr
        have hrIoo : r ∈ Ioo a b := ⟨lt_of_le_of_lt hr₀mem.1.1 hr.1, hr.2⟩
        rw [(hgDeriv r (Ioo_subset_Icc_self hrIoo)).deriv]
        have hgt_r : 2 * lam < g r := by
          by_contra hle
          have hrS : r ∈ S := ⟨Ioo_subset_Icc_self hrIoo, not_lt.mp hle⟩
          have hle_sup := le_csSup hScomp.bddAbove hrS
          linarith [hr.1]
        have h1 := hg'le r hrIoo
        nlinarith
    have hle_b : g b ≤ g r₀ := hanti ⟨le_rfl, hr₀lt.le⟩ ⟨hr₀lt.le, le_rfl⟩ hr₀lt.le
    have hle_r₀ : g r₀ ≤ 2 * lam := hr₀mem.2
    linarith
  · -- Case 2: `g > 2 * lam` everywhere on `[a, b]`; then `(1/g)' ≥ 3/4`
    push Not at hex
    let h : ℝ → ℝ := fun r => (g r)⁻¹ - (3 / 4) * r
    have hhDeriv : ∀ r ∈ Icc a b, HasDerivAt h (-(g' r) / g r ^ 2 - 3 / 4) r := fun r hr =>
      ((hgDeriv r hr).inv (hgPos r hr).ne').sub ((hasDerivAt_id r).const_mul (3 / 4) |>.congr_deriv (by ring))
    have hmono : MonotoneOn h (Icc a b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
        (fun r hr => (hhDeriv r hr).continuousAt.continuousWithinAt)
        (fun r hr => by
          rw [interior_Icc] at hr
          exact (hhDeriv r (Ioo_subset_Icc_self hr)).differentiableAt.differentiableWithinAt) ?_
      intro r hr
      rw [interior_Icc] at hr
      have hrIcc := Ioo_subset_Icc_self hr
      rw [(hhDeriv r hrIcc).deriv]
      have h1 := hg'le r hr
      have hgr : 2 * lam < g r := hex r hrIcc
      have hpos : 0 < g r ^ 2 := sq_pos_of_pos (hgPos r hrIcc)
      have hnum : 3 / 4 * g r ^ 2 ≤ -(g' r) := by nlinarith
      have hdiv : 3 / 4 ≤ -(g' r) / g r ^ 2 := by
        rw [le_div_iff₀ hpos]
        exact hnum
      linarith
    have hle := hmono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le
    dsimp only [h] at hle
    have hga : 0 < (g a)⁻¹ := inv_pos.mpr (hgPos a ⟨le_rfl, hab.le⟩)
    have hgb_inv : (b - a) / 2 < (g b)⁻¹ := by linarith
    have hgb_pos : 0 < g b := hgPos b ⟨hab.le, le_rfl⟩
    have hprod : 1 < (2 / (b - a)) * ((b - a) / 2) := by
      have hmul : (b - a) / 2 * g b < (g b)⁻¹ * g b := mul_lt_mul_of_pos_right hgb_inv hgb_pos
      rw [inv_mul_cancel₀ hgb_pos.ne'] at hmul
      have h2 : (b - a) / 2 * (2 / (b - a)) < (b - a) / 2 * g b :=
        mul_lt_mul_of_pos_left hgtInv (by linarith)
      have hba : (b - a) / 2 * (2 / (b - a)) = 1 := by field_simp [(sub_pos.mpr hab).ne']
      linarith
    have h1 : (2 / (b - a)) * ((b - a) / 2) = 1 := by field_simp [(sub_pos.mpr hab).ne']
    linarith

/-- **1D Gronwall ratio bound**: if `f` is `C²` on `[a, b]` (`a ≤ b`) with `f > 0`, `f' ≥ 0`,
`f'' ≤ λ² f` (`λ > 0`), and `f'(a) ≤ μ f(a)` (`μ ≥ 0`), then for all `r ∈ [a, b]`:
`f(r) ≤ (1 + μ / λ) * exp (λ * (r - a)) * f(a)`. -/
theorem cm2_gronwall_jacobi_ratio {f f' f'' : ℝ → ℝ} {a b lam mu : ℝ}
    (hab : a ≤ b) (hlam : 0 < lam) (_hmu : 0 ≤ mu)
    (hdf : ∀ r ∈ Icc a b, HasDerivAt f (f' r) r)
    (hdf' : ∀ r ∈ Icc a b, HasDerivAt f' (f'' r) r)
    (_hfpos : ∀ r ∈ Icc a b, 0 < f r)
    (hf'nn : ∀ r ∈ Icc a b, 0 ≤ f' r)
    (hcurv : ∀ r ∈ Ioo a b, f'' r ≤ lam ^ 2 * f r)
    (hinit : f' a ≤ mu * f a) :
    ∀ r ∈ Icc a b, f r ≤ (1 + mu / lam) * Real.exp (lam * (r - a)) * f a := by
  let E : ℝ → ℝ := fun r => (f' r + lam * f r) * Real.exp (-(lam * (r - a)))
  have hEderiv : ∀ r ∈ Icc a b,
      HasDerivAt E ((f'' r - lam ^ 2 * f r) * Real.exp (-(lam * (r - a)))) r := by
    intro r hr
    have h1 : HasDerivAt (fun s => f' s + lam * f s) (f'' r + lam * f' r) r :=
      (hdf' r hr).add ((hdf r hr).const_mul lam)
    have h2 : HasDerivAt (fun s => -(lam * (s - a))) (-lam) r := by
      have ha : HasDerivAt (fun s => (-lam) * (s - a)) (-lam * 1) r :=
        ((hasDerivAt_id r).sub_const a).const_mul (-lam)
      convert ha using 1
      · funext s; ring
      · ring
    have h3 : HasDerivAt (fun s => Real.exp (-(lam * (s - a))))
        (Real.exp (-(lam * (r - a))) * (-lam)) r := h2.exp
    convert h1.mul h3 using 1
    ring
  have hanti : AntitoneOn E (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun r hr => (hEderiv r hr).continuousAt.continuousWithinAt)
      (fun r hr => by
        rw [interior_Icc] at hr
        exact (hEderiv r (Ioo_subset_Icc_self hr)).differentiableAt.differentiableWithinAt) ?_
    intro r hr
    rw [interior_Icc] at hr
    rw [(hEderiv r (Ioo_subset_Icc_self hr)).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hcurv r hr]) (Real.exp_pos _).le
  intro r hr
  have hEr : E r ≤ E a := hanti ⟨le_rfl, hab⟩ hr hr.1
  have hEa : E a = f' a + lam * f a := by simp [E]
  rw [hEa] at hEr
  have hexp_pos : 0 < Real.exp (lam * (r - a)) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right hEr hexp_pos.le
  have hcancel : E r * Real.exp (lam * (r - a)) = f' r + lam * f r := by
    dsimp only [E]
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [hcancel] at hmul
  have h1 : lam * f r ≤ (mu + lam) * f a * Real.exp (lam * (r - a)) := by
    have h2 : f' a + lam * f a ≤ (mu + lam) * f a := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 hexp_pos.le
    linarith [hf'nn r hr]
  have hdiv : f r ≤ ((mu + lam) * f a * Real.exp (lam * (r - a))) / lam :=
    (le_div_iff₀' hlam).mpr h1
  refine hdiv.trans_eq ?_
  field_simp [hlam.ne']
  ring

/-! ### Step 8b (CM II (4.11)): Geodesic curvature bounds and uniform angular stretching -/

/-- Upper geodesic-curvature constant `C₄(C_curv)` for CM II `(4.11)`. -/
def cm2GeodesicCurvatureUpperConst (C_curv : ℝ) : ℝ :=
  max (2 * Real.sqrt (max C_curv 0 / 2 + 1)) 4

/-- Uniform angular stretching constant `C_lip(C_curv, B_hi)` bounding `J(r, θ) / J(2 R₃, θ)` for
`r ∈ [3/2 * R₃, B_hi * R₃]`. -/
def cm2SectorStretchConst (C_curv B_hi : ℝ) : ℝ :=
  (1 + cm2GeodesicCurvatureUpperConst C_curv / Real.sqrt (max C_curv 0 / 2 + 1)) *
    Real.exp (Real.sqrt (max C_curv 0 / 2 + 1) * max (B_hi - 2) 0)

theorem cm2SectorStretchConst_ge_one (C_curv B_hi : ℝ) :
    1 ≤ cm2SectorStretchConst C_curv B_hi := by
  unfold cm2SectorStretchConst cm2GeodesicCurvatureUpperConst
  have hlam : 0 < Real.sqrt (max C_curv 0 / 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have h1 : (1 : ℝ) ≤ 1 + max (2 * Real.sqrt (max C_curv 0 / 2 + 1)) 4 /
      Real.sqrt (max C_curv 0 / 2 + 1) := by
    have : 0 ≤ max (2 * Real.sqrt (max C_curv 0 / 2 + 1)) 4 / Real.sqrt (max C_curv 0 / 2 + 1) := by
      positivity
    linarith
  have h2 : (1 : ℝ) ≤ Real.exp (Real.sqrt (max C_curv 0 / 2 + 1) * max (B_hi - 2) 0) :=
    Real.one_le_exp (by positivity)
  exact one_le_mul_of_one_le_of_one_le h1 h2

/-- **Step 8b (CM II `(4.11)`) and uniform stretching ratio**: for a smooth planar Gauss metric `b`
with `0 ≤ -2 K ≤ C_curv / R₃²` along the radial segment `[3/2 * R₃, B_hi * R₃]` at angle `θ`:
1. `1 / (2 * R₃) ≤ ∂_r J(2 R₃, θ) / J(2 R₃, θ) ≤ cm2GeodesicCurvatureUpperConst C_curv / R₃`;
2. for every `r ∈ [3/2 * R₃, B_hi * R₃]`,
   `J(r, θ) ≤ cm2SectorStretchConst C_curv B_hi * J(2 R₃, θ)`. -/
theorem cm2_sector_geodesic_curvature_and_ratio {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (smoothB : ContDiff ℝ ∞ b)
    (symmetric : ∀ z u v, b z u v = b z v u)
    (positive : ∀ z v, v ≠ 0 → 0 < b z v v)
    (gauss : ∀ z v, b z z v = inner ℝ z v)
    (origin : ∀ u v, b 0 u v = inner ℝ u v)
    {R_ext R₃ B_hi C_curv : ℝ} (hR₃ : 0 < R₃) (hB : 2 ≤ B_hi) (hRhi : B_hi * R₃ ≤ R_ext)
    (nonposK : ∀ z ∈ ball (0 : ℂ) R_ext, 0 ≤ -2 * coefficientSectional b z 1 I)
    {θ : ℝ}
    (curvRay : ∀ r ∈ Ioo (3 / 2 * R₃) (B_hi * R₃),
      -2 * coefficientSectional b (polarCartesian (polarParameterCLM (r, θ))) 1 I ≤
        C_curv / R₃ ^ 2) :
    let J : ℝ → ℝ := fun r => signedPolarDensity b (polarParameterCLM (r, θ))
    let J' : ℝ → ℝ := fun r => radialPartial (signedPolarDensity b) (polarParameterCLM (r, θ))
    1 / (2 * R₃) ≤ J' (2 * R₃) / J (2 * R₃) ∧
      J' (2 * R₃) / J (2 * R₃) ≤ cm2GeodesicCurvatureUpperConst C_curv / R₃ ∧
      ∀ r ∈ Icc (3 / 2 * R₃) (B_hi * R₃), J r ≤ cm2SectorStretchConst C_curv B_hi * J (2 * R₃) := by
  intro J J'
  let J'' : ℝ → ℝ := fun r =>
    radialPartial (radialPartial (signedPolarDensity b)) (polarParameterCLM (r, θ))
  have hsmJ : ContDiff ℝ ∞ (signedPolarDensity b) := signedPolarDensity_smooth smoothB positive
  have hsmJ' : ContDiff ℝ ∞ (radialPartial (signedPolarDensity b)) := radialPartial_smooth hsmJ
  have hd_any : ∀ (k : ℂ → ℝ), ContDiff ℝ ∞ k → ∀ r,
      HasDerivAt (fun t : ℝ => k (polarParameterCLM (t, θ)))
        (radialPartial k (polarParameterCLM (r, θ))) r := by
    intro k hk r
    have hline : HasDerivAt (fun t : ℝ => polarParameterCLM (t, θ)) 1 r := by
      have h1 : (fun t : ℝ => polarParameterCLM (t, θ)) = fun t : ℝ => (t : ℂ) + (θ : ℂ) * I := by
        funext t; exact polarParameterCLM_apply t θ
      rw [h1]
      simpa using (Complex.ofRealCLM.hasFDerivAt (x := r)).hasDerivAt.add_const ((θ : ℂ) * I)
    exact ((hk.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt r hline
  have hdJ : ∀ r, HasDerivAt J (J' r) r := hd_any _ hsmJ
  have hdJ' : ∀ r, HasDerivAt J' (J'' r) r := hd_any _ hsmJ'
  have hconv := cm2_signedPolarDensity_convex_monotone smoothB symmetric positive gauss origin
    (by nlinarith : 0 ≤ R_ext) nonposK θ
  have h2R₃le : 2 * R₃ ≤ R_ext := by nlinarith
  have hJpos : ∀ r ∈ Icc (3 / 2 * R₃) (B_hi * R₃), 0 < J r := fun r hr => by
    have hrge : r ≤ J r := hconv.2.1 r ⟨by linarith [hr.1], hr.2.trans hRhi⟩
    linarith [hr.1]
  have hJ'pos : ∀ r ∈ Icc (3 / 2 * R₃) (B_hi * R₃), 0 < J' r := fun r hr => by
    have hge1 : 1 ≤ J' r := hconv.1 r ⟨by linarith [hr.1], hr.2.trans hRhi⟩
    linarith
  -- Lower bound `1 / (2 R₃) ≤ J'(2 R₃) / J(2 R₃)` from `r ↦ J(r)/r` nondecreasing:
  -- wait: `cm2_signedPolarDensity_convex_monotone` uses `g(r) = r J'(r) - J(r) ≥ 0`!
  -- Prove `J(2 R₃) ≤ 2 R₃ * J'(2 R₃)` cleanly via `hconv.2.2.2`
  have hlower : 1 / (2 * R₃) ≤ J' (2 * R₃) / J (2 * R₃) := by
    have hJ2pos : 0 < J (2 * R₃) := hJpos (2 * R₃) ⟨by linarith, by nlinarith⟩
    have hratio : ∀ r ∈ Ioo (0 : ℝ) (2 * R₃),
        J (2 * R₃) / (2 * R₃) ≤ (J (2 * R₃) - J r) / (2 * R₃ - r) := by
      intro r hr
      have hm := hconv.2.2.2 hr.1 hr.2.le h2R₃le
      have hsub : 0 < 2 * R₃ - r := by linarith [hr.2]
      rw [div_le_div_iff₀ (by positivity) hsub]
      have hmul := mul_le_mul_of_nonneg_left hm hr.1.le
      have hsimp : r * (2 * R₃ / r * J r) = 2 * R₃ * J r := by field_simp [hr.1.ne']
      rw [hsimp] at hmul
      nlinarith
    -- Pass to limit as `r → (2 R₃)⁻`: `(J (2 R₃) - J r) / (2 R₃ - r) → J' (2 R₃)`
    have htend : Tendsto (fun r => (J (2 * R₃) - J r) / (2 * R₃ - r)) (𝓝[<] (2 * R₃)) (𝓝 (J' (2 * R₃))) := by
      have h1 := hasDerivAt_iff_tendsto_slope.mp (hdJ (2 * R₃))
      refine (h1.mono_left (nhdsLT_le_nhdsNE (2 * R₃))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      simp only [slope_def_field]
      have hne : r - 2 * R₃ ≠ 0 := sub_ne_zero.mpr (ne_of_lt hr)
      have hne' : 2 * R₃ - r ≠ 0 := sub_ne_zero.mpr (ne_of_gt hr)
      field_simp [hne, hne']
      ring
    have hge : J (2 * R₃) / (2 * R₃) ≤ J' (2 * R₃) := by
      refine ge_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < 2 * R₃)] with r hr
      exact hratio r hr
    rw [div_le_iff₀ (by positivity)] at hge
    rw [div_le_div_iff₀ (by positivity) hJ2pos]
    linarith
  -- Second-derivative upper bound `J''(r) ≤ lam² * J(r)` on `(3/2 * R₃, B_hi * R₃)`
  set lam0 : ℝ := Real.sqrt (max C_curv 0 / 2 + 1) with hlam0def
  have hlam0pos : 0 < lam0 := Real.sqrt_pos.mpr (by positivity)
  set lam : ℝ := lam0 / R₃ with hlamdef
  have hlampos : 0 < lam := div_pos hlam0pos hR₃
  have hlam_sq : lam ^ 2 = (max C_curv 0 / 2 + 1) / R₃ ^ 2 := by
    rw [hlamdef, div_pow, hlam0def, Real.sq_sqrt (by positivity)]
  have hJ''le : ∀ r ∈ Ioo (3 / 2 * R₃) (B_hi * R₃), J'' r ≤ lam ^ 2 * J r := by
    intro r hr
    have hjac := gauss_metric_jacobi smoothB symmetric positive gauss origin
      (polarParameterCLM (r, θ)) (by simp; linarith [hr.1])
    have hc := curvRay r hr
    have hJnn : 0 ≤ J r := (hJpos r (Ioo_subset_Icc_self hr)).le
    have hbound : -2 * coefficientSectional b (polarCartesian (polarParameterCLM (r, θ))) 1 I ≤
        2 * lam ^ 2 := by
      rw [hlam_sq]
      have h1 : C_curv ≤ max C_curv 0 := le_max_left _ _
      have h2 : C_curv / R₃ ^ 2 ≤ (max C_curv 0 + 2) / R₃ ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg R₃)
      have h3 : 2 * ((max C_curv 0 / 2 + 1) / R₃ ^ 2) = (max C_curv 0 + 2) / R₃ ^ 2 := by ring
      linarith
    have hprod := mul_le_mul_of_nonneg_right hbound hJnn
    change J'' r ≤ lam ^ 2 * J r
    dsimp only [J, J''] at hjac hprod ⊢
    linarith
  -- Upper bound of `(4.11)` from `cm2_riccati_log_deriv_upper` on `[3/2 * R₃, 2 * R₃]`
  have hupper : J' (2 * R₃) / J (2 * R₃) ≤ cm2GeodesicCurvatureUpperConst C_curv / R₃ := by
    have hsub1 : Icc (3 / 2 * R₃) (2 * R₃) ⊆ Icc (3 / 2 * R₃) (B_hi * R₃) :=
      Icc_subset_Icc_right (by nlinarith)
    have hric := cm2_riccati_log_deriv_upper (a := 3 / 2 * R₃) (b := 2 * R₃) (lam := lam)
      (by linarith) hlampos (fun r _ => hdJ r) (fun r _ => hdJ' r)
      (fun r hr => hJpos r (hsub1 hr)) (fun r hr => hJ'pos r (hsub1 hr))
      (fun r hr => hJ''le r ⟨hr.1, lt_of_lt_of_le hr.2 (by nlinarith)⟩)
    refine hric.trans_eq ?_
    unfold cm2GeodesicCurvatureUpperConst
    rw [hlamdef, show 2 * R₃ - 3 / 2 * R₃ = R₃ / 2 by ring,
      show 2 / (R₃ / 2) = 4 / R₃ by field_simp [hR₃.ne']; ring,
      show 2 * (lam0 / R₃) = (2 * lam0) / R₃ by ring, max_div_div_right hR₃.le]
  -- Ratio bound on `[3/2 * R₃, B_hi * R₃]`
  refine ⟨hlower, hupper, ?_⟩
  intro r hr
  rcases le_or_gt r (2 * R₃) with hle | hgt
  · have hmono : J r ≤ J (2 * R₃) :=
      hconv.2.2.1 ⟨by linarith [hr.1], hr.2.trans hRhi⟩ ⟨by linarith, h2R₃le⟩ hle
    have hge1 : 1 ≤ cm2SectorStretchConst C_curv B_hi := cm2SectorStretchConst_ge_one C_curv B_hi
    have hJ2nn : 0 ≤ J (2 * R₃) := (hJpos (2 * R₃) ⟨by linarith, by nlinarith⟩).le
    calc J r ≤ 1 * J (2 * R₃) := by linarith
      _ ≤ cm2SectorStretchConst C_curv B_hi * J (2 * R₃) := mul_le_mul_of_nonneg_right hge1 hJ2nn
  · have hsub2 : Icc (2 * R₃) (B_hi * R₃) ⊆ Icc (3 / 2 * R₃) (B_hi * R₃) :=
      Icc_subset_Icc_left (by linarith)
    set mu : ℝ := cm2GeodesicCurvatureUpperConst C_curv / R₃ with hmudef
    have hmu0 : 0 ≤ mu := by
      rw [hmudef]; unfold cm2GeodesicCurvatureUpperConst; positivity
    have hinit : J' (2 * R₃) ≤ mu * J (2 * R₃) :=
      (div_le_iff₀ (hJpos (2 * R₃) ⟨by linarith, by nlinarith⟩)).mp hupper
    have hgron := cm2_gronwall_jacobi_ratio (a := 2 * R₃) (b := B_hi * R₃) (lam := lam) (mu := mu)
      (by nlinarith) hlampos hmu0 (fun t _ => hdJ t) (fun t _ => hdJ' t)
      (fun t ht => hJpos t (hsub2 ht)) (fun t ht => (hJ'pos t (hsub2 ht)).le)
      (fun t ht => hJ''le t ⟨by linarith [ht.1], ht.2⟩) hinit r ⟨hgt.le, hr.2⟩
    refine hgron.trans ?_
    have hdiv_eq : mu / lam = cm2GeodesicCurvatureUpperConst C_curv / lam0 := by
      rw [hmudef, hlamdef]; field_simp [hR₃.ne', hlam0pos.ne']
    have hexp_le : lam * (r - 2 * R₃) ≤ lam0 * max (B_hi - 2) 0 := by
      rw [hlamdef]
      have h1 : lam0 / R₃ * (r - 2 * R₃) = lam0 * ((r - 2 * R₃) / R₃) := by ring
      rw [h1]
      apply mul_le_mul_of_nonneg_left _ hlam0pos.le
      have h2 : (r - 2 * R₃) / R₃ ≤ B_hi - 2 := by
        rw [div_le_iff₀ hR₃]; linarith [hr.2]
      exact h2.trans (le_max_left _ _)
    have hJ2nn : 0 ≤ J (2 * R₃) := (hJpos (2 * R₃) ⟨by linarith, by nlinarith⟩).le
    have hC4nn : 0 ≤ cm2GeodesicCurvatureUpperConst C_curv := by
      unfold cm2GeodesicCurvatureUpperConst; positivity
    rw [hdiv_eq]
    unfold cm2SectorStretchConst
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)) hJ2nn

/-! ### Step 9a: Constructive 2D finite `ε`-net pigeonhole for Lipschitz maps into `ℝ³` -/

/-- Quantitative pigeonhole number `n₀` for the 2D Lipschitz `ε`-net. -/
def cm2FiniteNetCard (U_lo U_hi T_hi M_bd L_lip α : ℝ) : ℕ :=
  let Nu : ℕ := Nat.ceil (12 * L_lip * (U_hi - U_lo) / α) + 1
  let Nt : ℕ := Nat.ceil (12 * L_lip * T_hi / α) + 1
  let Q : ℕ := Nat.ceil (12 * M_bd / α) + 2
  (Q ^ 3) ^ ((Nu + 1) * (Nt + 1)) + 1

theorem cm2FiniteNetCard_pos (U_lo U_hi T_hi M_bd L_lip α : ℝ) :
    1 ≤ cm2FiniteNetCard U_lo U_hi T_hi M_bd L_lip α := by
  dsimp only [cm2FiniteNetCard]
  exact Nat.succ_le_succ (Nat.zero_le _)

/-- **Step 9a (2D finite `ε`-net pigeonhole)**: among any `n ≥ cm2FiniteNetCard ...` uniformly
bounded (`≤ M_bd`), uniformly `L_lip`-Lipschitz maps `[U_lo, U_hi] × [0, T_hi] → ℝ³`, there exist
two distinct indices `i₁ ≠ i₂` whose maps agree uniformly within `α` on the entire rectangle. -/
theorem cm2_finite_net_lipschitz_maps_2d {ι : Type*} [DecidableEq ι]
    {U_lo U_hi T_hi M_bd L_lip α : ℝ}
    (hU : U_lo < U_hi) (hT : 0 < T_hi) (hM : 0 < M_bd) (hL : 0 < L_lip) (hα : 0 < α)
    (G : Finset ι) (hcard : cm2FiniteNetCard U_lo U_hi T_hi M_bd L_lip α ≤ G.card)
    (Φ : ι → ℝ × ℝ → SurfaceEuclideanSpace)
    (hbdd : ∀ i ∈ G, ∀ p ∈ Icc U_lo U_hi ×ˢ Icc 0 T_hi, ‖Φ i p‖ ≤ M_bd)
    (hlip : ∀ i ∈ G, ∀ p ∈ Icc U_lo U_hi ×ˢ Icc 0 T_hi, ∀ q ∈ Icc U_lo U_hi ×ˢ Icc 0 T_hi,
      ‖Φ i p - Φ i q‖ ≤ L_lip * (|p.1 - q.1| + |p.2 - q.2|)) :
    ∃ i₁ ∈ G, ∃ i₂ ∈ G, i₁ ≠ i₂ ∧
      ∀ p ∈ Icc U_lo U_hi ×ˢ Icc 0 T_hi, ‖Φ i₁ p - Φ i₂ p‖ ≤ α := by
  classical
  set Nu : ℕ := Nat.ceil (12 * L_lip * (U_hi - U_lo) / α) + 1 with hNudef
  set Nt : ℕ := Nat.ceil (12 * L_lip * T_hi / α) + 1 with hNtdef
  set Q : ℕ := Nat.ceil (12 * M_bd / α) + 2 with hQdef
  have hNuPos : (0 : ℝ) < Nu := by rw [hNudef]; positivity
  have hNtPos : (0 : ℝ) < Nt := by rw [hNtdef]; positivity
  have hQPos : (0 : ℝ) < Q := by rw [hQdef]; positivity
  let hu : ℝ := (U_hi - U_lo) / Nu
  let ht : ℝ := T_hi / Nt
  let hq : ℝ := α / 6
  have hhuPos : 0 < hu := div_pos (sub_pos.mpr hU) hNuPos
  have hhtPos : 0 < ht := div_pos hT hNtPos
  have hhqPos : 0 < hq := by positivity
  have hLhu : L_lip * hu ≤ α / 12 := by
    have hceil : 12 * L_lip * (U_hi - U_lo) / α ≤ Nu := by
      have h1 := Nat.le_ceil (12 * L_lip * (U_hi - U_lo) / α)
      rw [hNudef]; push_cast; linarith
    have h2 := (div_le_iff₀ hα).mp hceil
    dsimp only [hu]
    rw [mul_div_assoc', div_le_iff₀ hNuPos]
    linarith
  have hLht : L_lip * ht ≤ α / 12 := by
    have hceil : 12 * L_lip * T_hi / α ≤ Nt := by
      have h1 := Nat.le_ceil (12 * L_lip * T_hi / α)
      rw [hNtdef]; push_cast; linarith
    have h2 := (div_le_iff₀ hα).mp hceil
    dsimp only [ht]
    rw [mul_div_assoc', div_le_iff₀ hNtPos]
    linarith
  -- Grid points
  let uGrid : Fin (Nu + 1) → ℝ := fun k => U_lo + (k.1 : ℝ) * hu
  let tGrid : Fin (Nt + 1) → ℝ := fun l => (l.1 : ℝ) * ht
  have huGridMem : ∀ k : Fin (Nu + 1), uGrid k ∈ Icc U_lo U_hi := fun k => by
    have hk : (k.1 : ℝ) ≤ Nu := by exact_mod_cast Nat.le_of_lt_succ k.2
    refine ⟨by dsimp only [uGrid]; linarith [mul_nonneg (Nat.cast_nonneg k.1) hhuPos.le], ?_⟩
    dsimp only [uGrid, hu]
    have : (k.1 : ℝ) * ((U_hi - U_lo) / Nu) ≤ (Nu : ℝ) * ((U_hi - U_lo) / Nu) :=
      mul_le_mul_of_nonneg_right hk hhuPos.le
    rw [mul_div_cancel₀ _ hNuPos.ne'] at this
    linarith
  have htGridMem : ∀ l : Fin (Nt + 1), tGrid l ∈ Icc (0 : ℝ) T_hi := fun l => by
    have hl : (l.1 : ℝ) ≤ Nt := by exact_mod_cast Nat.le_of_lt_succ l.2
    refine ⟨by dsimp only [tGrid]; positivity, ?_⟩
    dsimp only [tGrid, ht]
    have : (l.1 : ℝ) * (T_hi / Nt) ≤ (Nt : ℝ) * (T_hi / Nt) :=
      mul_le_mul_of_nonneg_right hl hhtPos.le
    rwa [mul_div_cancel₀ _ hNtPos.ne'] at this
  -- Coordinate quantization into `Fin Q`
  let binOf : ℝ → Fin Q := fun x =>
    ⟨min (Nat.floor ((x + M_bd) / hq)) (Q - 1), by omega⟩
  have hbinClose : ∀ x y : ℝ, -M_bd ≤ x → x ≤ M_bd → -M_bd ≤ y → y ≤ M_bd →
      binOf x = binOf y → |x - y| ≤ hq := by
    intro x y hx1 hx2 hy1 hy2 heq
    have hQbound : ∀ z : ℝ, -M_bd ≤ z → z ≤ M_bd → Nat.floor ((z + M_bd) / hq) ≤ Q - 1 := by
      intro z hz1 hz2
      have hdiv : (z + M_bd) / hq ≤ 12 * M_bd / α := by
        dsimp only [hq]
        have h1 : (z + M_bd) / (α / 6) = 6 * (z + M_bd) / α := by ring
        rw [h1]
        exact div_le_div_of_nonneg_right (by linarith) hα.le
      have hfl : (Nat.floor ((z + M_bd) / hq) : ℝ) ≤ (Q - 1 : ℕ) := by
        have h1 : (Nat.floor ((z + M_bd) / hq) : ℝ) ≤ (z + M_bd) / hq :=
          Nat.floor_le (div_nonneg (by linarith) hhqPos.le)
        have h2 : 12 * M_bd / α ≤ Nat.ceil (12 * M_bd / α) := Nat.le_ceil _
        have h3 : ((Q - 1 : ℕ) : ℝ) = (Nat.ceil (12 * M_bd / α) : ℝ) + 1 := by
          rw [hQdef]; push_cast; ring
        linarith
      exact_mod_cast hfl
    have heqVal : Nat.floor ((x + M_bd) / hq) = Nat.floor ((y + M_bd) / hq) := by
      have h1 := congrArg Fin.val heq
      dsimp only [binOf] at h1
      rwa [min_eq_left (hQbound x hx1 hx2), min_eq_left (hQbound y hy1 hy2)] at h1
    have hxlo : (Nat.floor ((x + M_bd) / hq) : ℝ) ≤ (x + M_bd) / hq :=
      Nat.floor_le (div_nonneg (by linarith) hhqPos.le)
    have hxhi : (x + M_bd) / hq < (Nat.floor ((x + M_bd) / hq) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hylo : (Nat.floor ((y + M_bd) / hq) : ℝ) ≤ (y + M_bd) / hq :=
      Nat.floor_le (div_nonneg (by linarith) hhqPos.le)
    have hyhi : (y + M_bd) / hq < (Nat.floor ((y + M_bd) / hq) : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [heqVal] at hxlo hxhi
    have hdiff : |(x + M_bd) / hq - (y + M_bd) / hq| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have hsimp : (x + M_bd) / hq - (y + M_bd) / hq = (x - y) / hq := by ring
    rw [hsimp, abs_div, abs_of_pos hhqPos, div_le_one hhqPos] at hdiff
    exact hdiff
  -- Signature map `G → (Fin (Nu + 1) × Fin (Nt + 1) → Fin 3 → Fin Q)`
  let sig : ι → (Fin (Nu + 1) × Fin (Nt + 1) → Fin 3 → Fin Q) :=
    fun i kl j => binOf (Φ i (uGrid kl.1, tGrid kl.2) j)
  have htargetCard : Fintype.card (Fin (Nu + 1) × Fin (Nt + 1) → Fin 3 → Fin Q) < G.card := by
    have hfc : Fintype.card (Fin (Nu + 1) × Fin (Nt + 1) → Fin 3 → Fin Q) =
        (Q ^ 3) ^ ((Nu + 1) * (Nt + 1)) := by
      simp [Fintype.card_prod, Fintype.card_fin]
    rw [hfc]
    have hc : (Q ^ 3) ^ ((Nu + 1) * (Nt + 1)) + 1 ≤ G.card := hcard
    omega
  obtain ⟨i₁, hi₁, i₂, hi₂, hne, hsigEq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (by simpa only [Finset.card_univ] using htargetCard) (f := sig)
      (fun _ _ => Finset.mem_univ _)
  refine ⟨i₁, hi₁, i₂, hi₂, hne, ?_⟩
  intro p hp
  -- Snap `p = (u, t)` to nearest left grid point `(uGrid k, tGrid l)`
  let kNat : ℕ := min (Nat.floor ((p.1 - U_lo) / hu)) Nu
  let lNat : ℕ := min (Nat.floor (p.2 / ht)) Nt
  let k : Fin (Nu + 1) := ⟨kNat, by omega⟩
  let l : Fin (Nt + 1) := ⟨lNat, by omega⟩
  have hku : |p.1 - uGrid k| ≤ hu := by
    have hdiv : (p.1 - U_lo) / hu ≤ Nu := by
      dsimp only [hu]
      rw [div_le_iff₀ (div_pos (sub_pos.mpr hU) hNuPos)]
      have : (Nu : ℝ) * ((U_hi - U_lo) / Nu) = U_hi - U_lo := mul_div_cancel₀ _ hNuPos.ne'
      linarith [hp.1.2]
    have hfl_le : Nat.floor ((p.1 - U_lo) / hu) ≤ Nu := by
      have h1 : (Nat.floor ((p.1 - U_lo) / hu) : ℝ) ≤ Nu :=
        (Nat.floor_le (div_nonneg (by linarith [hp.1.1]) hhuPos.le)).trans hdiv
      exact_mod_cast h1
    have hk_eq : k.1 = Nat.floor ((p.1 - U_lo) / hu) := min_eq_left hfl_le
    have h1 : (k.1 : ℝ) ≤ (p.1 - U_lo) / hu := by
      rw [hk_eq]; exact Nat.floor_le (div_nonneg (by linarith [hp.1.1]) hhuPos.le)
    have h2 : (p.1 - U_lo) / hu < (k.1 : ℝ) + 1 := by
      rw [hk_eq]; exact Nat.lt_floor_add_one _
    have h3 : (k.1 : ℝ) * hu ≤ p.1 - U_lo := (le_div_iff₀ hhuPos).mp h1
    have h4 : p.1 - U_lo < ((k.1 : ℝ) + 1) * hu := (div_lt_iff₀ hhuPos).mp h2
    dsimp only [uGrid]
    rw [abs_le]
    constructor <;> linarith
  have hlt : |p.2 - tGrid l| ≤ ht := by
    have hdiv : p.2 / ht ≤ Nt := by
      dsimp only [ht]
      rw [div_le_iff₀ (div_pos hT hNtPos)]
      have : (Nt : ℝ) * (T_hi / Nt) = T_hi := mul_div_cancel₀ _ hNtPos.ne'
      linarith [hp.2.2]
    have hfl_le : Nat.floor (p.2 / ht) ≤ Nt := by
      have h1 : (Nat.floor (p.2 / ht) : ℝ) ≤ Nt :=
        (Nat.floor_le (div_nonneg hp.2.1 hhtPos.le)).trans hdiv
      exact_mod_cast h1
    have hl_eq : l.1 = Nat.floor (p.2 / ht) := min_eq_left hfl_le
    have h1 : (l.1 : ℝ) ≤ p.2 / ht := by
      rw [hl_eq]; exact Nat.floor_le (div_nonneg hp.2.1 hhtPos.le)
    have h2 : p.2 / ht < (l.1 : ℝ) + 1 := by
      rw [hl_eq]; exact Nat.lt_floor_add_one _
    have h3 : (l.1 : ℝ) * ht ≤ p.2 := (le_div_iff₀ hhtPos).mp h1
    have h4 : p.2 < ((l.1 : ℝ) + 1) * ht := (div_lt_iff₀ hhtPos).mp h2
    dsimp only [tGrid]
    rw [abs_le]
    constructor <;> linarith
  -- Bound `‖Φ i₁ (uGrid k, tGrid l) - Φ i₂ (uGrid k, tGrid l)‖ ≤ α / 3`
  let gp : ℝ × ℝ := (uGrid k, tGrid l)
  have hgpMem : gp ∈ Icc U_lo U_hi ×ˢ Icc 0 T_hi := ⟨huGridMem k, htGridMem l⟩
  have hgridClose : ‖Φ i₁ gp - Φ i₂ gp‖ ≤ α / 3 := by
    have hcoord : ∀ j : Fin 3, |Φ i₁ gp j - Φ i₂ gp j| ≤ hq := by
      intro j
      have hbin : binOf (Φ i₁ gp j) = binOf (Φ i₂ gp j) :=
        congrFun (congrFun hsigEq (k, l)) j
      have hb1 : |Φ i₁ gp j| ≤ M_bd := by
        calc |Φ i₁ gp j| = ‖Φ i₁ gp j‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖Φ i₁ gp‖ := PiLp.norm_apply_le (Φ i₁ gp) j
          _ ≤ M_bd := hbdd i₁ hi₁ gp hgpMem
      have hb2 : |Φ i₂ gp j| ≤ M_bd := by
        calc |Φ i₂ gp j| = ‖Φ i₂ gp j‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖Φ i₂ gp‖ := PiLp.norm_apply_le (Φ i₂ gp) j
          _ ≤ M_bd := hbdd i₂ hi₂ gp hgpMem
      exact hbinClose _ _ (abs_le.mp hb1).1 (abs_le.mp hb1).2
        (abs_le.mp hb2).1 (abs_le.mp hb2).2 hbin
    have hsq : ‖Φ i₁ gp - Φ i₂ gp‖ ^ 2 ≤ (α / 3) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
      have h0 : (Φ i₁ gp 0 - Φ i₂ gp 0) ^ 2 ≤ hq ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord 0) 2
      have h1 : (Φ i₁ gp 1 - Φ i₂ gp 1) ^ 2 ≤ hq ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord 1) 2
      have h2 : (Φ i₁ gp 2 - Φ i₂ gp 2) ^ 2 ≤ hq ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord 2) 2
      dsimp only [hq] at h0 h1 h2
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have h1 : ‖Φ i₁ p - Φ i₁ gp‖ ≤ α / 6 := by
    have hl := hlip i₁ hi₁ p hp gp hgpMem
    have hsum : L_lip * (|p.1 - gp.1| + |p.2 - gp.2|) ≤ L_lip * hu + L_lip * ht := by
      have hadd := mul_le_mul_of_nonneg_left (add_le_add hku hlt) hL.le
      linarith
    linarith
  have h2 : ‖Φ i₂ gp - Φ i₂ p‖ ≤ α / 6 := by
    have hl := hlip i₂ hi₂ gp hgpMem p hp
    have hku' : |gp.1 - p.1| ≤ hu := by rw [abs_sub_comm]; exact hku
    have hlt' : |gp.2 - p.2| ≤ ht := by rw [abs_sub_comm]; exact hlt
    have hsum : L_lip * (|gp.1 - p.1| + |gp.2 - p.2|) ≤ L_lip * hu + L_lip * ht := by
      have hadd := mul_le_mul_of_nonneg_left (add_le_add hku' hlt') hL.le
      linarith
    linarith
  have hsplit : Φ i₁ p - Φ i₂ p =
      (Φ i₁ p - Φ i₁ gp) + (Φ i₁ gp - Φ i₂ gp) + (Φ i₂ gp - Φ i₂ p) := by abel
  rw [hsplit]
  have htri : ‖(Φ i₁ p - Φ i₁ gp) + (Φ i₁ gp - Φ i₂ gp) + (Φ i₂ gp - Φ i₂ p)‖ ≤
      ‖Φ i₁ p - Φ i₁ gp‖ + ‖Φ i₁ gp - Φ i₂ gp‖ + ‖Φ i₂ gp - Φ i₂ p‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-! ### Normalized arclength homeomorphism and Lipschitz 2D sector map -/

/-- **Normalized arclength homeomorphism** on `[a', c']`: for any continuous strictly positive
weight `J₀`, `τOf θ = (∫_{a'}^θ J₀) / (∫_{a'}^{c'} J₀)` admits a continuous inverse
`θOf : [0, 1] → [a', c']` mapping `(0, 1)` onto `(a', c')`. -/
theorem cm2_sector_arclength_homeo {J₀ : ℝ → ℝ} {a' c' : ℝ}
    (hac : a' < c') (hcont : Continuous J₀) (hpos : ∀ θ ∈ Icc a' c', 0 < J₀ θ) :
    let L : ℝ := ∫ φ in a'..c', J₀ φ
    let τOf : ℝ → ℝ := fun θ => (∫ φ in a'..θ, J₀ φ) / L
    0 < L ∧
      ∃ θOf : ℝ → ℝ,
        ContinuousOn θOf (Icc 0 1) ∧
        ContinuousOn τOf (Icc a' c') ∧
        MapsTo θOf (Icc 0 1) (Icc a' c') ∧
        MapsTo θOf (Ioo 0 1) (Ioo a' c') ∧
        MapsTo τOf (Icc a' c') (Icc 0 1) ∧
        MapsTo τOf (Ioo a' c') (Ioo 0 1) ∧
        (∀ τ ∈ Icc (0 : ℝ) 1, τOf (θOf τ) = τ) ∧
        (∀ θ ∈ Icc a' c', θOf (τOf θ) = θ) ∧
        (∀ τ ∈ Icc (0 : ℝ) 1, (∫ φ in a'..(θOf τ), J₀ φ) = τ * L) := by
  intro L τOf
  have hprim : ∀ θ, HasDerivAt (fun x => ∫ φ in a'..x, J₀ φ) (J₀ θ) θ := fun θ =>
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable a' θ)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 θ)) hcont.continuousAt
  have hScont : Continuous (fun x => ∫ φ in a'..x, J₀ φ) :=
    intervalIntegral.continuous_primitive (fun u v => hcont.intervalIntegrable u v) a'
  have hSstrict : StrictMonoOn (fun x => ∫ φ in a'..x, J₀ φ) (Icc a' c') :=
    strictMonoOn_of_deriv_pos (convex_Icc a' c') hScont.continuousOn fun θ hθ => by
      rw [interior_Icc] at hθ
      rw [(hprim θ).deriv]
      exact hpos θ (Ioo_subset_Icc_self hθ)
  have hLpos : 0 < L := by
    have h0 : (∫ φ in a'..a', J₀ φ) = 0 := intervalIntegral.integral_same
    have hlt := hSstrict (left_mem_Icc.mpr hac.le) (right_mem_Icc.mpr hac.le) hac
    linarith
  have hτCont : Continuous τOf := hScont.div_const L
  have hτStrict : StrictMonoOn τOf (Icc a' c') := fun x hx y hy hxy =>
    div_lt_div_of_pos_right (hSstrict hx hy hxy) hLpos
  have hτa : τOf a' = 0 := by simp [τOf]
  have hτc : τOf c' = 1 := by simp [τOf, L, div_self hLpos.ne']
  have hτMaps : MapsTo τOf (Icc a' c') (Icc 0 1) := fun θ hθ => by
    constructor
    · rw [← hτa]; exact hτStrict.monotoneOn (left_mem_Icc.mpr hac.le) hθ hθ.1
    · rw [← hτc]; exact hτStrict.monotoneOn hθ (right_mem_Icc.mpr hac.le) hθ.2
  have hτMapsOpen : MapsTo τOf (Ioo a' c') (Ioo 0 1) := fun θ hθ => by
    constructor
    · rw [← hτa]; exact hτStrict (left_mem_Icc.mpr hac.le) (Ioo_subset_Icc_self hθ) hθ.1
    · rw [← hτc]; exact hτStrict (Ioo_subset_Icc_self hθ) (right_mem_Icc.mpr hac.le) hθ.2
  -- Build the homeomorphism `Icc a' c' ≃ₜ Icc 0 1` via compactness
  let f : Icc a' c' → Icc (0 : ℝ) 1 := fun x => ⟨τOf x.1, hτMaps x.2⟩
  have hfCont : Continuous f :=
    (hτCont.comp continuous_subtype_val).subtype_mk (fun x => hτMaps x.2)
  have hfInj : Function.Injective f := by
    intro x y hxy
    have hval : τOf x.1 = τOf y.1 := congrArg Subtype.val hxy
    exact Subtype.ext (hτStrict.injOn x.2 y.2 hval)
  have hfSurj : Function.Surjective f := by
    intro ⟨y, hy⟩
    have hmem : y ∈ Icc (τOf a') (τOf c') := by rwa [hτa, hτc]
    obtain ⟨θ, hθ, hτθ⟩ := intermediate_value_Icc hac.le hτCont.continuousOn hmem
    exact ⟨⟨θ, hθ⟩, Subtype.ext hτθ⟩
  let h : Icc a' c' ≃ₜ Icc (0 : ℝ) 1 :=
    hfCont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hfInj, hfSurj⟩)
  let θOf : ℝ → ℝ := fun τ => if hτ : τ ∈ Icc (0 : ℝ) 1 then (h.symm ⟨τ, hτ⟩ : ℝ) else a'
  have hθMaps : MapsTo θOf (Icc 0 1) (Icc a' c') := fun τ hτ => by
    simp only [θOf, hτ, ↓reduceDIte]
    exact (h.symm ⟨τ, hτ⟩).2
  have hrightInv : ∀ τ ∈ Icc (0 : ℝ) 1, τOf (θOf τ) = τ := fun τ hτ => by
    simp only [θOf, hτ, ↓reduceDIte]
    have heq := h.apply_symm_apply ⟨τ, hτ⟩
    exact congrArg Subtype.val heq
  have hleftInv : ∀ θ ∈ Icc a' c', θOf (τOf θ) = θ := fun θ hθ => by
    have hmem := hτMaps hθ
    simp only [θOf, hmem, ↓reduceDIte]
    have heq := h.symm_apply_apply ⟨θ, hθ⟩
    exact congrArg Subtype.val heq
  have hθMapsOpen : MapsTo θOf (Ioo 0 1) (Ioo a' c') := fun τ hτ => by
    have hmem := hθMaps (Ioo_subset_Icc_self hτ)
    refine ⟨lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_⟩
    · intro heq
      have := hrightInv τ (Ioo_subset_Icc_self hτ)
      rw [← heq, hτa] at this
      linarith [hτ.1]
    · intro heq
      have := hrightInv τ (Ioo_subset_Icc_self hτ)
      rw [heq, hτc] at this
      linarith [hτ.2]
  have hθCont : ContinuousOn θOf (Icc 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcomp : (Icc (0 : ℝ) 1).domRestrict θOf = Subtype.val ∘ h.symm := by
      funext ⟨τ, hτ⟩
      simp only [Set.domRestrict_apply, θOf, hτ, ↓reduceDIte, Function.comp_apply]
    rw [hcomp]
    exact continuous_subtype_val.comp h.symm.continuous
  refine ⟨hLpos, θOf, hθCont, hτCont.continuousOn, hθMaps, hθMapsOpen, hτMaps, hτMapsOpen,
    hrightInv, hleftInv, ?_⟩
  intro τ hτ
  have h1 := hrightInv τ hτ
  dsimp only [τOf] at h1
  exact (div_eq_iff hLpos.ne').mp h1

/-- **Uniform boundedness and Lipschitz constant for the rescaled 2D sector map**:
given `J(r, θ) ≤ C_lip * J(2 R₃, θ)` on `[3/2 * R₃, B_hi * R₃] × [a', c']` and
`sectorArcLength b (2 R₃) a' c' ≤ M_arc * R₃`, the rescaled 2D map
`Φ(u, τ) = R₃⁻¹ • (Y(exp_p(u R₃ e^{i θOf τ})) - Y(p))` on `[3/2, B_hi] × [0, 1]`
is bounded by `B_hi` and `(max 1 (C_lip * M_arc))`-Lipschitz in `ℓ¹` norm. -/
theorem cm2_sector_rescaled_map_lipschitz
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (p : M) {R_ext R₃ B_hi a' c' C_lip M_arc : ℝ}
    (hRext : 0 < R_ext) (hR₃ : 0 < R₃) (hB : 2 ≤ B_hi) (hBR : B_hi * R₃ < R_ext)
    (hac : a' < c') (hClip : 0 ≤ C_lip) (_hMarc : 0 ≤ M_arc)
    (domain : ∀ z ∈ ball (0 : ℂ) (3 * R_ext), normalFrame g p z ∈ expDomain g p)
    (nonpositive : ∀ (q : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) q),
      g.inner q (riemannOp (LeviCivita g) q v Z Z) v ≤ 0)
    {θOf : ℝ → ℝ} (hθMaps : MapsTo θOf (Icc 0 1) (Icc a' c'))
    (hθArc : ∀ τ ∈ Icc (0 : ℝ) 1,
      sectorArcLength (radialMetricExtension (hadamardMetricCoefficients g p) R_ext) (2 * R₃) a'
        (θOf τ) =
      τ * sectorArcLength (radialMetricExtension (hadamardMetricCoefficients g p) R_ext) (2 * R₃)
        a' c')
    (hL2le : sectorArcLength (radialMetricExtension (hadamardMetricCoefficients g p) R_ext)
      (2 * R₃) a' c' ≤ M_arc * R₃)
    (hRatio : ∀ θ ∈ Icc a' c', ∀ r ∈ Icc (3 / 2 * R₃) (B_hi * R₃),
      signedPolarDensity (radialMetricExtension (hadamardMetricCoefficients g p) R_ext)
        (polarParameterCLM (r, θ)) ≤
      C_lip * signedPolarDensity (radialMetricExtension (hadamardMetricCoefficients g p) R_ext)
        (polarParameterCLM (2 * R₃, θ))) :
    let F : ℝ → ℝ → SurfaceEuclideanSpace := fun r θ =>
      coordinateToEuclidean (Y (framedExpMap g p (polarCartesian (polarParameterCLM (r, θ)))))
    let Φ : ℝ × ℝ → SurfaceEuclideanSpace := fun q =>
      R₃⁻¹ • (F (q.1 * R₃) (θOf q.2) - coordinateToEuclidean (Y p))
    (∀ q ∈ Icc (3 / 2) B_hi ×ˢ Icc (0 : ℝ) 1, ‖Φ q‖ ≤ B_hi) ∧
    (∀ q₁ ∈ Icc (3 / 2) B_hi ×ˢ Icc (0 : ℝ) 1, ∀ q₂ ∈ Icc (3 / 2) B_hi ×ˢ Icc (0 : ℝ) 1,
      ‖Φ q₁ - Φ q₂‖ ≤ max 1 (C_lip * M_arc) * (|q₁.1 - q₂.1| + |q₁.2 - q₂.2|)) := by
  intro F Φ
  let b := radialMetricExtension (hadamardMetricCoefficients g p) R_ext
  obtain ⟨smoothB, symmB, posB, gaussB, originB⟩ :=
    exponential_radial_extension_data g p hRext domain nonpositive
  have hsmoothYE : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) ∞ (coordinateToEuclidean ∘ Y) :=
    coordinateToEuclidean.contDiff.contMDiff.comp smoothY
  -- Speed identity along any `C¹` curve `z : ℝ → ℂ` in `ball 0 R_ext`
  have hcurveNorm : ∀ (z : ℝ → ℂ) (t : ℝ), z t ∈ ball (0 : ℂ) R_ext → DifferentiableAt ℝ z t →
      DifferentiableAt ℝ (fun s => coordinateToEuclidean (Y (framedExpMap g p (z s)))) t ∧
      ‖deriv (fun s => coordinateToEuclidean (Y (framedExpMap g p (z s)))) t‖ =
        Real.sqrt (b (z t) (deriv z t) (deriv z t)) := by
    intro z t hzt hdz
    have hdomZ : normalFrame g p (z t) ∈ expDomain g p :=
      domain _ (ball_subset_ball (by linarith) hzt)
    have hmdExp : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g p) (z t) :=
      (contMDiffAt_framedExpMap g p hdomZ).mdifferentiableAt (by simp)
    have hmdY : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace)
        (coordinateToEuclidean ∘ Y) (framedExpMap g p (z t)) :=
      (hsmoothYE _).mdifferentiableAt (by simp)
    have hmdComp : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,SurfaceEuclideanSpace)
        ((coordinateToEuclidean ∘ Y) ∘ framedExpMap g p ∘ z) t :=
      hmdY.comp t (hmdExp.comp t hdz.mdifferentiableAt)
    have hdiff : DifferentiableAt ℝ (fun s => coordinateToEuclidean (Y (framedExpMap g p (z s)))) t :=
      mdifferentiableAt_iff_differentiableAt.mp hmdComp
    refine ⟨hdiff, ?_⟩
    let dz : TangentSpace 𝓘(ℝ,ℂ) (z t) := deriv z t
    have hchain : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,SurfaceEuclideanSpace)
        ((coordinateToEuclidean ∘ Y) ∘ framedExpMap g p ∘ z) t 1 =
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y)
          (framedExpMap g p (z t)) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g p) (z t) dz) := by
      have h1 := mfderiv_comp t hmdY (hmdExp.comp t hdz.mdifferentiableAt)
      have h2 := mfderiv_comp t hmdExp hdz.mdifferentiableAt
      have h3 : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) z t 1 = dz := by
        rw [mfderiv_eq_fderiv]; rfl
      rw [h1, ContinuousLinearMap.comp_apply, h2, ContinuousLinearMap.comp_apply, h3]
      rfl
    have hderEq : deriv (fun s => coordinateToEuclidean (Y (framedExpMap g p (z s)))) t =
        mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,SurfaceEuclideanSpace)
          ((coordinateToEuclidean ∘ Y) ∘ framedExpMap g p ∘ z) t 1 := by
      rw [mfderiv_eq_fderiv]; rfl
    have hsq : ‖deriv (fun s => coordinateToEuclidean (Y (framedExpMap g p (z s)))) t‖ ^ 2 =
        b (z t) (deriv z t) (deriv z t) := by
      rw [← real_inner_self_eq_norm_sq, hderEq, hchain]
      have hiso := isometric (framedExpMap g p (z t))
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g p) (z t) dz)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (framedExpMap g p) (z t) dz)
      exact hiso.trans (by
        have hbz : b (z t) = hadamardMetricCoefficients g p (z t) :=
          radialMetricExtension_eq_on_inner _ hRext (mem_ball_zero_iff.mp hzt).le
        rw [hbz]
        rfl)
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  -- 1) Radial Lipschitz bound: `‖F r₁ θ - F r₂ θ‖ ≤ |r₁ - r₂|` for `r₁, r₂ ∈ [0, B_hi * R₃]`
  have hRadLip : ∀ θ : ℝ, ∀ r₁ ∈ Icc (0 : ℝ) (B_hi * R₃), ∀ r₂ ∈ Icc (0 : ℝ) (B_hi * R₃),
      ‖F r₁ θ - F r₂ θ‖ ≤ |r₁ - r₂| := by
    intro θ r₁ hr₁ r₂ hr₂
    let z : ℝ → ℂ := fun r => polarCartesian (polarParameterCLM (r, θ))
    have hzDiff : ∀ r, DifferentiableAt ℝ z r := fun r => by
      have hline : DifferentiableAt ℝ (fun t : ℝ => polarParameterCLM (t, θ)) r :=
        (polarParameterCLM.differentiableAt).comp r (differentiableAt_id.prodMk (differentiableAt_const θ))
      exact (polarCartesian_smooth.differentiable (by simp) _).comp r hline
    have hzDeriv : ∀ r, deriv z r =
        fderiv ℝ polarCartesian (polarParameterCLM (r, θ)) (polarParameterCLM (1, 0)) := fun r => by
      have hline : HasDerivAt (fun t : ℝ => polarParameterCLM (t, θ)) (polarParameterCLM (1, 0)) r := by
        have h1 : (fun t : ℝ => polarParameterCLM (t, θ)) = fun t : ℝ => (t : ℂ) + (θ : ℂ) * I := by
          funext t; exact polarParameterCLM_apply t θ
        rw [h1, polarParameterCLM_apply]
        simpa using (Complex.ofRealCLM.hasFDerivAt (x := r)).hasDerivAt.add_const ((θ : ℂ) * I)
      exact ((polarCartesian_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hline).deriv
    have hnorm1 : ∀ r ∈ Icc (0 : ℝ) (B_hi * R₃),
        DifferentiableAt ℝ (fun s => F s θ) r ∧ ‖deriv (fun s => F s θ) r‖ ≤ 1 := by
      intro r hr
      have hzr : z r ∈ ball (0 : ℂ) R_ext := by
        rw [mem_ball_zero_iff]
        dsimp only [z]
        rw [polarCartesian_parameter_norm hr.1]
        exact lt_of_le_of_lt hr.2 hBR
      obtain ⟨hd, hnm⟩ := hcurveNorm z r hzr (hzDiff r)
      refine ⟨hd, ?_⟩
      rw [hnm, hzDeriv r]
      have hdiag := polarMetricPullback_eq_diagonal symmB posB gaussB originB (polarParameterCLM (r, θ))
      have hquad : b (z r) (fderiv ℝ polarCartesian (polarParameterCLM (r, θ)) (polarParameterCLM (1, 0)))
          (fderiv ℝ polarCartesian (polarParameterCLM (r, θ)) (polarParameterCLM (1, 0))) = 1 := by
        change polarMetricPullback b (polarParameterCLM (r, θ)) (polarParameterCLM (1, 0))
          (polarParameterCLM (1, 0)) = 1
        rw [hdiag, polarDiagonalBilinear_apply]
        simp [polarParameterCLM_apply]
      rw [hquad, Real.sqrt_one]
    have hlip := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun r hr => (hnorm1 r hr).1) (fun r hr => (hnorm1 r hr).2)
      (convex_Icc (0 : ℝ) (B_hi * R₃)) hr₂ hr₁
    simpa only [one_mul, Real.norm_eq_abs] using hlip
  -- 2) Angular Lipschitz bound at fixed `r ∈ [3/2 * R₃, B_hi * R₃]`
  have hAngLip : ∀ r ∈ Icc (3 / 2 * R₃) (B_hi * R₃), ∀ τ₁ ∈ Icc (0 : ℝ) 1, ∀ τ₂ ∈ Icc (0 : ℝ) 1,
      ‖F r (θOf τ₁) - F r (θOf τ₂)‖ ≤ (C_lip * M_arc) * R₃ * |τ₁ - τ₂| := by
    intro r hr τ₁ hτ₁ τ₂ hτ₂
    let z : ℝ → ℂ := fun φ => polarCartesian (polarParameterCLM (r, φ))
    have hzDiff : ∀ φ, DifferentiableAt ℝ z φ := fun φ => by
      have hline : DifferentiableAt ℝ (fun t : ℝ => polarParameterCLM (r, t)) φ :=
        (polarParameterCLM.differentiableAt).comp φ ((differentiableAt_const r).prodMk differentiableAt_id)
      exact (polarCartesian_smooth.differentiable (by simp) _).comp φ hline
    have hzDeriv : ∀ φ, deriv z φ =
        fderiv ℝ polarCartesian (polarParameterCLM (r, φ)) (polarParameterCLM (0, 1)) := fun φ => by
      have hline : HasDerivAt (fun t : ℝ => polarParameterCLM (r, t)) (polarParameterCLM (0, 1)) φ := by
        have h1 : (fun t : ℝ => polarParameterCLM (r, t)) = fun t : ℝ => (r : ℂ) + (t : ℂ) * I := by
          funext t; exact polarParameterCLM_apply r t
        rw [h1, polarParameterCLM_apply]
        have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) (1 * I) φ :=
          (Complex.ofRealCLM.hasFDerivAt (x := φ)).hasDerivAt.mul_const I
        simpa using h2.const_add (r : ℂ)
      exact ((polarCartesian_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt φ hline).deriv
    have hball : ∀ φ, z φ ∈ ball (0 : ℂ) R_ext := fun φ => by
      rw [mem_ball_zero_iff]
      dsimp only [z]
      rw [polarCartesian_parameter_norm (by linarith [hr.1])]
      exact lt_of_le_of_lt hr.2 hBR
    have hnormJ : ∀ φ,
        DifferentiableAt ℝ (fun s => F r s) φ ∧
        ‖deriv (fun s => F r s) φ‖ = signedPolarDensity b (polarParameterCLM (r, φ)) := by
      intro φ
      obtain ⟨hd, hnm⟩ := hcurveNorm z φ (hball φ) (hzDiff φ)
      refine ⟨hd, ?_⟩
      rw [hnm, hzDeriv φ]
      have hdiag := polarMetricPullback_eq_diagonal symmB posB gaussB originB (polarParameterCLM (r, φ))
      have hquad : b (z φ) (fderiv ℝ polarCartesian (polarParameterCLM (r, φ)) (polarParameterCLM (0, 1)))
          (fderiv ℝ polarCartesian (polarParameterCLM (r, φ)) (polarParameterCLM (0, 1))) =
          signedPolarDensity b (polarParameterCLM (r, φ)) ^ 2 := by
        change polarMetricPullback b (polarParameterCLM (r, φ)) (polarParameterCLM (0, 1))
          (polarParameterCLM (0, 1)) = _
        rw [hdiag, polarDiagonalBilinear_apply]
        simp [polarParameterCLM_apply]
        rfl
      rw [hquad, Real.sqrt_sq (signedPolarDensity_parameter_nonneg b (by linarith [hr.1]) φ)]
    have hcontDer : Continuous (deriv (fun s => F r s)) := by
      have hsmF : ContDiff ℝ ∞ (fun s => F r s) := by
        have hsmZ : ContDiff ℝ ∞ z :=
          polarCartesian_smooth.comp (polarParameterCLM.contDiff.comp (contDiff_const.prodMk contDiff_id))
        rw [← contMDiff_iff_contDiff]
        intro φ
        have hdomZ : normalFrame g p (z φ) ∈ expDomain g p :=
          domain _ (ball_subset_ball (by linarith) (hball φ))
        exact (hsmoothYE _).comp φ ((contMDiffAt_framedExpMap g p hdomZ).comp φ (hsmZ.contMDiff _))
      exact (hsmF.continuous_deriv (by simp))
    have hftc : F r (θOf τ₁) - F r (θOf τ₂) = ∫ φ in (θOf τ₂)..(θOf τ₁), deriv (fun s => F r s) φ := by
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun φ _ => (hnormJ φ).1.hasDerivAt) (hcontDer.intervalIntegrable _ _)).symm
    have hcontJ : ∀ ρ : ℝ, Continuous (fun φ => signedPolarDensity b (polarParameterCLM (ρ, φ))) :=
      fun ρ => (signedPolarDensity_smooth smoothB posB).continuous.comp
        (polarParameterCLM.continuous.comp (continuous_const.prodMk continuous_id))
    have hJnn2 : ∀ φ, 0 ≤ signedPolarDensity b (polarParameterCLM (2 * R₃, φ)) :=
      fun φ => signedPolarDensity_parameter_nonneg b (by positivity) φ
    have hseg : ∀ u v : ℝ, u ∈ Icc a' c' → v ∈ Icc a' c' → u ≤ v →
        ‖∫ φ in u..v, deriv (fun s => F r s) φ‖ ≤
          C_lip * (∫ φ in u..v, signedPolarDensity b (polarParameterCLM (2 * R₃, φ))) := by
      intro u v hu hv huv
      calc ‖∫ φ in u..v, deriv (fun s => F r s) φ‖
          ≤ ∫ φ in u..v, ‖deriv (fun s => F r s) φ‖ :=
            intervalIntegral.norm_integral_le_integral_norm huv
        _ = ∫ φ in u..v, signedPolarDensity b (polarParameterCLM (r, φ)) :=
            intervalIntegral.integral_congr fun φ _ => (hnormJ φ).2
        _ ≤ ∫ φ in u..v, C_lip * signedPolarDensity b (polarParameterCLM (2 * R₃, φ)) :=
            intervalIntegral.integral_mono_on huv ((hcontJ r).intervalIntegrable u v)
              (((hcontJ (2 * R₃)).intervalIntegrable u v).const_mul C_lip) fun φ hφ =>
              hRatio φ ⟨hu.1.trans hφ.1, hφ.2.trans hv.2⟩ r hr
        _ = C_lip * ∫ φ in u..v, signedPolarDensity b (polarParameterCLM (2 * R₃, φ)) :=
            intervalIntegral.integral_const_mul C_lip _
    have hdiffArc : ∀ τa ∈ Icc (0 : ℝ) 1, ∀ τb ∈ Icc (0 : ℝ) 1,
        ∫ φ in (θOf τa)..(θOf τb), signedPolarDensity b (polarParameterCLM (2 * R₃, φ)) =
          (τb - τa) * sectorArcLength b (2 * R₃) a' c' := by
      intro τa hτa τb hτb
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hcontJ (2 * R₃)).intervalIntegrable a' (θOf τa))
        ((hcontJ (2 * R₃)).intervalIntegrable (θOf τa) (θOf τb))
      have ha := hθArc τa hτa
      have hb := hθArc τb hτb
      change ∫ φ in a'..(θOf τa), signedPolarDensity b (polarParameterCLM (2 * R₃, φ)) = _ at ha
      change ∫ φ in a'..(θOf τb), signedPolarDensity b (polarParameterCLM (2 * R₃, φ)) = _ at hb
      linarith
    have hL2nn : 0 ≤ sectorArcLength b (2 * R₃) a' c' :=
      intervalIntegral.integral_nonneg hac.le fun φ _ => hJnn2 φ
    rw [hftc]
    rcases le_total (θOf τ₂) (θOf τ₁) with hle | hle
    · have h1 := hseg (θOf τ₂) (θOf τ₁) (hθMaps hτ₂) (hθMaps hτ₁) hle
      rw [hdiffArc τ₂ hτ₂ τ₁ hτ₁] at h1
      have hposDiff : 0 ≤ (τ₁ - τ₂) * sectorArcLength b (2 * R₃) a' c' := by
        rw [← hdiffArc τ₂ hτ₂ τ₁ hτ₁]
        exact intervalIntegral.integral_nonneg hle fun φ _ => hJnn2 φ
      have habs : (τ₁ - τ₂) * sectorArcLength b (2 * R₃) a' c' ≤
          |τ₁ - τ₂| * (M_arc * R₃) := by
        calc (τ₁ - τ₂) * sectorArcLength b (2 * R₃) a' c'
            ≤ |τ₁ - τ₂| * sectorArcLength b (2 * R₃) a' c' :=
              mul_le_mul_of_nonneg_right (le_abs_self _) hL2nn
          _ ≤ |τ₁ - τ₂| * (M_arc * R₃) :=
              mul_le_mul_of_nonneg_left hL2le (abs_nonneg _)
      have h2 := mul_le_mul_of_nonneg_left habs hClip
      linarith
    · rw [intervalIntegral.integral_symm, norm_neg]
      have h1 := hseg (θOf τ₁) (θOf τ₂) (hθMaps hτ₁) (hθMaps hτ₂) hle
      rw [hdiffArc τ₁ hτ₁ τ₂ hτ₂] at h1
      have habs : (τ₂ - τ₁) * sectorArcLength b (2 * R₃) a' c' ≤
          |τ₁ - τ₂| * (M_arc * R₃) := by
        calc (τ₂ - τ₁) * sectorArcLength b (2 * R₃) a' c'
            ≤ |τ₂ - τ₁| * sectorArcLength b (2 * R₃) a' c' :=
              mul_le_mul_of_nonneg_right (le_abs_self _) hL2nn
          _ = |τ₁ - τ₂| * sectorArcLength b (2 * R₃) a' c' := by rw [abs_sub_comm]
          _ ≤ |τ₁ - τ₂| * (M_arc * R₃) :=
              mul_le_mul_of_nonneg_left hL2le (abs_nonneg _)
      have h2 := mul_le_mul_of_nonneg_left habs hClip
      linarith
  -- Combine radial and angular bounds into boundedness and Lipschitz of `Φ`
  constructor
  · intro q hq
    have hF0 : F 0 (θOf q.2) = coordinateToEuclidean (Y p) := by
      dsimp only [F]
      have hz0 : polarCartesian (polarParameterCLM (0, θOf q.2)) = 0 := by
        simp [polarCartesian, polarParameterCLM_apply]
      rw [hz0]
      change coordinateToEuclidean (Y (expMap g p (normalFrame g p 0))) = coordinateToEuclidean (Y p)
      rw [map_zero, expMap_zero]
    dsimp only [Φ]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR₃), ← hF0]
    have hrad := hRadLip (θOf q.2) (q.1 * R₃)
      ⟨by nlinarith [hq.1.1], mul_le_mul_of_nonneg_right hq.1.2 hR₃.le⟩
      0 ⟨le_rfl, by nlinarith⟩
    rw [sub_zero, abs_of_nonneg (by nlinarith [hq.1.1])] at hrad
    calc R₃⁻¹ * ‖F (q.1 * R₃) (θOf q.2) - F 0 (θOf q.2)‖
        ≤ R₃⁻¹ * (q.1 * R₃) := mul_le_mul_of_nonneg_left hrad (inv_nonneg.mpr hR₃.le)
      _ = q.1 := by field_simp [hR₃.ne']
      _ ≤ B_hi := hq.1.2
  · intro q₁ hq₁ q₂ hq₂
    dsimp only [Φ]
    have hsub : R₃⁻¹ • (F (q₁.1 * R₃) (θOf q₁.2) - coordinateToEuclidean (Y p)) -
        R₃⁻¹ • (F (q₂.1 * R₃) (θOf q₂.2) - coordinateToEuclidean (Y p)) =
        R₃⁻¹ • ((F (q₁.1 * R₃) (θOf q₁.2) - F (q₂.1 * R₃) (θOf q₁.2)) +
          (F (q₂.1 * R₃) (θOf q₁.2) - F (q₂.1 * R₃) (θOf q₂.2))) := by
      rw [← smul_sub]
      congr 1
      abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR₃)]
    have hrad := hRadLip (θOf q₁.2) (q₁.1 * R₃)
      ⟨by nlinarith [hq₁.1.1], mul_le_mul_of_nonneg_right hq₁.1.2 hR₃.le⟩
      (q₂.1 * R₃)
      ⟨by nlinarith [hq₂.1.1], mul_le_mul_of_nonneg_right hq₂.1.2 hR₃.le⟩
    have hrad' : ‖F (q₁.1 * R₃) (θOf q₁.2) - F (q₂.1 * R₃) (θOf q₁.2)‖ ≤ |q₁.1 - q₂.1| * R₃ := by
      refine hrad.trans_eq ?_
      rw [← sub_mul, abs_mul, abs_of_pos hR₃]
    have hang := hAngLip (q₂.1 * R₃)
      ⟨by nlinarith [hq₂.1.1], mul_le_mul_of_nonneg_right hq₂.1.2 hR₃.le⟩
      q₁.2 hq₁.2 q₂.2 hq₂.2
    have htri := norm_add_le (F (q₁.1 * R₃) (θOf q₁.2) - F (q₂.1 * R₃) (θOf q₁.2))
      (F (q₂.1 * R₃) (θOf q₁.2) - F (q₂.1 * R₃) (θOf q₂.2))
    have h1le : 1 ≤ max 1 (C_lip * M_arc) := le_max_left _ _
    have h2le : C_lip * M_arc ≤ max 1 (C_lip * M_arc) := le_max_right _ _
    have hsum : ‖F (q₁.1 * R₃) (θOf q₁.2) - F (q₂.1 * R₃) (θOf q₁.2)‖ +
        ‖F (q₂.1 * R₃) (θOf q₁.2) - F (q₂.1 * R₃) (θOf q₂.2)‖ ≤
        max 1 (C_lip * M_arc) * (|q₁.1 - q₂.1| + |q₁.2 - q₂.2|) * R₃ := by
      have ha : |q₁.1 - q₂.1| * R₃ ≤ max 1 (C_lip * M_arc) * |q₁.1 - q₂.1| * R₃ := by
        have hm := mul_le_mul_of_nonneg_right h1le (mul_nonneg (abs_nonneg (q₁.1 - q₂.1)) hR₃.le)
        linarith
      have hb : C_lip * M_arc * R₃ * |q₁.2 - q₂.2| ≤ max 1 (C_lip * M_arc) * |q₁.2 - q₂.2| * R₃ := by
        have hm := mul_le_mul_of_nonneg_right h2le (mul_nonneg (abs_nonneg (q₁.2 - q₂.2)) hR₃.le)
        linarith
      linarith
    calc R₃⁻¹ * ‖(F (q₁.1 * R₃) (θOf q₁.2) - F (q₂.1 * R₃) (θOf q₁.2)) +
            (F (q₂.1 * R₃) (θOf q₁.2) - F (q₂.1 * R₃) (θOf q₂.2))‖
        ≤ R₃⁻¹ * (max 1 (C_lip * M_arc) * (|q₁.1 - q₂.1| + |q₁.2 - q₂.2|) * R₃) :=
          mul_le_mul_of_nonneg_left (htri.trans hsum) (inv_nonneg.mpr hR₃.le)
      _ = max 1 (C_lip * M_arc) * (|q₁.1 - q₂.1| + |q₁.2 - q₂.2|) := by field_simp [hR₃.ne']

end CM2Thm04RiccatiNet
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm2_riccati_log_deriv_upper
#print axioms TwoAxisHelicoid.cm2_gronwall_jacobi_ratio
#print axioms TwoAxisHelicoid.cm2_sector_geodesic_curvature_and_ratio
#print axioms TwoAxisHelicoid.cm2_finite_net_lipschitz_maps_2d
#print axioms TwoAxisHelicoid.cm2_sector_arclength_homeo
#print axioms TwoAxisHelicoid.cm2_sector_rescaled_map_lipschitz
