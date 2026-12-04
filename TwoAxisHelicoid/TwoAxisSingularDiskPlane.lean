import TwoAxisHelicoid.PaperSingularLargeMultigraphs
import TwoAxisHelicoid.PaperUniformEndDisks
import TwoAxisHelicoid.MinimalSurfaceGenericRadii
import TwoAxisHelicoid.OneSidedDiskCurvature
import TwoAxisHelicoid.MinimalDiskShapeNorm
import TwoAxisHelicoid.MinimalSurfaceCurvatureScale
import TwoAxisHelicoid.AlmostFlatSubsectorSublinear
import TwoAxisHelicoid.ThinSlabStackingClopen

/-!
# Track A2-2: Anchored Singular Multigraphs & One-Sided Two-Sheet Regularity

Zero-`TraceData`, pure-axiom bridge between Track A1 (`OneSidedEmbeddedMinimalDiskEstimate`)
and blowdowns of a `PaperSurface`:

1. `paper_dilated_transverse_ball_disks`: dilated version of
   `paper_transverse_ball_closed_disks_outside_fixed_core` + Sard generic radii centered at an
   arbitrary ambient point `c : E3` (`a * B + 5 * r ≤ ‖c‖`).
2. `paper_singular_blowdown_large_multigraphs_anchored`: upgrade of
   `paper_singular_blowdown_large_multigraphs` retaining the CM I Theorem 0.3 height anchor
   (`∃ w₀, Real.exp w₀.re < η ∧ |u w₀| < η`), so the multigraph sheets pass arbitrarily close
   to the singular point `x₀`.
3. `blowdown_one_sided_regular_of_two_ordered_graphs`: given `OneSidedEmbeddedMinimalDiskEstimate`,
   if on a dilated surface `a • s` two disjoint smooth graphs `g₁ < g₂` over a horizontal disk of
   radius `4 * r₁` around `y` stay within `δ ≪ ε_OS * r₁` of a plane through `y`, then EVERY
   point `q` of `a • s` in `ball y (ε_OS * r₁ / 8)` has `surfaceCurvatureScale (a • s) q ≤ 2 / r₁`!
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid.Paper
open TwoAxisHelicoid
open Complex Set Metric Filter Topology Function Matrix InnerProductSpace
open scoped ContDiff Manifold RealInnerProductSpace

local notation "𝔼" => SurfaceEuclideanSpace

/-! ### Part 1: Dilated Transverse Ball Disks at Arbitrary Centers -/

/-- Transverse closed minimal disks centered at ANY ambient point `c : E3` outside the scaled
compact core `a * B + 5 * r ≤ ‖c‖` for any positive homothety `a > 0`. -/
theorem paper_dilated_transverse_ball_disks (s : PaperSurface) :
    ∃ B : ℝ, 0 < B ∧ ∀ a : ℝ, 0 < a → ∀ r : ℝ, 0 < r → ∀ c : 𝔼,
      a * B + 5 * r ≤ ‖c‖ →
      ∃ R ∈ Ioo (4 * r) (5 * r),
        let X := fun q => a • coordinateToEuclidean (s.position q)
        let Y := fun q => a • s.position q
        (∀ q : s.carrier, dist (X q) c = R →
          ∃ b : s.carrier, q ∈ (chartAt ℂ b).source ∧ ∃ v : ℂ,
            ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ b).symm) ((chartAt ℂ b) q) v),
              c - X q⟫ ≠ 0) ∧
        ∀ p : s.carrier, X p ∈ ball c R →
          let V := connectedComponentIn (X ⁻¹' ball c R) p
          (∀ q ∈ frontier V, X q ∈ sphere c R) ∧
          ∃ D : closedBall (0 : ℂ) 1 ≃ₜ closure V, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D z).1 ∈ V := by
  obtain ⟨B, Bp, cuts⟩ := paper_transverse_ball_closed_disks_outside_fixed_core s
    (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ))
  refine ⟨B, Bp, ?_⟩
  intro a ap r rp c far
  let c₀ : 𝔼 := a⁻¹ • c
  have hc₀_norm : B + 5 * (r / a) ≤ ‖c₀‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ap)]
    apply (mul_le_mul_iff_right₀ ap).mp
    have heq : a⁻¹ * ‖c‖ * a = ‖c‖ := by field_simp [ap.ne']
    have heq2 : (B + 5 * (r / a)) * a = a * B + 5 * r := by field_simp [ap.ne']
    linarith [far, heq, heq2]
  have : SecondCountableTopology s.carrier :=
    s.closedEmbedding.isInducing.secondCountableTopology
  obtain ⟨R₀, hR₀_bounds, htrans₀⟩ := minimal_surface_exists_regular_radius s.regular_charts
    s.minimal c₀ (show 0 ≤ 4 * (r / a) by positivity) (show 4 * (r / a) < 5 * (r / a) by
      have : 0 < r / a := div_pos rp ap; linarith)
  have hR₀_pos : 0 < R₀ := lt_trans (by positivity) hR₀_bounds.1
  have hR_bounds : a * R₀ ∈ Ioo (4 * r) (5 * r) := by
    constructor
    · have h := mul_lt_mul_of_pos_left hR₀_bounds.1 ap
      have : a * (4 * (r / a)) = 4 * r := by field_simp [ap.ne']
      linarith
    · have h := mul_lt_mul_of_pos_left hR₀_bounds.2 ap
      have : a * (5 * (r / a)) = 5 * r := by field_simp [ap.ne']
      linarith
  have hdist_eq (q : s.carrier) :
      dist (a • coordinateToEuclidean (s.position q)) c =
        a * dist (coordinateToEuclidean (s.position q)) c₀ := by
    have hc_eq : c = a • c₀ := by simp [c₀, smul_smul, mul_inv_cancel₀ ap.ne']
    conv_lhs => rw [hc_eq]
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ap, dist_eq_norm]
  have hsets : ((fun q => a • coordinateToEuclidean (s.position q)) ⁻¹' ball c (a * R₀)) =
      (coordinateToEuclidean ∘ s.position) ⁻¹' ball c₀ R₀ := by
    ext q
    simp only [mem_preimage, mem_ball, hdist_eq, mul_lt_mul_iff_right₀ ap, Function.comp_apply]
  refine ⟨a * R₀, hR_bounds, ?_, ?_⟩
  · intro q hq
    have hq₀ : dist (coordinateToEuclidean (s.position q)) c₀ = R₀ := by
      change dist (a • coordinateToEuclidean (s.position q)) c = a * R₀ at hq
      rw [hdist_eq] at hq
      exact mul_left_cancel₀ ap.ne' hq
    obtain ⟨b, hqb, v, hv⟩ := htrans₀ q hq₀
    refine ⟨b, hqb, v, ?_⟩
    have hcomp : (fun w => a • s.position w) ∘ (chartAt ℂ b).symm =
        (fun w => a • (s.position ∘ (chartAt ℂ b).symm) w) := rfl
    have hdiff : DifferentiableAt ℝ (s.position ∘ (chartAt ℂ b).symm) ((chartAt ℂ b) q) :=
      (s.regular_charts b _ ((chartAt ℂ b).map_source hqb)).1.differentiableAt (by simp)
    have hfd : fderiv ℝ ((fun w => a • s.position w) ∘ (chartAt ℂ b).symm) ((chartAt ℂ b) q) v =
        a • fderiv ℝ (s.position ∘ (chartAt ℂ b).symm) ((chartAt ℂ b) q) v := by
      rw [hcomp]
      have h1 : HasFDerivAt (fun w => a • (s.position ∘ (chartAt ℂ b).symm) w)
          (a • fderiv ℝ (s.position ∘ (chartAt ℂ b).symm) ((chartAt ℂ b) q)) ((chartAt ℂ b) q) :=
        (hdiff.hasFDerivAt).const_smul a
      rw [h1.fderiv]; rfl
    rw [hfd, map_smul]
    have hc_sub : c - a • coordinateToEuclidean (s.position q) =
        a • (c₀ - coordinateToEuclidean (s.position q)) := by
      rw [smul_sub]; simp [c₀, smul_smul, mul_inv_cancel₀ ap.ne']
    rw [hc_sub, inner_smul_left, inner_smul_right]
    simp only [conj_trivial, ne_eq, mul_eq_zero, not_or]
    exact ⟨ap.ne', ap.ne', hv⟩
  · intro p hp
    have hp₀ : coordinateToEuclidean (s.position p) ∈ ball c₀ R₀ := by
      have hp_pre : p ∈ (coordinateToEuclidean ∘ s.position) ⁻¹' ball c₀ R₀ :=
        hsets ▸ (show p ∈ (fun q => a • coordinateToEuclidean (s.position q)) ⁻¹' ball c (a * R₀) from hp)
      exact hp_pre
    obtain ⟨hedge₀, D, hD⟩ := cuts R₀ hR₀_pos c₀ (by linarith [hR₀_bounds.2, hc₀_norm]) htrans₀ p hp₀
    rw [hsets]
    refine ⟨?_, D, hD⟩
    intro q hq
    have hq₀ : coordinateToEuclidean (s.position q) ∈ sphere c₀ R₀ := hedge₀ q hq
    rw [mem_sphere] at hq₀ ⊢
    rw [hdist_eq, hq₀]

/-! ### Part 2: Anchored Singular Blowdown Multigraphs -/

set_option maxHeartbeats 800000 in
/-- Anchored version of `paper_singular_blowdown_large_multigraphs`: retains an inner point `w₀`
with `Real.exp w₀.re < η` and `|u w₀| < η`, so the sheets pass arbitrarily close to `x`. -/
theorem paper_uniform_anchored_singular_multigraph_radius (s : PaperSurface)
    (a : ℕ → ℝ) (positive : ∀ n, 0 < a n) (shrinks : Tendsto a atTop (𝓝 0))
    {ε : ℝ} {N : ℕ} (εp : 0 < ε) (Np : 0 < N) :
    ∃ c : ℝ, 0<c ∧ ∀ {x : 𝔼}, x≠0 →
      (∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p) →
    ∃ L : ℝ, 0 < L ∧ c*‖x‖≤L ∧ ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
      ∃ (p : s.carrier) (ρ₁ ρ₂ : ℝ)
        (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
        (Ψ : ℂ → s.carrier) (u : ℂ → ℝ) (α : ℝ),
        dist (a n • coordinateToEuclidean (s.position p)) x < η ∧
        0 < ρ₁ ∧ ρ₁ < η ∧ ρ₁ < ρ₂ ∧ L ≤ ρ₂ ∧
        AlmostFlatMultigraph (fun q => a n • s.position q - a n • s.position p)
          (surfaceCurvatureScale (fun q => a n • s.position q)) T Ψ u ρ₁ ρ₂ α N ε ∧
        InjOn Ψ (almostFlatLogRegion ρ₁ ρ₂ α N) ∧
        ∃ w₀ ∈ almostFlatLogRegion ρ₁ ρ₂ α N, Real.exp w₀.re < η ∧ |u w₀| < η := by
  obtain ⟨Ni, d, ω₁, εi, Ω, NNi, d1, ωd, εip, Ω1, extend⟩ :=
    cm1_theorem_0_3_of_propIII11 cm1_prop_III_1_1 N ε (by omega) εp
  have dp : 0 < d := lt_of_lt_of_le zero_lt_one d1
  have ωp : 1 < ω₁ := by linarith
  have Ωp : 0 < Ω := by linarith
  have Nip : 0 < Ni := lt_of_lt_of_le Np NNi
  obtain ⟨C, lo, hi, C1, _, _, _, initial⟩ := minimal_ball_disk_multigraph ωp εip Nip
  obtain ⟨B, Bp, disks⟩ := paper_dilated_centered_disks s
  refine ⟨4 / (20*Ω),by positivity,?_⟩
  intro x nonzero singular
  let t := ‖x‖ / 20
  have xp : 0 < ‖x‖ := norm_pos_iff.mpr nonzero
  have tp : 0 < t := by dsimp [t]; positivity
  refine ⟨4 * t / Ω, by positivity, le_of_eq ?_, ?_⟩
  · dsimp [t]; ring
  intro η ηp
  let M_anc : ℝ := 4 + εi * (ω₁ + 2 * Real.pi * (Ni : ℝ) * ω₁) + 2 * d + 1
  have hM_anc_pos : 0 < M_anc := by dsimp [M_anc]; positivity
  let δ := min (t / Ω) (min t (min (η / M_anc) (min (η / (d + 1)) η)))
  have δp : 0 < δ := by dsimp [δ]; positivity
  have δΩ : δ ≤ t / Ω := min_le_left _ _
  have δt : δ ≤ t := (min_le_right _ _).trans (min_le_left _ _)
  have δM : δ ≤ η / M_anc := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have δd : δ ≤ η / (d + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have δη : δ ≤ η :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have limit : Tendsto (fun n => a n * B) atTop (𝓝 0) := by simpa using shrinks.mul_const B
  have smallCore : ∀ᶠ n in atTop, a n * B < t := (tendsto_order.mp limit).2 _ tp
  have pairs := paper_singular_blowdown_curvature_pairs s a positive singular
    (lt_of_lt_of_le zero_lt_one C1) δp
  filter_upwards [smallCore, pairs] with n core pair
  obtain ⟨p, r₀, rp, rδ, near, value, control⟩ := pair
  let Y := fun q => a n • s.position q
  let X := coordinateToEuclidean ∘ Y
  have normlower : ‖x‖ - δ < ‖a n • coordinateToEuclidean (s.position p)‖ := by
    have normdiff := norm_sub_norm_le x (a n • coordinateToEuclidean (s.position p))
    rw [← dist_eq_norm, dist_comm] at normdiff
    linarith
  have far : a n * B + 5 * t ≤ ‖a n • coordinateToEuclidean (s.position p)‖ := by
    have xt : ‖x‖ = 20 * t := by dsimp [t]; ring
    nlinarith
  obtain ⟨R, bounds, pin, disk, transverse⟩ := disks (a n) (positive n) t tp p far
  let V := connectedComponentIn (X ⁻¹' ball (X p) R) p
  have regular (q : s.carrier) : RegularImmersionChart Y (chartAt ℂ q) := by
    simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts q) (positive n) 0
  have minimal (q : s.carrier) : coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm)
      ((chartAt ℂ q) q) = 0 := by
    simpa only [Y, Function.comp_def, sub_zero] using
      coordinate_minimal_dilation_translation (positive n).ne' 0 (s.minimal q)
  have embedding : IsClosedEmbedding Y :=
    (Homeomorph.smulOfNeZero (a n) (positive n).ne').isClosedEmbedding.comp s.closedEmbedding
  have Xeq : X = (fun q => a n • coordinateToEuclidean (s.position q)) := by
    funext q; exact map_smul _ _ _
  have disk' : ThinSlabVerticalDisk s.carrier (fun q => Y q - Y p) V (R / 2) 2 := by
    simpa only [V, Xeq, Y] using disk
  have pin' : p ∈ V := by simpa only [V, Xeq] using pin
  have curv (q : s.carrier) : surfaceCurvatureScale (fun q => Y q - Y p) q =
      surfaceCurvatureScale Y q := surfaceCurvatureScale_sub regular minimal p q
  have margin : 3 * r₀ < 2 * (R / 2) := by nlinarith [bounds.1]
  have val : 2 * surfaceCurvatureScale (fun q => Y q - Y p) p ^ 2 = C ^ 2 / r₀ ^ 2 := by
    rwa [curv]
  have ctrl (q : s.carrier) (_ : q ∈ V)
      (close : dist (coordinateToEuclidean (Y q - Y p)) 0 ≤ r₀) :
      surfaceCurvatureScale (fun q => Y q - Y p) q ≤
        2 * surfaceCurvatureScale (fun q => Y q - Y p) p := by
    rw [curv, curv]
    apply control q
    simpa only [Y, map_sub, map_smul, dist_zero_right, dist_eq_norm, sub_zero] using close
  obtain ⟨ρ, T, Ψ₀, u₀, α₀, ρp, ρsmall, _, graph₀, injective₀, maps₀, anchor⟩ :=
    initial s.carrier (fun q => Y q - Y p) V (R / 2) 2 disk' p r₀ pin' (sub_self _)
      rp margin val ctrl
  have graph₀' : AlmostFlatMultigraph (fun q => Y q - Y p) (surfaceCurvatureScale Y)
      T Ψ₀ u₀ ρ (ω₁ * ρ) α₀ Ni εi :=
    ⟨graph₀.orthogonal, graph₀.continuous, graph₀.graph, graph₀.smooth,
      graph₀.minimal, graph₀.gradient, fun w hw => by have h := graph₀.curvature w hw; rwa [curv] at h⟩
  have ρr : ρ < r₀ := by
    have h := (lt_div_iff₀ (by linarith : 0 < ω₁)).mp ρsmall
    nlinarith
  have outer : 2 * ω₁ * Ω * ρ < R := by
    have h := (lt_div_iff₀ (by linarith : 0 < ω₁)).mp ρsmall
    have hmul := mul_lt_mul_of_pos_left h (by positivity : 0 < 2 * Ω)
    have δΩ' := (le_div_iff₀ Ωp).mp δΩ
    nlinarith [bounds.1, mul_le_mul_of_nonneg_left rδ Ωp.le]
  have edge (q : s.carrier) (hq : q ∈ frontier V) : X q ∈ sphere (X p) R := by
    have h := disk'.frontierOnSphere q hq
    simpa only [X, Function.comp_apply, mem_sphere, dist_zero_right, map_sub, dist_eq_norm,
      sub_zero, show 2 * (R / 2) = R by ring] using h
  have trans (q : s.carrier) (hq : dist (X q) (X p) = R) :
      ∃ b : s.carrier, q ∈ (chartAt ℂ b).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ b).symm) ((chartAt ℂ b) q) v),
          X p - X q⟫ ≠ 0 := by
    simpa only [Xeq, Y] using transverse q (by simpa only [Xeq] using hq)
  have Rp : 0 < R := lt_trans (by positivity) bounds.1
  obtain ⟨Ψ, u, α, hα_lo, hα_hi, graph, _, injective, hagree⟩ :=
    extend s.carrier Y embedding regular minimal
      V p R ρ disk'.openV pin' Rp ρp disk'.closedDisk (connectedComponentIn_subset _ _) edge trans
      outer T Ψ₀ u₀ α₀ graph₀' (fun w hw => maps₀ hw) injective₀ anchor
  have innerOuter : d * ρ < R / Ω := by
    apply (lt_div_iff₀ Ωp).mpr
    have h := mul_le_mul_of_nonneg_right ωd (mul_nonneg Ωp.le ρp.le)
    nlinarith
  have smallInner : d * ρ < η := by
    have h1 : d * ρ < d * r₀ := mul_lt_mul_of_pos_left ρr dp
    have h2 : d * r₀ ≤ d * (δ / 4) := mul_le_mul_of_nonneg_left rδ dp.le
    have h3 : δ * (d + 1) ≤ η := (le_div_iff₀ (by linarith : 0 < d + 1)).mp δd
    have h4 : d * (δ / 4) ≤ δ * (d + 1) := by
      have : 0 ≤ d * δ := mul_nonneg dp.le δp.le
      linarith
    linarith
  -- Pick `w₁ = log (2 * d * ρ) + i * (α + π)` inside the overlap `(d * ρ, ω₁ * ρ)`.
  let w₁ : ℂ := (Real.log (2 * d * ρ) : ℂ) + ((α + Real.pi : ℝ) : ℂ) * I
  have hw₁_ov : w₁ ∈ almostFlatLogRegion (d * ρ) (ω₁ * ρ) α N := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Np
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [w₁, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
      exact Real.log_lt_log (by positivity) (by nlinarith [dp, ρp])
    · simp only [w₁, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
      exact Real.log_lt_log (by positivity) (by nlinarith [ωd, dp, ρp])
    · simp only [w₁, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
      linarith [Real.pi_pos]
    · simp only [w₁, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
      nlinarith [hN1, Real.pi_pos]
  have hw₁_reg : w₁ ∈ almostFlatLogRegion (d * ρ) (R / Ω) α N := by
    have hω_le : ω₁ * ρ < R / Ω := (lt_div_iff₀ Ωp).mpr (by linarith)
    exact ⟨hw₁_ov.1, hw₁_ov.2.1.trans (Real.log_lt_log (by positivity) hω_le), hw₁_ov.2.2⟩
  have hw₁_in0 : w₁ ∈ almostFlatLogRegion ρ (ω₁ * ρ) α₀ Ni := by
    refine ⟨(Real.log_le_log ρp (by nlinarith [d1, ρp])).trans_lt hw₁_ov.1, hw₁_ov.2.1,
      hα_lo.trans_lt hw₁_ov.2.2.1, hw₁_ov.2.2.2.trans_le hα_hi⟩
  -- Bound `|u w₁| = |u₀ w₁|` via the Lipschitz bound on `u₀` from `w₀` (in `anchor`) to `w₁`.
  obtain ⟨w₀, hw₀_mem, hu₀_w₀⟩ := anchor
  have hu₀_diff : |u₀ w₁ - u₀ w₀| ≤ εi * (ω₁ * ρ + 2 * Real.pi * (Ni : ℝ) * (ω₁ * ρ)) := by
    -- Move radially from `w₀` to `w_mid = ⟨w₁.re, w₀.im⟩`, then angularly to `w₁`
    let w_mid : ℂ := ⟨w₁.re, w₀.im⟩
    have hgrad_1 (w : ℂ) (hw : w ∈ almostFlatLogRegion ρ (ω₁ * ρ) α₀ Ni) :
        |fderiv ℝ u₀ w 1| ≤ εi * Real.exp w.re ∧ |fderiv ℝ u₀ w I| ≤ εi * Real.exp w.re := by
      have hg := graph₀'.gradient w hw
      have hexp := Real.exp_pos w.re
      have hsq : Real.exp (2 * w.re) = (Real.exp w.re) ^ 2 := by rw [← Real.exp_nat_mul]; simp
      rw [hsq] at hg
      constructor
      · have h1 : (fderiv ℝ u₀ w 1) ^ 2 ≤ (εi * Real.exp w.re) ^ 2 := by nlinarith [sq_nonneg (fderiv ℝ u₀ w I)]
        exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rwa [sq_abs])
      · have h1 : (fderiv ℝ u₀ w I) ^ 2 ≤ (εi * Real.exp w.re) ^ 2 := by nlinarith [sq_nonneg (fderiv ℝ u₀ w 1)]
        exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rwa [sq_abs])
    -- Radial MVT on `f₁(r) = u₀ (log r + i w₀.im)` between `exp w₀.re` and `exp w₁.re`
    have hrad : |u₀ w_mid - u₀ w₀| ≤ εi * (ω₁ * ρ) := by
      let r_a := min (Real.exp w₀.re) (Real.exp w₁.re)
      let r_b := max (Real.exp w₀.re) (Real.exp w₁.re)
      have hra_gt : ρ < r_a := lt_min ((Real.log_lt_iff_lt_exp ρp).mp hw₀_mem.1)
        ((Real.log_lt_iff_lt_exp ρp).mp hw₁_in0.1)
      have hrb_lt : r_b < ω₁ * ρ := max_lt ((Real.lt_log_iff_exp_lt (by positivity)).mp hw₀_mem.2.1)
        ((Real.lt_log_iff_exp_lt (by positivity)).mp hw₁_in0.2.1)
      let f₁ : ℝ → ℝ := fun r => u₀ ((Real.log r : ℂ) + (w₀.im : ℂ) * I)
      have hf₁_deriv : ∀ r ∈ Icc r_a r_b, HasDerivAt f₁
          (fderiv ℝ u₀ ((Real.log r : ℂ) + (w₀.im : ℂ) * I) 1 * r⁻¹) r := by
        intro r hr
        have hr_pos : 0 < r := lt_trans ρp (lt_of_lt_of_le hra_gt hr.1)
        have hmem : (Real.log r : ℂ) + (w₀.im : ℂ) * I ∈ almostFlatLogRegion ρ (ω₁ * ρ) α₀ Ni :=
          ⟨by simp [Real.log_lt_log ρp (lt_of_lt_of_le hra_gt hr.1)],
           by simp [Real.log_lt_log hr_pos (lt_of_le_of_lt hr.2 hrb_lt)],
           by simp [hw₀_mem.2.2.1], by simp [hw₀_mem.2.2.2]⟩
        have hpath : HasDerivAt (fun t : ℝ => (Real.log t : ℂ) + (w₀.im : ℂ) * I) (r⁻¹ : ℂ) r := by
          have h1 := (Real.hasDerivAt_log hr_pos.ne').ofReal_comp
          simpa using h1.add_const ((w₀.im : ℂ) * I)
        have hu_d := (graph₀'.smooth _ hmem).differentiableAt (by simp)
        have hcomp := hu_d.hasFDerivAt.comp_hasDerivAt r hpath
        have hval : fderiv ℝ u₀ ((Real.log r : ℂ) + (w₀.im : ℂ) * I) (r⁻¹ : ℂ) =
            fderiv ℝ u₀ ((Real.log r : ℂ) + (w₀.im : ℂ) * I) 1 * r⁻¹ := by
          rw [show (r⁻¹ : ℂ) = r⁻¹ • (1 : ℂ) by simp [Complex.real_smul], map_smul, smul_eq_mul, mul_comm]
        rwa [hval] at hcomp
      have hbound1 : ∀ r ∈ Icc r_a r_b, ‖fderiv ℝ u₀ ((Real.log r : ℂ) + (w₀.im : ℂ) * I) 1 * r⁻¹‖ ≤ εi := by
        intro r hr
        have hr_pos : 0 < r := lt_trans ρp (lt_of_lt_of_le hra_gt hr.1)
        have hmem : (Real.log r : ℂ) + (w₀.im : ℂ) * I ∈ almostFlatLogRegion ρ (ω₁ * ρ) α₀ Ni :=
          ⟨by simp [Real.log_lt_log ρp (lt_of_lt_of_le hra_gt hr.1)],
           by simp [Real.log_lt_log hr_pos (lt_of_le_of_lt hr.2 hrb_lt)],
           by simp [hw₀_mem.2.2.1], by simp [hw₀_mem.2.2.2]⟩
        have hg1 := (hgrad_1 _ hmem).1
        have hre : ((Real.log r : ℂ) + (w₀.im : ℂ) * I).re = Real.log r := by simp
        rw [hre, Real.exp_log hr_pos] at hg1
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hr_pos)]
        have := mul_le_mul_of_nonneg_right hg1 (inv_pos.mpr hr_pos).le
        rwa [mul_assoc, mul_inv_cancel₀ hr_pos.ne', mul_one] at this
      have hlip := (convex_Icc r_a r_b).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r hr => (hf₁_deriv r hr).hasDerivWithinAt) hbound1
        (show Real.exp w₀.re ∈ Icc r_a r_b from ⟨min_le_left _ _, le_max_left _ _⟩)
        (show Real.exp w₁.re ∈ Icc r_a r_b from ⟨min_le_right _ _, le_max_right _ _⟩)
      have hf1_0 : f₁ (Real.exp w₀.re) = u₀ w₀ := by
        dsimp [f₁]; rw [Real.log_exp]; congr 1; apply Complex.ext <;> simp
      have hf1_1 : f₁ (Real.exp w₁.re) = u₀ w_mid := by
        dsimp [f₁, w_mid]; rw [Real.log_exp]; congr 1; apply Complex.ext <;> simp
      rw [hf1_1, hf1_0, Real.norm_eq_abs, Real.norm_eq_abs] at hlip
      have hdiff_le : |Real.exp w₁.re - Real.exp w₀.re| ≤ ω₁ * ρ := by
        have he1 := Real.exp_pos w₁.re
        have he0 := Real.exp_pos w₀.re
        have hlt1 : Real.exp w₁.re < ω₁ * ρ := (Real.lt_log_iff_exp_lt (by positivity)).mp hw₁_in0.2.1
        have hlt0 : Real.exp w₀.re < ω₁ * ρ := (Real.lt_log_iff_exp_lt (by positivity)).mp hw₀_mem.2.1
        rw [abs_le]; constructor <;> linarith
      exact hlip.trans (mul_le_mul_of_nonneg_left hdiff_le εip.le)
    -- Angular MVT on `f₂(θ) = u₀ (w₁.re + i θ)` between `w₀.im` and `w₁.im`
    have hang : |u₀ w₁ - u₀ w_mid| ≤ εi * (2 * Real.pi * (Ni : ℝ) * (ω₁ * ρ)) := by
      let θ_a := min w₀.im w₁.im
      let θ_b := max w₀.im w₁.im
      let f₂ : ℝ → ℝ := fun θ => u₀ ((w₁.re : ℂ) + (θ : ℂ) * I)
      have hθ_sub : ∀ θ ∈ Icc θ_a θ_b, ((w₁.re : ℂ) + (θ : ℂ) * I) ∈ almostFlatLogRegion ρ (ω₁ * ρ) α₀ Ni := by
        intro θ hθ
        refine ⟨by simp [hw₁_in0.1], by simp [hw₁_in0.2.1],
          by simp; exact (lt_min hw₀_mem.2.2.1 hw₁_in0.2.2.1).trans_le hθ.1,
          by simp; exact hθ.2.trans_lt (max_lt hw₀_mem.2.2.2 hw₁_in0.2.2.2)⟩
      have hf₂_deriv : ∀ θ ∈ Icc θ_a θ_b,
          HasDerivAt f₂ (fderiv ℝ u₀ ((w₁.re : ℂ) + (θ : ℂ) * I) I) θ := by
        intro θ hθ
        have hpath : HasDerivAt (fun t : ℝ => (w₁.re : ℂ) + (t : ℂ) * I) I θ := by
          have h1 := ((hasDerivAt_id θ).ofReal_comp).mul_const I
          simpa using h1.const_add (w₁.re : ℂ)
        exact ((graph₀'.smooth _ (hθ_sub θ hθ)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt θ hpath
      have hbound2 : ∀ θ ∈ Icc θ_a θ_b, ‖fderiv ℝ u₀ ((w₁.re : ℂ) + (θ : ℂ) * I) I‖ ≤ εi * (ω₁ * ρ) := by
        intro θ hθ
        have hg2 := (hgrad_1 _ (hθ_sub θ hθ)).2
        have hre : ((w₁.re : ℂ) + (θ : ℂ) * I).re = w₁.re := by simp
        rw [hre] at hg2
        have hlt1 : Real.exp w₁.re < ω₁ * ρ := (Real.lt_log_iff_exp_lt (by positivity)).mp hw₁_in0.2.1
        rw [Real.norm_eq_abs]
        exact hg2.trans (mul_le_mul_of_nonneg_left hlt1.le εip.le)
      have hlip := (convex_Icc θ_a θ_b).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun θ hθ => (hf₂_deriv θ hθ).hasDerivWithinAt) hbound2
        (show w₀.im ∈ Icc θ_a θ_b from ⟨min_le_left _ _, le_max_left _ _⟩)
        (show w₁.im ∈ Icc θ_a θ_b from ⟨min_le_right _ _, le_max_right _ _⟩)
      have hf2_0 : f₂ w₀.im = u₀ w_mid := by dsimp [f₂, w_mid]; congr 1; apply Complex.ext <;> simp
      have hf2_1 : f₂ w₁.im = u₀ w₁ := by dsimp [f₂]; congr 1; apply Complex.ext <;> simp
      rw [hf2_1, hf2_0, Real.norm_eq_abs, Real.norm_eq_abs] at hlip
      have hθ_diff : |w₁.im - w₀.im| ≤ 2 * Real.pi * (Ni : ℝ) := by
        rw [abs_le]; constructor <;> linarith [hw₀_mem.2.2.1, hw₀_mem.2.2.2, hw₁_in0.2.2.1, hw₁_in0.2.2.2]
      calc |u₀ w₁ - u₀ w_mid| ≤ (εi * (ω₁ * ρ)) * |w₁.im - w₀.im| := hlip
        _ ≤ (εi * (ω₁ * ρ)) * (2 * Real.pi * (Ni : ℝ)) := mul_le_mul_of_nonneg_left hθ_diff (by positivity)
        _ = εi * (2 * Real.pi * (Ni : ℝ) * (ω₁ * ρ)) := by ring
    have htri := abs_add_le (u₀ w₁ - u₀ w_mid) (u₀ w_mid - u₀ w₀)
    rw [sub_add_sub_cancel] at htri
    linarith [htri, hrad, hang]
  have hu_w₁ : |u w₁| < η := by
    rw [(hagree w₁ hw₁_ov).2]
    have htri := abs_add_le (u₀ w₁ - u₀ w₀) (u₀ w₀)
    rw [sub_add_cancel] at htri
    have hρ_lt_δ : ρ < δ := lt_of_lt_of_le ρr (rδ.trans (by linarith [δp]))
    have hMρ : M_anc * ρ < η := by
      have h1 := mul_lt_mul_of_pos_left hρ_lt_δ hM_anc_pos
      have h2 := (le_div_iff₀' hM_anc_pos).mp δM
      linarith
    have hcalc : 4 * ρ + εi * (ω₁ * ρ + 2 * Real.pi * (Ni : ℝ) * (ω₁ * ρ)) ≤ M_anc * ρ := by
      have hle : 4 + εi * (ω₁ + 2 * Real.pi * (Ni : ℝ) * ω₁) ≤ M_anc := by
        dsimp [M_anc]; linarith [dp]
      calc 4 * ρ + εi * (ω₁ * ρ + 2 * Real.pi * (Ni : ℝ) * (ω₁ * ρ))
          = (4 + εi * (ω₁ + 2 * Real.pi * (Ni : ℝ) * ω₁)) * ρ := by ring
        _ ≤ M_anc * ρ := mul_le_mul_of_nonneg_right hle ρp.le
    linarith [htri, hu₀_diff, hu₀_w₀, hcalc, hMρ]
  have hexp_w₁ : Real.exp w₁.re < η := by
    have hre : w₁.re = Real.log (2 * d * ρ) := by
      simp [w₁]
    rw [hre, Real.exp_log (by positivity)]
    have hρ_lt_δ : ρ < δ := lt_of_lt_of_le ρr (rδ.trans (by linarith [δp]))
    have hMρ : M_anc * ρ < η := by
      have h1 := mul_lt_mul_of_pos_left hρ_lt_δ hM_anc_pos
      have h2 := (le_div_iff₀' hM_anc_pos).mp δM
      linarith
    have hcalc : 2 * d * ρ ≤ M_anc * ρ := by
      have hle : 2 * d ≤ M_anc := by
        dsimp [M_anc]
        have hpos : 0 ≤ εi * (ω₁ + 2 * Real.pi * (Ni : ℝ) * ω₁) := by positivity
        linarith
      calc 2 * d * ρ = (2 * d) * ρ := by ring
        _ ≤ M_anc * ρ := mul_le_mul_of_nonneg_right hle ρp.le
    linarith
  exact ⟨p, d * ρ, R / Ω, T, Ψ, u, α, near.trans_le δη, mul_pos dp ρp, smallInner, innerOuter,
    (div_le_div_iff_of_pos_right Ωp).mpr bounds.1.le, graph, injective,
    w₁, hw₁_reg, hexp_w₁, hu_w₁⟩

/-- The anchored multigraph for an individual singular point. -/
theorem paper_singular_blowdown_large_multigraphs_anchored (s : PaperSurface)
    (a : ℕ → ℝ) (positive : ∀ n, 0 < a n) (shrinks : Tendsto a atTop (𝓝 0))
    {x : 𝔼} (nonzero : x ≠ 0)
    (singular : ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    {ε : ℝ} {N : ℕ} (εp : 0 < ε) (Np : 0 < N) :
    ∃ L : ℝ, 0 < L ∧ ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
      ∃ (p : s.carrier) (ρ₁ ρ₂ : ℝ)
        (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
        (Ψ : ℂ → s.carrier) (u : ℂ → ℝ) (α : ℝ),
        dist (a n • coordinateToEuclidean (s.position p)) x < η ∧
        0 < ρ₁ ∧ ρ₁ < η ∧ ρ₁ < ρ₂ ∧ L ≤ ρ₂ ∧
        AlmostFlatMultigraph (fun q => a n • s.position q - a n • s.position p)
          (surfaceCurvatureScale (fun q => a n • s.position q)) T Ψ u ρ₁ ρ₂ α N ε ∧
        InjOn Ψ (almostFlatLogRegion ρ₁ ρ₂ α N) ∧
        ∃ w₀ ∈ almostFlatLogRegion ρ₁ ρ₂ α N, Real.exp w₀.re < η ∧ |u w₀| < η := by
  obtain ⟨c,_,uniform⟩ := paper_uniform_anchored_singular_multigraph_radius s a positive shrinks εp Np
  obtain ⟨r,rp,_,data⟩ := uniform nonzero singular
  exact ⟨r,rp,data⟩

/-! ### Part 3: One-Sided Two-Sheet Regularity -/

private theorem surfaceCurvatureScale_le_of_one_sided_hs
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {p : M} {C : ℝ} (hC : 0 ≤ C)
    (hhs : let e := chartAt ℂ p
      let D := fderiv ℝ (Y ∘ e.symm) (e p)
      let N := fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) (e p)
      ∀ u v : ℂ, D u ⬝ᵥ D u = 1 → D v ⬝ᵥ D v = 1 → D u ⬝ᵥ D v = 0 →
        ‖N u‖ ^ 2 + ‖N v‖ ^ 2 ≤ C ^ 2) :
    surfaceCurvatureScale Y p ≤ C := by
  let e := chartAt ℂ p
  have hp_tgt : e p ∈ e.target := e.map_source (mem_chart_source ℂ p)
  obtain ⟨u, v, hu, hv, huv⟩ := immersed_chart_has_orthonormal_directions (regular p (e p) hp_tgt).2
  have hb := hhs u v hu hv huv
  rw [minimal_chart_squared_shape_norm (regular p) hp_tgt (minimal p) hu hv] at hb
  have hK : -chartGaussianCurvature (Y ∘ e.symm) (e p) ≤ C ^ 2 := by nlinarith [sq_nonneg C]
  change Real.sqrt (-chartGaussianCurvature (Y ∘ e.symm) (e p)) ≤ C
  exact (Real.sqrt_le_iff).mpr ⟨hC, hK⟩

/-- Openness of a smooth horizontal graph section in a regular immersed surface. -/
private theorem smooth_rotated_graph_isOpen {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    {U : Set ℂ} (hU : IsOpen U) {Φ : ℂ → M} {g : ℂ → ℝ}
    (hcont : ContinuousOn Φ U) (hsm : ∀ w ∈ U, ContDiffAt ℝ ∞ g w)
    (hgraph : ∀ w ∈ U, T (Y (Φ w)) = ![w.re, w.im, g w]) :
    IsOpen (Φ '' U) := by
  rw [isOpen_iff_forall_mem_open]
  rintro p ⟨w₀, hw₀, rfl⟩
  let e := chartAt ℂ (Φ w₀)
  have hp_src : Φ w₀ ∈ e.source := mem_chart_source ℂ (Φ w₀)
  set z₀ : ℂ := e (Φ w₀)
  have hz₀_tgt : z₀ ∈ e.target := e.map_source hp_src
  obtain ⟨hf_sm0, hf_inj0⟩ := regular (Φ w₀) z₀ hz₀_tgt
  let f : ℂ → Fin 3 → ℝ := (T ∘ Y) ∘ e.symm
  have hf_sm : ContDiffAt ℝ ∞ f z₀ := T.contDiff.contDiffAt.comp z₀ hf_sm0
  have hf_inj : Injective (fderiv ℝ f z₀) := by
    have hfd : fderiv ℝ f z₀ = T.toContinuousLinearMap.comp (fderiv ℝ (Y ∘ e.symm) z₀) :=
      (T.hasFDerivAt.comp z₀ (hf_sm0.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hfd]; exact T.injective.comp hf_inj0
  let ψ : ℂ → ℂ := e ∘ Φ
  have hΦ_cont : ContinuousAt Φ w₀ := hcont.continuousAt (hU.mem_nhds hw₀)
  have hψ_cont : ContinuousAt ψ w₀ := (e.continuousAt hp_src).comp hΦ_cont
  have hfψ_eq : f ∘ ψ =ᶠ[𝓝 w₀] euclideanGraph g := by
    filter_upwards [hU.mem_nhds hw₀, hΦ_cont.eventually (e.open_source.mem_nhds hp_src)] with w hwU hwsrc
    change T (Y (e.symm (e (Φ w)))) = euclideanGraph g w
    rw [e.left_inv hwsrc, hgraph w hwU]; rfl
  have hfψ_sm : ContDiffAt ℝ ∞ (f ∘ ψ) w₀ :=
    (euclideanGraph_contDiffAt (hsm w₀ hw₀)).congr_of_eventuallyEq hfψ_eq
  have hψ_sm : ContDiffAt ℝ ∞ ψ w₀ :=
    contDiffAt_of_comp_immersion hf_sm hf_inj hψ_cont hfψ_sm
  let F : ℂ → ℂ := spatialGraphProjection 0 1 ∘ f
  have hF_sm : ContDiffAt ℝ ∞ F z₀ := (spatialGraphProjection 0 1).contDiff.contDiffAt.comp z₀ hf_sm
  have hFψ_eq : F ∘ ψ =ᶠ[𝓝 w₀] id := by
    filter_upwards [hfψ_eq] with w hw
    change spatialGraphProjection 0 1 ((f ∘ ψ) w) = w
    rw [hw]; apply Complex.ext <;> simp [spatialGraphProjection, euclideanGraph]
  have hcomp_deriv : (fderiv ℝ F z₀).comp (fderiv ℝ ψ w₀) = ContinuousLinearMap.id ℝ ℂ := by
    have h1 := ((hF_sm.differentiableAt (by simp)).hasFDerivAt.comp w₀
      (hψ_sm.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hFψ_eq.symm
    have h2 := h1.unique (hasFDerivAt_id w₀)
    exact h2
  have hψ_inj : Injective (fderiv ℝ ψ w₀) := fun u v huv => by
    have h1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L u) hcomp_deriv
    have h2 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hcomp_deriv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, ← h2, huv]
  have hψ_bij : Bijective (fderiv ℝ ψ w₀) :=
    ⟨hψ_inj, LinearMap.surjective_of_injective (f := (fderiv ℝ ψ w₀).toLinearMap) hψ_inj⟩
  let eL : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (fderiv ℝ ψ w₀).toLinearMap hψ_bij).toContinuousLinearEquiv
  have hStrict : HasStrictFDerivAt ψ eL.toContinuousLinearMap w₀ :=
    hψ_sm.hasStrictFDerivAt (by simp)
  have hopen_ψ := hStrict.map_nhds_eq_of_equiv
  have hU_nb : U ∩ Φ ⁻¹' e.source ∈ 𝓝 w₀ :=
    inter_mem (hU.mem_nhds hw₀) (hΦ_cont.eventually (e.open_source.mem_nhds hp_src))
  have himg_nb : ψ '' (U ∩ Φ ⁻¹' e.source) ∈ 𝓝 z₀ := by
    change ψ '' (U ∩ Φ ⁻¹' e.source) ∈ 𝓝 (ψ w₀)
    rw [← hopen_ψ]; exact Filter.image_mem_map hU_nb
  obtain ⟨W, hW_sub, hWo, hz₀W⟩ := _root_.mem_nhds_iff.mp himg_nb
  let O := e.source ∩ e ⁻¹' W
  refine ⟨O, ?_, e.continuousOn.isOpen_inter_preimage e.open_source hWo,
    ⟨hp_src, hz₀W⟩⟩
  rintro q ⟨hq_src, hqW⟩
  obtain ⟨w, ⟨hwU, hw_src⟩, hψw⟩ := hW_sub hqW
  have heq : Φ w = q := e.injOn hw_src hq_src hψw
  exact ⟨w, hwU, heq⟩

/-- **One-Sided Two-Sheet Regularity Lemma**:
given `OneSidedEmbeddedMinimalDiskEstimate` (with universal constant `ε_OS > 0`), if on a dilated
surface `a • s` around `y : E3` (`a * B + 12 * r₁ ≤ ‖y‖`), two disjoint smooth graphs
`g₁ < g₂` over the `T`-projected disk `ball (π (T y)) (12 * r₁)` stay within `δ ≤ ε_OS * r₁ / 8`
of `z_y = (T y) 2`, then EVERY point `q` of `a • s` in `ball y (ε_OS * r₁ / 4)` satisfies
`surfaceCurvatureScale (fun w => a • s.position w) q ≤ 1 / r₁`! -/
theorem dilated_surface_curvature_bound_of_two_ordered_graphs
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (s : PaperSurface) :
    ∃ (ε_OS B : ℝ), 0 < ε_OS ∧ ε_OS ≤ 1 ∧ 0 < B ∧
      ∀ (a r₁ : ℝ), 0 < a → 0 < r₁ → ∀ (y : 𝔼), a * B + 12 * r₁ ≤ ‖y‖ →
        ∀ (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)), (∀ u v, T u ⬝ᵥ T v = u ⬝ᵥ v) →
        let Y := fun q => a • s.position q
        let X := fun q => a • coordinateToEuclidean (s.position q)
        let π := fun v : Fin 3 → ℝ => spatialGraphProjection 0 1 (T v)
        let zc := fun v : Fin 3 → ℝ => (T v) 2
        ∀ (Φ₁ Φ₂ : ℂ → s.carrier) (g₁ g₂ : ℂ → ℝ),
          ContinuousOn Φ₁ (ball (π (WithLp.ofLp y)) (12 * r₁)) →
          ContinuousOn Φ₂ (ball (π (WithLp.ofLp y)) (12 * r₁)) →
          (∀ w ∈ ball (π (WithLp.ofLp y)) (12 * r₁), ContDiffAt ℝ ∞ g₁ w) →
          (∀ w ∈ ball (π (WithLp.ofLp y)) (12 * r₁), ContDiffAt ℝ ∞ g₂ w) →
          (∀ w ∈ ball (π (WithLp.ofLp y)) (12 * r₁), g₁ w < g₂ w) →
          (∀ w ∈ ball (π (WithLp.ofLp y)) (12 * r₁),
            |g₁ w - zc (WithLp.ofLp y)| ≤ ε_OS * r₁ / 8 ∧
            |g₂ w - zc (WithLp.ofLp y)| ≤ ε_OS * r₁ / 8) →
          (∀ w ∈ ball (π (WithLp.ofLp y)) (12 * r₁),
            T (Y (Φ₁ w)) = ![w.re, w.im, g₁ w] ∧
            T (Y (Φ₂ w)) = ![w.re, w.im, g₂ w]) →
          ∀ q : s.carrier, dist (X q) y < ε_OS * r₁ / 4 →
            surfaceCurvatureScale Y q ≤ 1 / r₁ := by
  obtain ⟨ε₀, hε₀_pos, hcm⟩ := cm
  obtain ⟨B, hB_pos, hdisks⟩ := paper_dilated_transverse_ball_disks s
  let ε_OS : ℝ := min ε₀ 1
  have hε_pos : 0 < ε_OS := lt_min hε₀_pos zero_lt_one
  have hε_le1 : ε_OS ≤ 1 := min_le_right _ _
  have hε_le0 : ε_OS ≤ ε₀ := min_le_left _ _
  refine ⟨ε_OS, B, hε_pos, hε_le1, hB_pos, ?_⟩
  intro a r₁ ha hr₁ y hfar T hT_orth Y X π zc Φ₁ Φ₂ g₁ g₂ hΦ₁_cont hΦ₂_cont hg₁_sm hg₂_sm hlt hband hon q hq_near
  -- Unit normal `n_T = coord (T.symm ![0, 0, 1])` so `⟪coord v, n_T⟫ = (T v) 2 = zc v`
  let nT : 𝔼 := coordinateToEuclidean (T.symm ![0, 0, 1])
  have hT_norm (v : Fin 3 → ℝ) : ‖coordinateToEuclidean (T v)‖ = ‖coordinateToEuclidean v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simpa [coordinateToEuclidean] using hT_orth v v
  have hnT_unit : ‖nT‖ = 1 := by
    have h1 := hT_norm (T.symm ![0, 0, 1])
    rw [T.apply_symm_apply] at h1
    rw [← h1]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [coordinateToEuclidean, dotProduct, Fin.sum_univ_three]
  have hinner_nT (v : Fin 3 → ℝ) : ⟪coordinateToEuclidean v, nT⟫ = zc v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have h1 := hT_orth v (T.symm ![0, 0, 1])
    rw [T.apply_symm_apply] at h1
    simpa [nT, zc, coordinateToEuclidean, dotProduct, Fin.sum_univ_three, mul_comm] using h1.symm
  have hproj_dist (u v : Fin 3 → ℝ) : ‖π u - π v‖ ≤ dist (coordinateToEuclidean u) (coordinateToEuclidean v) := by
    have hsub : ‖π u - π v‖ ^ 2 ≤ ‖coordinateToEuclidean (T (u - v))‖ ^ 2 := by
      have h1 : ‖π u - π v‖ ^ 2 = (T (u - v) 0) ^ 2 + (T (u - v) 1) ^ 2 := by
        have hp : π u - π v = ⟨T (u - v) 0, T (u - v) 1⟩ := by
          apply Complex.ext <;> simp [π, spatialGraphProjection, map_sub]
        rw [hp, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have h2 : ‖coordinateToEuclidean (T (u - v))‖ ^ 2 =
          (T (u - v) 0) ^ 2 + (T (u - v) 1) ^ 2 + (T (u - v) 2) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
        simp [coordinateToEuclidean, dotProduct, Fin.sum_univ_three, sq]
      nlinarith [sq_nonneg (T (u - v) 2)]
    rw [hT_norm (u - v)] at hsub
    have hdist : dist (coordinateToEuclidean u) (coordinateToEuclidean v) = ‖coordinateToEuclidean (u - v)‖ := by
      rw [dist_eq_norm]; rfl
    rw [hdist]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsub
  have hX_eq : X = coordinateToEuclidean ∘ Y := by funext w; exact (map_smul _ _ _).symm
  have hY_emb : IsClosedEmbedding Y :=
    (Homeomorph.smulOfNeZero a ha.ne').isClosedEmbedding.comp s.closedEmbedding
  have hY_reg (w : s.carrier) : RegularImmersionChart Y (chartAt ℂ w) := by
    simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts w) ha 0
  have hY_min (w : s.carrier) : coordinateMeanCurvature (Y ∘ (chartAt ℂ w).symm) ((chartAt ℂ w) w) = 0 := by
    simpa only [Y, Function.comp_def, sub_zero] using coordinate_minimal_dilation_translation ha.ne' 0 (s.minimal w)
  let U_disk : Set ℂ := ball (π (WithLp.ofLp y)) (12 * r₁)
  have hπq_in : π (Y q) ∈ U_disk := by
    rw [mem_ball, dist_eq_norm]
    have h1 := hproj_dist (Y q) (WithLp.ofLp y)
    have hy_eq : coordinateToEuclidean (WithLp.ofLp y) = y := rfl
    have hYq_eq : coordinateToEuclidean (Y q) = X q :=
      (map_smul coordinateToEuclidean a (s.position q)).symm
    rw [hYq_eq, hy_eq] at h1
    nlinarith [h1, hq_near, hε_le1, hr₁]
  -- Helper: given a side `σ ∈ {1, -1}` and smooth graph `(Φ, g)` strictly below/above `q`,
  -- apply `OneSidedEmbeddedMinimalDiskEstimate` centered at `c = y - σ • (ε_OS * r₁ / 4) • nT`.
  have hside (σ : ℝ) (hσ_sq : σ ^ 2 = 1) (Φ : ℂ → s.carrier) (g : ℂ → ℝ)
      (hΦ_cont : ContinuousOn Φ U_disk)
      (hg_sm : ∀ w ∈ U_disk, ContDiffAt ℝ ∞ g w)
      (hg_band : ∀ w ∈ U_disk, |g w - zc (WithLp.ofLp y)| ≤ ε_OS * r₁ / 8)
      (hg_on : ∀ w ∈ U_disk, T (Y (Φ w)) = ![w.re, w.im, g w])
      (hq_strict : 0 < σ * (zc (Y q) - g (π (Y q)))) :
      surfaceCurvatureScale Y q ≤ 1 / r₁ := by
    let c : 𝔼 := y - (σ * (ε_OS * r₁ / 4)) • nT
    have hσ_abs : |σ| = 1 := by nlinarith [sq_abs σ, hσ_sq, abs_nonneg σ]
    have hc_dist_y : dist c y = ε_OS * r₁ / 4 := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, hnT_unit, mul_one,
        abs_mul, hσ_abs, one_mul, abs_of_pos (by positivity)]
    have hc_far : a * B + 5 * r₁ ≤ ‖c‖ := by
      have h1 : ‖y‖ - ‖c‖ ≤ dist y c := by
        rw [dist_eq_norm]; exact norm_sub_norm_le y c
      rw [dist_comm, hc_dist_y] at h1
      nlinarith [hfar, h1, hε_le1, hr₁]
    obtain ⟨R, hR_bounds, htrans, hcomp⟩ := hdisks a ha r₁ hr₁ c hc_far
    have hR_pos : 0 < R := lt_trans (by positivity) hR_bounds.1
    have hq_dist_c : dist (X q) c < ε_OS * r₁ / 2 := by
      have h1 := dist_triangle (X q) y c
      rw [dist_comm y c, hc_dist_y] at h1
      linarith [h1, hq_near]
    have hq_in_ball : X q ∈ ball c R := by
      rw [mem_ball]; nlinarith [hq_dist_c, hR_bounds.1, hε_le1, hr₁]
    let V := connectedComponentIn (X ⁻¹' ball c R) q
    obtain ⟨hfr, D, hD⟩ := hcomp q hq_in_ball
    have hX_cont : Continuous X :=
      (coordinateToEuclidean.continuous.comp hY_emb.continuous).congr (fun w => (congrFun hX_eq w).symm)
    have hV_open : IsOpen V := by
      rw [isOpen_iff_forall_mem_open]
      intro m hm
      let e := chartAt ℂ m
      have hms : m ∈ e.source := mem_chart_source ℂ m
      have hmU : m ∈ X ⁻¹' ball c R := connectedComponentIn_subset _ _ hm
      have hopen_pre : IsOpen (e.target ∩ e.symm ⁻¹' (X ⁻¹' ball c R)) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target (isOpen_ball.preimage hX_cont)
      obtain ⟨ρ, hρp, hρsub⟩ := Metric.isOpen_iff.mp hopen_pre (e m) ⟨e.map_source hms, by simpa [e.left_inv hms] using hmU⟩
      refine ⟨e.source ∩ e ⁻¹' ball (e m) ρ, ?_,
        e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball,
        ⟨hms, mem_ball_self hρp⟩⟩
      have hsub_ball : e.source ∩ e ⁻¹' ball (e m) ρ ⊆ X ⁻¹' ball c R := by
        rintro w ⟨hws, hwb⟩
        have h1 := (hρsub hwb).2
        simpa [e.left_inv hws] using h1
      have hconn_nb : IsPreconnected (e.source ∩ e ⁻¹' ball (e m) ρ) := by
        have heq : e.source ∩ e ⁻¹' ball (e m) ρ = e.symm '' ball (e m) ρ := by
          ext w; constructor
          · rintro ⟨hws, hwb⟩; exact ⟨e w, hwb, e.left_inv hws⟩
          · rintro ⟨z, hzb, rfl⟩
            have hzt := (hρsub hzb).1
            exact ⟨e.map_target hzt, by simpa [e.right_inv hzt] using hzb⟩
        rw [heq]
        exact (convex_ball (e m) ρ).isPreconnected.image _
          (e.continuousOn_symm.mono fun z hz => (hρsub hz).1)
      have hle := hconn_nb.subset_connectedComponentIn ⟨hms, mem_ball_self hρp⟩ hsub_ball
      exact hle.trans (connectedComponentIn_eq hm).symm.subset
    have hV_sub : MapsTo X V (ball c R) := connectedComponentIn_subset _ _
    have hqV : q ∈ V := mem_connectedComponentIn hq_in_ball
    have hV_conn : IsPreconnected V := isPreconnected_connectedComponentIn
    -- Every `m ∈ closure V` satisfies `π (Y m) ∈ U_disk`
    have hclV_ball : ∀ m ∈ closure V, dist (X m) c ≤ R := fun m hm => by
      have hsub : closure V ⊆ X ⁻¹' closedBall c R :=
        closure_minimal (Set.Subset.trans (connectedComponentIn_subset _ _)
          (preimage_mono ball_subset_closedBall))
          (isClosed_closedBall.preimage hX_cont)
      exact mem_closedBall.mp (hsub hm)
    have hclV_proj : ∀ m ∈ closure V, π (Y m) ∈ U_disk := fun m hm => by
      rw [mem_ball, dist_eq_norm]
      have h1 := hproj_dist (Y m) (WithLp.ofLp y)
      have hYm_eq : coordinateToEuclidean (Y m) = X m :=
        (map_smul coordinateToEuclidean a (s.position m)).symm
      have hy_eq : coordinateToEuclidean (WithLp.ofLp y) = y := rfl
      rw [hYm_eq, hy_eq] at h1
      have htri := dist_triangle (X m) c y
      rw [hc_dist_y] at htri
      nlinarith [h1, htri, hclV_ball m hm, hR_bounds.2, hε_le1, hr₁]
    have hg_cont : ContinuousOn g U_disk := fun w hw => (hg_sm w hw).continuousAt.continuousWithinAt
    -- `V` is completely disjoint from the open graph sheet `Φ '' U_disk`, because `G_set = V ∩ (Φ '' U_disk)`
    -- is BOTH open (by `smooth_rotated_graph_isOpen`) and closed (`zc (Y m) = g (π (Y m))`) in `V`, and `q ∉ G_set`!
    have hsheet_open : IsOpen (Φ '' U_disk) :=
      smooth_rotated_graph_isOpen hY_reg T isOpen_ball hΦ_cont hg_sm hg_on
    have hG_iff : ∀ m ∈ V, m ∈ Φ '' U_disk ↔ zc (Y m) = g (π (Y m)) := fun m hm => by
      constructor
      · rintro ⟨w, hwU, rfl⟩
        have hπ : π (Y (Φ w)) = w := by
          apply Complex.ext <;> simp [π, spatialGraphProjection, hg_on w hwU]
        rw [hπ]; simp [zc, hg_on w hwU]
      · intro heq
        let w := π (Y m)
        have hwU : w ∈ U_disk := hclV_proj m (subset_closure hm)
        have hTY : T (Y m) = T (Y (Φ w)) := by
          rw [hg_on w hwU]
          ext j; fin_cases j
          · rfl
          · rfl
          · exact heq
        exact ⟨w, hwU, (hY_emb.injective (T.injective hTY)).symm⟩
    have hV_miss : ∀ m ∈ V, zc (Y m) ≠ g (π (Y m)) := by
      have hcont_diff : ContinuousOn (fun m => zc (Y m) - g (π (Y m))) V := by
        have h1 : ContinuousOn (fun m => zc (Y m)) V :=
          ((continuous_apply 2).comp (T.continuous.comp hY_emb.continuous)).continuousOn
        have h2 : ContinuousOn (fun m => g (π (Y m))) V :=
          hg_cont.comp ((spatialGraphProjection 0 1).continuous.comp (T.continuous.comp hY_emb.continuous)).continuousOn
            (fun m hm => hclV_proj m (subset_closure hm))
        exact h1.sub h2
      have hopen_zero : IsOpen {m : V | (m : s.carrier) ∈ Φ '' U_disk} :=
        hsheet_open.preimage continuous_subtype_val
      have hclosed_zero : IsClosed {m : V | (m : s.carrier) ∈ Φ '' U_disk} := by
        have heq : {m : V | (m : s.carrier) ∈ Φ '' U_disk} =
            (fun m : V => zc (Y m.1) - g (π (Y m.1))) ⁻¹' {0} := by
          ext ⟨m, hm⟩
          change m ∈ Φ '' U_disk ↔ zc (Y m) - g (π (Y m)) = 0
          rw [sub_eq_zero, hG_iff m hm]
        rw [heq]; exact isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.mp hcont_diff)
      have : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp hV_conn
      have hclopen := isClopen_iff.mp ⟨hclosed_zero, hopen_zero⟩
      have hq_not : (⟨q, hqV⟩ : V) ∉ {m : V | (m : s.carrier) ∈ Φ '' U_disk} := by
        change q ∉ Φ '' U_disk
        rw [hG_iff q hqV]
        intro heq; rw [heq, sub_self, mul_zero] at hq_strict; exact lt_irrefl _ hq_strict
      have hempty : {m : V | (m : s.carrier) ∈ Φ '' U_disk} = ∅ := by
        rcases hclopen with h | h
        · exact h
        · exfalso; exact hq_not (h ▸ mem_univ _)
      intro m hm heq
      have hmem : (⟨m, hm⟩ : V) ∈ {m : V | (m : s.carrier) ∈ Φ '' U_disk} := (hG_iff m hm).mpr heq
      rw [hempty] at hmem; exact hmem
    -- Therefore `σ * (zc (Y m) - g (π (Y m))) > 0` on ALL of `V`, hence `≥ 0` on `closure V`!
    have hV_pos : ∀ m ∈ V, 0 < σ * (zc (Y m) - g (π (Y m))) := by
      intro m hm
      by_contra hle; push Not at hle
      have hcont_f : ContinuousOn (fun w => σ * (zc (Y w) - g (π (Y w)))) V := by
        have h1 : ContinuousOn (fun w => zc (Y w)) V :=
          ((continuous_apply 2).comp (T.continuous.comp hY_emb.continuous)).continuousOn
        have h2 : ContinuousOn (fun w => g (π (Y w))) V :=
          hg_cont.comp ((spatialGraphProjection 0 1).continuous.comp (T.continuous.comp hY_emb.continuous)).continuousOn
            (fun w hw => hclV_proj w (subset_closure hw))
        exact continuousOn_const.mul (h1.sub h2)
      obtain ⟨w₀, hw₀V, hw₀_eq⟩ := hV_conn.intermediate_value hm hqV hcont_f ⟨hle, hq_strict.le⟩
      have hσ_ne : σ ≠ 0 := by intro h0; rw [h0] at hσ_sq; norm_num at hσ_sq
      exact hV_miss w₀ hw₀V (sub_eq_zero.mp ((mul_eq_zero.mp hw₀_eq).resolve_left hσ_ne))
    have hclV_nn : ∀ m ∈ closure V, 0 ≤ σ * (zc (Y m) - g (π (Y m))) := by
      have hcont_cl : ContinuousOn (fun w => σ * (zc (Y w) - g (π (Y w)))) (closure V) := by
        have h1 : ContinuousOn (fun w => zc (Y w)) (closure V) :=
          ((continuous_apply 2).comp (T.continuous.comp hY_emb.continuous)).continuousOn
        have h2 : ContinuousOn (fun w => g (π (Y w))) (closure V) :=
          hg_cont.comp ((spatialGraphProjection 0 1).continuous.comp (T.continuous.comp hY_emb.continuous)).continuousOn
            hclV_proj
        exact continuousOn_const.mul (h1.sub h2)
      intro m hm
      -- Use `closure_minimal` in `s.carrier` via `mem_closure_iff`
      by_contra hlt0; push Not at hlt0
      have hnb : ∀ᶠ w in 𝓝[closure V] m, σ * (zc (Y w) - g (π (Y w))) < 0 :=
        (hcont_cl m hm).eventually (Iio_mem_nhds hlt0)
      obtain ⟨t, ht, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnb
      obtain ⟨U, hUsub, hUo, hmU⟩ := mem_nhds_iff.mp ht
      obtain ⟨w, hwU, hwV⟩ := mem_closure_iff.mp hm U hUo hmU
      exact (hV_pos w hwV).not_gt (hsub ⟨hUsub hwU, subset_closure hwV⟩)
    -- Therefore `0 < ⟪X m - c, σ • nT⟫` for EVERY `m ∈ closure V`!
    have hhalfspace : ∀ m ∈ closure V, 0 < ⟪(coordinateToEuclidean ∘ Y) m - c, σ • nT⟫ := by
      intro m hm
      have h1 : ⟪coordinateToEuclidean (Y m) - c, σ • nT⟫ =
          σ * (zc (Y m) - zc (WithLp.ofLp y)) + ε_OS * r₁ / 4 := by
        rw [inner_smul_right, inner_sub_left, hinner_nT]
        have hc_in : ⟪c, nT⟫ = zc (WithLp.ofLp y) - σ * (ε_OS * r₁ / 4) := by
          dsimp [c]
          rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hnT_unit, one_pow, mul_one,
            show ⟪y, nT⟫ = zc (WithLp.ofLp y) from hinner_nT (WithLp.ofLp y)]
          simp
        rw [hc_in]
        have : σ * (zc (Y m) - (zc (WithLp.ofLp y) - σ * (ε_OS * r₁ / 4))) =
            σ * (zc (Y m) - zc (WithLp.ofLp y)) + σ ^ 2 * (ε_OS * r₁ / 4) := by ring
        rw [this, hσ_sq, one_mul]
      rw [show (coordinateToEuclidean ∘ Y) m = coordinateToEuclidean (Y m) from rfl, h1]
      have hnn := hclV_nn m hm
      have hgb := hg_band (π (Y m)) (hclV_proj m hm)
      have hσ_gb : |σ * (g (π (Y m)) - zc (WithLp.ofLp y))| ≤ ε_OS * r₁ / 8 := by
        rw [abs_mul, hσ_abs, one_mul]; exact hgb
      have hsplit : σ * (zc (Y m) - zc (WithLp.ofLp y)) =
          σ * (zc (Y m) - g (π (Y m))) + σ * (g (π (Y m)) - zc (WithLp.ofLp y)) := by ring
      linarith [hsplit, hnn, (abs_le.mp hσ_gb).1, mul_pos hε_pos hr₁]
    -- Apply `OneSidedEmbeddedMinimalDiskEstimate` (`hcm`) with `r := R / 2`, center `c`, normal `σ • nT`!
    have hr2_pos : 0 < R / 2 := half_pos hR_pos
    have h2r2 : 2 * (R / 2) = R := by ring
    have hn_unit : ‖σ • nT‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, hσ_abs, hnT_unit, one_mul]
    have hq_in_r2 : q ∈ V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball c (R / 2) := by
      refine ⟨hqV, ?_⟩
      change dist (coordinateToEuclidean (Y q)) c < R / 2
      rw [show coordinateToEuclidean (Y q) = X q from (congrFun hX_eq q).symm]
      nlinarith [hq_dist_c, hR_bounds.1, hε_le1, hr₁]
    have hq_in_eps : (connectedComponentIn (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball c (R / 2)) q ∩
        (coordinateToEuclidean ∘ Y) ⁻¹' ball c (ε₀ * (R / 2))).Nonempty := by
      refine ⟨q, mem_connectedComponentIn hq_in_r2, ?_⟩
      change dist (coordinateToEuclidean (Y q)) c < ε₀ * (R / 2)
      rw [show coordinateToEuclidean (Y q) = X q from (congrFun hX_eq q).symm]
      have h1 : ε_OS * r₁ / 2 < ε_OS * (R / 2) := by nlinarith [hR_bounds.1, hε_pos, hr₁]
      have h2 : ε_OS * (R / 2) ≤ ε₀ * (R / 2) := mul_le_mul_of_nonneg_right hε_le0 hr2_pos.le
      linarith [hq_dist_c, h1, h2]
    have hhs := hcm s.carrier Y hY_emb hY_reg hY_min V c (σ • nT) (R / 2) hr2_pos hn_unit hV_open
      (by rwa [h2r2, ← hX_eq])
      (fun m hm => by rw [h2r2, ← hX_eq]; exact hfr m hm)
      (fun m hm => by
        have hdist : dist (X m) c = R := by simpa only [mem_sphere] using hfr m hm
        obtain ⟨b, hmb, v, hv⟩ := htrans m hdist
        refine ⟨b, hmb, v, ?_⟩
        simpa only [← hX_eq] using hv)
      ⟨D, hD⟩ hhalfspace q hq_in_r2 hq_in_eps
    have hsc := surfaceCurvatureScale_le_of_one_sided_hs hY_reg hY_min (inv_nonneg.mpr hr2_pos.le) hhs
    have hle_inv : (R / 2)⁻¹ ≤ 1 / r₁ := by
      rw [one_div, inv_le_inv₀ hr2_pos hr₁]; linarith [hR_bounds.1]
    exact hsc.trans hle_inv
  by_cases hgt : g₁ (π (Y q)) < zc (Y q)
  · exact hside 1 (by norm_num) Φ₁ g₁ hΦ₁_cont hg₁_sm (fun w hw => (hband w hw).1) (fun w hw => (hon w hw).1)
      (by linarith)
  · have hlt2 : zc (Y q) < g₂ (π (Y q)) := lt_of_le_of_lt (not_lt.mp hgt) (hlt _ hπq_in)
    exact hside (-1) (by norm_num) Φ₂ g₂ hΦ₂_cont hg₂_sm (fun w hw => (hband w hw).2) (fun w hw => (hon w hw).2)
      (by linarith)

end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.paper_uniform_anchored_singular_multigraph_radius
