import TwoAxisHelicoid.Vendor.Plateau.Analysis.Elliptic.Euclidean.InteriorGradient

/-!
# An interior gradient estimate for `|Δf| ≤ K |∇f|` on planar disks

`sublinear_sep_sheet_grad_laplace_interior`: a `C²` function `f` on the disk
`D_R(c) ⊆ ℂ` with `|f| ≤ M` and `|Δf| ≤ K |∇f|` satisfies
`R |∇f(c)| ≤ Ψ(κ) M` whenever `K R ≤ κ`, where
`Ψ(κ) = 32 a² (κ + 43 k) + 8` (`sublinearSepSheetGradLaplaceConstant`),
`a = heatC1 ℂ + 1` is the heat-kernel gradient constant of the vendored
library plus one and `k = CutoffProfile.derivBound + 1` is the derivative
bound of the vendored cutoff profile plus one. Both are fixed numbers, so `Ψ`
is universal.

The proof is the vendored argument behind
`exists_pos_norm_fderiv_le_of_quadratic_laplacian_bound`, with the quadratic
right-hand side `β |∇f|²` replaced by the linear one `K |∇f|`:

* a weighted maximum of `(R/2 - |x - c|) |∇f(x)|` over `D̄_{R/2}(c)`
  (`sublinear_sep_sheet_grad_weighted_max`);
* the heat-kernel bound `norm_fderiv_le_of_laplacian_bound`, applied to the
  cutoff `χ f` on a disk around the maximum point
  (`sublinear_sep_sheet_grad_center_estimate`);
* the absorption of the `|∇f|` terms with the explicit time `√t = ρ / (8 a Q)`.

The vendored private helpers are reproved here (for the plane, with the
Laplacian written as `∂₁₁ + ∂_{II}`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Metric Complex InnerProductSpace
open scoped Topology
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Parabolic.Euclidean

/-- `a = heatC1 ℂ + 1`. -/
def sublinearSepSheetGradHeat : ℝ := heatC1 ℂ + 1

/-- `k = CutoffProfile.derivBound + 1`. -/
def sublinearSepSheetGradCutoff : ℝ := CutoffProfile.derivBound + 1

/-- `Ψ(κ) = 32 a² (κ + 43 k) + 8`. -/
def sublinearSepSheetGradLaplaceConstant (κ : ℝ) : ℝ :=
  32 * sublinearSepSheetGradHeat ^ 2 * (κ + 43 * sublinearSepSheetGradCutoff) + 8

theorem sublinearSepSheetGradHeat_ge_one : 1 ≤ sublinearSepSheetGradHeat := by
  have h := heatC1_nonneg (V := ℂ)
  unfold sublinearSepSheetGradHeat
  linarith

theorem sublinearSepSheetGradCutoff_ge_one : 1 ≤ sublinearSepSheetGradCutoff := by
  have h := CutoffProfile.derivBound_nonneg
  unfold sublinearSepSheetGradCutoff
  linarith

theorem sublinearSepSheetGradLaplaceConstant_pos {κ : ℝ} (hκ : 0 ≤ κ) :
    0 < sublinearSepSheetGradLaplaceConstant κ := by
  have ha := sublinearSepSheetGradHeat_ge_one
  have hk := sublinearSepSheetGradCutoff_ge_one
  unfold sublinearSepSheetGradLaplaceConstant
  positivity

theorem sublinearSepSheetGradLaplaceConstant_mono {κ κ' : ℝ} (h : κ ≤ κ') :
    sublinearSepSheetGradLaplaceConstant κ ≤ sublinearSepSheetGradLaplaceConstant κ' := by
  have ha := sublinearSepSheetGradHeat_ge_one
  unfold sublinearSepSheetGradLaplaceConstant
  have h2 : 0 ≤ 32 * sublinearSepSheetGradHeat ^ 2 := by positivity
  nlinarith

/-- A weighted maximum of `(R - |x - c|) u(x)` on `D̄_R(c)` (the vendored
private `exists_weighted_max_ball`, reproved). -/
theorem sublinear_sep_sheet_grad_weighted_max {u : ℂ → ℝ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hu : ContinuousOn u (closedBall c R)) (hc : 0 < u c) :
    ∃ q ∈ ball c R, 0 < u q ∧
      R * u c ≤ (R - dist q c) * u q ∧
      ∀ y ∈ ball q ((R - dist q c) / 2), y ∈ ball c R ∧ u y ≤ 2 * u q := by
  have hcont : ContinuousOn (fun x => (R - dist x c) * u x) (closedBall c R) :=
    (continuousOn_const.sub (continuous_id.dist continuous_const).continuousOn).mul hu
  obtain ⟨q, hq, hmax⟩ := (isCompact_closedBall c R).exists_isMaxOn
    ⟨c, mem_closedBall_self hR.le⟩ hcont
  have hmaxc : R * u c ≤ (R - dist q c) * u q := by
    have h := hmax (mem_closedBall_self hR.le)
    change (R - dist c c) * u c ≤ (R - dist q c) * u q at h
    simpa only [dist_self, sub_zero] using h
  have hpos : 0 < (R - dist q c) * u q := (mul_pos hR hc).trans_le hmaxc
  have hdist : dist q c ≤ R := mem_closedBall.mp hq
  have hρ : 0 < R - dist q c := by
    by_contra hn
    have he : R - dist q c = 0 := by linarith
    rw [he, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  have huq : 0 < u q := (mul_pos_iff_of_pos_left hρ).mp hpos
  refine ⟨q, mem_ball.mpr (by linarith), huq, hmaxc, ?_⟩
  intro y hy
  have hyq : dist y q < (R - dist q c) / 2 := mem_ball.mp hy
  have hyc : dist y c < R := by linarith [dist_triangle y q c]
  refine ⟨mem_ball.mpr hyc, ?_⟩
  have hm : (R - dist y c) * u y ≤ (R - dist q c) * u q :=
    hmax (mem_closedBall.mpr hyc.le)
  have hweight : (R - dist q c) / 2 ≤ R - dist y c := by
    linarith [dist_triangle y q c]
  by_cases hy0 : 0 ≤ u y
  · have hm' := mul_le_mul_of_nonneg_right hweight hy0
    nlinarith [hm]
  · linarith

/-- The Laplacian of the vendored ball cutoff on the plane. -/
theorem sublinear_sep_sheet_grad_cutoff_laplacian {c : ℂ} {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (x : ℂ) :
    ‖Laplacian.laplacian (ballCutoff c r R) x‖ ≤ 2 * ballCutoffFDeriv2Bound r R := by
  have he : Laplacian.laplacian (ballCutoff c r R) x =
      ballCutoffFDeriv2 c r R x 1 1 + ballCutoffFDeriv2 c r R x I I := by
    rw [laplacian_eq_iteratedFDeriv_complexPlane]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      fderiv_ballCutoff, fderiv_ballCutoffFDeriv]
  have hb := norm_ballCutoffFDeriv2_le (center := c) hr hrR x
  have entry (v : ℂ) (hv : ‖v‖ = 1) :
      ‖ballCutoffFDeriv2 c r R x v v‖ ≤ ballCutoffFDeriv2Bound r R := by
    calc ‖ballCutoffFDeriv2 c r R x v v‖
        ≤ ‖ballCutoffFDeriv2 c r R x v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖ballCutoffFDeriv2 c r R x‖ * ‖v‖ * ‖v‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖ballCutoffFDeriv2 c r R x‖ := by rw [hv, mul_one, mul_one]
      _ ≤ ballCutoffFDeriv2Bound r R := hb
  rw [he]
  calc ‖ballCutoffFDeriv2 c r R x 1 1 + ballCutoffFDeriv2 c r R x I I‖
      ≤ ‖ballCutoffFDeriv2 c r R x 1 1‖ + ‖ballCutoffFDeriv2 c r R x I I‖ := norm_add_le _ _
    _ ≤ ballCutoffFDeriv2Bound r R + ballCutoffFDeriv2Bound r R :=
        add_le_add (entry 1 (by simp)) (entry I (by simp))
    _ = 2 * ballCutoffFDeriv2Bound r R := by ring

/-- The heat-kernel gradient bound at the center of a disk, for a cutoff of `f`
(the vendored private `norm_fderiv_center_le_of_laplacian_bound` on the plane). -/
theorem sublinear_sep_sheet_grad_center_estimate {f : ℂ → ℝ} {c : ℂ} {R t M D B : ℝ}
    (hR : 0 < R) (ht : 0 < t)
    (hf : ContDiffOn ℝ 2 f (ball c R))
    (hM : ∀ x ∈ ball c R, ‖f x‖ ≤ M)
    (hD : ∀ x ∈ ball c R, ‖fderiv ℝ f x‖ ≤ D)
    (hB : ∀ x ∈ ball c R, ‖Laplacian.laplacian f x‖ ≤ B) :
    ‖fderiv ℝ f c‖ ≤ (Real.sqrt t)⁻¹ * heatC1 ℂ * M +
      2 * (B + 2 * ballCutoffFDerivBound (R / 4) (R / 2) * D +
        2 * ballCutoffFDeriv2Bound (R / 4) (R / 2) * M) * heatC1 ℂ * Real.sqrt t := by
  let χ := ballCutoff c (R / 4) (R / 2)
  let g : ℂ → ℝ := fun x => χ x • f x
  have hr : 0 ≤ R / 4 := by positivity
  have hrR : R / 4 < R / 2 := by linarith
  have hχ : ContDiff ℝ 2 χ := (ballCutoff_contDiff c (R / 4) (R / 2)).of_le (by
      change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
      exact WithTop.coe_le_coe.mpr le_top)
  have hsupp : tsupport g ⊆ closedBall c (R / 2) :=
    (tsupport_smul_subset_left χ f).trans (ballCutoff_tsupport_subset_closedBall hr hrR)
  have hsupp' : tsupport g ⊆ ball c R := by
    intro x hx
    exact mem_ball.mpr ((mem_closedBall.mp (hsupp hx)).trans_lt (by linarith))
  have hg : ContDiff ℝ 2 g :=
    (hχ.contDiffOn.smul hf).contDiff_of_tsupport_subset isOpen_ball hsupp'
  have hgcs : HasCompactSupport g := (ballCutoff_hasCompactSupport hr hrR).smul_right
  have hc : c ∈ ball c R := mem_ball_self hR
  have hM0 : 0 ≤ M := (norm_nonneg (f c)).trans (hM c hc)
  have hD0 : 0 ≤ D := (norm_nonneg (fderiv ℝ f c)).trans (hD c hc)
  have hB0 : 0 ≤ B := (norm_nonneg (Laplacian.laplacian f c)).trans (hB c hc)
  have hK1 := ballCutoffFDerivBound_nonneg hr hrR
  have hK2 := ballCutoffFDeriv2Bound_nonneg hr hrR
  have hχnorm (x : ℂ) : ‖χ x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (ballCutoff_mem_Icc c (R / 4) (R / 2) x).1]
    exact (ballCutoff_mem_Icc c (R / 4) (R / 2) x).2
  have hgnorm (x : ℂ) : ‖g x‖ ≤ M := by
    by_cases hx : x ∈ ball c R
    · calc
        ‖g x‖ = ‖χ x‖ * ‖f x‖ := norm_smul _ _
        _ ≤ 1 * M := mul_le_mul (hχnorm x) (hM x hx) (norm_nonneg _) (by norm_num)
        _ = M := one_mul M
    · have he : g x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hsupp' h))
      simpa only [he, norm_zero] using hM0
  have hχD (x : ℂ) : ‖fderiv ℝ χ x‖ ≤ ballCutoffFDerivBound (R / 4) (R / 2) := by
    rw [show χ = ballCutoff c (R / 4) (R / 2) from rfl, fderiv_ballCutoff]
    exact norm_ballCutoffFDeriv_le hr hrR x
  have hχB (x : ℂ) : ‖Laplacian.laplacian χ x‖ ≤ 2 * ballCutoffFDeriv2Bound (R / 4) (R / 2) :=
    sublinear_sep_sheet_grad_cutoff_laplacian hr hrR x
  have hgB (x : ℂ) : ‖Laplacian.laplacian g x‖ ≤
      B + 2 * ballCutoffFDerivBound (R / 4) (R / 2) * D +
        2 * ballCutoffFDeriv2Bound (R / 4) (R / 2) * M := by
    by_cases hx : x ∈ ball c R
    · have hh := hχ.contDiffAt.norm_laplacian_fun_smul_le
        ((hf x hx).contDiffAt (isOpen_ball.mem_nhds hx))
      have hm := mul_le_mul (hχnorm x) (hB x hx) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      have hd := mul_le_mul (hχD x) (hD x hx) (norm_nonneg _) hK1
      have hb := mul_le_mul (hχB x) (hM x hx) (norm_nonneg _) (by positivity)
      dsimp [g] at *
      nlinarith only [hh, hm, hd, hb]
    · have hz : g =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp
        (fun h => hx (hsupp' h))
      have he := (laplacian_congr_nhds hz).self_of_nhds
      rw [he]
      change ‖Laplacian.laplacian (fun _ : ℂ => (0 : ℝ)) x‖ ≤ _
      simp only [laplacian_const, Pi.zero_apply, norm_zero]
      positivity
  have heq : g =ᶠ[𝓝 c] f := by
    filter_upwards [ball_mem_nhds c (by positivity : 0 < R / 4)] with x hx
    dsimp [g, χ]
    rw [ballCutoff_eq_one_of_mem_closedBall hr hrR (ball_subset_closedBall hx), one_mul]
  rw [← heq.fderiv_eq]
  exact norm_fderiv_le_of_laplacian_bound hg hgcs ht hgnorm hgB c

/-- The absorption step of the interior estimate (real arithmetic only). -/
theorem sublinear_sep_sheet_grad_absorb {a k h d K R ρ L M Q s : ℝ}
    (ha : 1 ≤ a) (hk : 1 ≤ k) (hh0 : 0 ≤ h) (hha : h ≤ a) (hdk : d ≤ k)
    (hK : 0 ≤ K) (hρ : 0 < ρ) (hρR : ρ ≤ R / 2) (hL : 0 < L) (hM0 : 0 ≤ M)
    (hKQ : K * R + 43 * k ≤ Q) (hs : s = ρ / (8 * a * Q))
    (hg : L ≤ s⁻¹ * h * M + 2 * (K * (2 * L) + 2 * (32 * d / (3 * ρ)) * (2 * L) +
      2 * (1408 * d / (9 * ρ ^ 2)) * M) * h * s) :
    ρ * L ≤ (16 * a ^ 2 * Q + 4) * M := by
  have hR : 0 < R := by linarith
  have ha0 : 0 < a := by linarith
  have hk0 : 0 < k := by linarith
  have hKR : 0 ≤ K * R := mul_nonneg hK hR.le
  have hQ : 0 < Q := by linarith
  have ha' : a ≠ 0 := ha0.ne'
  have hQ' : Q ≠ 0 := hQ.ne'
  have hρ' : ρ ≠ 0 := hρ.ne'
  have T1 : s⁻¹ * h * M ≤ 8 * a ^ 2 * Q * M / ρ := by
    have e : s⁻¹ * h * M = 8 * a * Q * h * M / ρ := by
      rw [hs, inv_div]
      ring
    rw [e, div_le_div_iff_of_pos_right hρ]
    calc 8 * a * Q * h * M = (8 * a * Q * M) * h := by ring
      _ ≤ (8 * a * Q * M) * a := mul_le_mul_of_nonneg_left hha (by positivity)
      _ = 8 * a ^ 2 * Q * M := by ring
  have T2 : 2 * (K * (2 * L)) * h * s ≤ L / 4 := by
    have e : 2 * (K * (2 * L)) * h * s = K * L * h * ρ / (2 * a * Q) := by
      rw [hs]
      field_simp
      ring
    rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
    have e1 : K * h * ρ ≤ K * a * (R / 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hha hK) hρR hρ.le (by positivity)
    have e2 : K * a * (R / 2) ≤ a * Q / 2 := by
      have h1 : K * R ≤ Q := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 ha0.le
      calc K * a * (R / 2) = a * (K * R) / 2 := by ring
        _ ≤ a * Q / 2 := by linarith
    calc K * L * h * ρ * 4 = 4 * L * (K * h * ρ) := by ring
      _ ≤ 4 * L * (a * Q / 2) := mul_le_mul_of_nonneg_left (e1.trans e2) (by positivity)
      _ = L * (2 * a * Q) := by ring
  have hdh : d * h ≤ k * a := by
    have h1 : d * h ≤ k * h := mul_le_mul_of_nonneg_right hdk hh0
    have h2 : k * h ≤ k * a := mul_le_mul_of_nonneg_left hha hk0.le
    linarith
  have h43 : 43 * k ≤ Q := by linarith
  have T3 : 2 * (2 * (32 * d / (3 * ρ)) * (2 * L)) * h * s ≤ L / 4 := by
    have e : 2 * (2 * (32 * d / (3 * ρ)) * (2 * L)) * h * s =
        32 * d * L * h / (3 * a * Q) := by
      rw [hs]
      field_simp
      ring
    rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
    have e3 : 128 * (d * h) ≤ 3 * a * Q := by
      have h1 := mul_le_mul_of_nonneg_left h43 (by positivity : (0 : ℝ) ≤ 3 * a)
      have h2 : 3 * a * (43 * k) = 129 * (k * a) := by ring
      have h3 : 0 ≤ k * a := by positivity
      linarith
    calc 32 * d * L * h * 4 = L * (128 * (d * h)) := by ring
      _ ≤ L * (3 * a * Q) := mul_le_mul_of_nonneg_left e3 hL.le
  have T4 : 2 * (2 * (1408 * d / (9 * ρ ^ 2)) * M) * h * s ≤ 2 * M / ρ := by
    have e : 2 * (2 * (1408 * d / (9 * ρ ^ 2)) * M) * h * s =
        704 * d * M * h / (9 * a * Q * ρ) := by
      rw [hs]
      field_simp
      ring
    rw [e, div_le_div_iff₀ (by positivity) hρ]
    have e3 : 704 * (d * h) ≤ 18 * a * Q := by
      have h1 := mul_le_mul_of_nonneg_left h43 (by positivity : (0 : ℝ) ≤ 18 * a)
      have h2 : 18 * a * (43 * k) = 774 * (k * a) := by ring
      have h3 : 0 ≤ k * a := by positivity
      linarith
    calc 704 * d * M * h * ρ = (M * ρ) * (704 * (d * h)) := by ring
      _ ≤ (M * ρ) * (18 * a * Q) := mul_le_mul_of_nonneg_left e3 (mul_nonneg hM0 hρ.le)
      _ = 2 * M * (9 * a * Q * ρ) := by ring
  have split : s⁻¹ * h * M + 2 * (K * (2 * L) + 2 * (32 * d / (3 * ρ)) * (2 * L) +
      2 * (1408 * d / (9 * ρ ^ 2)) * M) * h * s =
      s⁻¹ * h * M + 2 * (K * (2 * L)) * h * s +
        2 * (2 * (32 * d / (3 * ρ)) * (2 * L)) * h * s +
        2 * (2 * (1408 * d / (9 * ρ ^ 2)) * M) * h * s := by ring
  rw [split] at hg
  have hsum : 8 * a ^ 2 * Q * M / ρ + 2 * M / ρ = (8 * a ^ 2 * Q + 2) * M / ρ := by ring
  have hLρ : L ≤ 2 * ((8 * a ^ 2 * Q + 2) * M / ρ) := by
    linarith only [hg, T1, T2, T3, T4, hsum]
  calc ρ * L ≤ ρ * (2 * ((8 * a ^ 2 * Q + 2) * M / ρ)) := mul_le_mul_of_nonneg_left hLρ hρ.le
    _ = (16 * a ^ 2 * Q + 4) * M := by
      field_simp
      ring

/-- **Interior gradient estimate for `|Δf| ≤ K |∇f|`.** A `C²` function on
`D_R(c)` with `|f| ≤ M` and `|Δf| ≤ K |∇f|` satisfies
`R |∇f(c)| ≤ Ψ(κ) M` for every `κ ≥ K R`. -/
theorem sublinear_sep_sheet_grad_laplace_interior {f : ℂ → ℝ} {c : ℂ} {R K M κ : ℝ}
    (hR : 0 < R) (hK : 0 ≤ K) (hκ : K * R ≤ κ)
    (hf : ContDiffOn ℝ 2 f (ball c R))
    (hM : ∀ x ∈ ball c R, |f x| ≤ M)
    (hΔ : ∀ x ∈ ball c R, |Laplacian.laplacian f x| ≤ K * ‖fderiv ℝ f x‖) :
    R * ‖fderiv ℝ f c‖ ≤ sublinearSepSheetGradLaplaceConstant κ * M := by
  have hc : c ∈ ball c R := mem_ball_self hR
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM c hc)
  have hκ0 : 0 ≤ κ := (mul_nonneg hK hR.le).trans hκ
  by_cases hzero : ‖fderiv ℝ f c‖ = 0
  · rw [hzero, mul_zero]
    exact mul_nonneg (sublinearSepSheetGradLaplaceConstant_pos hκ0).le hM0
  have hdc : 0 < ‖fderiv ℝ f c‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
  have hu : ContinuousOn (fun x => ‖fderiv ℝ f x‖) (closedBall c (R / 2)) := by
    intro x hx
    have hxb : x ∈ ball c R := mem_ball.mpr
      ((mem_closedBall.mp hx).trans_lt (by linarith))
    exact (((hf x hxb).contDiffAt (isOpen_ball.mem_nhds hxb)).fderiv_right
      (m := 1) (by norm_num)).continuousAt.norm.continuousWithinAt
  obtain ⟨q, hq, hL, hmax, hnear⟩ := sublinear_sep_sheet_grad_weighted_max
    (R := R / 2) (by positivity) hu hdc
  obtain ⟨ρ, hρ_def⟩ : ∃ ρ : ℝ, ρ = R / 2 - dist q c := ⟨_, rfl⟩
  obtain ⟨L, hL_def⟩ : ∃ L : ℝ, L = ‖fderiv ℝ f q‖ := ⟨_, rfl⟩
  rw [← hρ_def, ← hL_def] at hmax
  rw [← hL_def] at hL
  rw [← hρ_def] at hnear
  have hρ : 0 < ρ := by rw [hρ_def]; exact sub_pos.mpr (mem_ball.mp hq)
  have hρR : ρ ≤ R / 2 := by rw [hρ_def]; linarith [dist_nonneg (x := q) (y := c)]
  have hsub : ball q (ρ / 2) ⊆ ball c R := by
    intro y hy
    exact mem_ball.mpr ((mem_ball.mp (hnear y hy).1).trans (by linarith))
  have hD : ∀ y ∈ ball q (ρ / 2), ‖fderiv ℝ f y‖ ≤ 2 * L := by
    intro y hy
    rw [hL_def]
    exact (hnear y hy).2
  have hB : ∀ y ∈ ball q (ρ / 2), ‖Laplacian.laplacian f y‖ ≤ K * (2 * L) := by
    intro y hy
    rw [Real.norm_eq_abs]
    exact (hΔ y (hsub hy)).trans (mul_le_mul_of_nonneg_left (hD y hy) hK)
  have ha := sublinearSepSheetGradHeat_ge_one
  have hk := sublinearSepSheetGradCutoff_ge_one
  have hh0 : 0 ≤ heatC1 ℂ := heatC1_nonneg
  have hha : heatC1 ℂ ≤ sublinearSepSheetGradHeat := by
    unfold sublinearSepSheetGradHeat
    linarith
  have hdk : CutoffProfile.derivBound ≤ sublinearSepSheetGradCutoff := by
    unfold sublinearSepSheetGradCutoff
    linarith
  obtain ⟨Q, hQ_def⟩ : ∃ Q : ℝ, Q = κ + 43 * sublinearSepSheetGradCutoff := ⟨_, rfl⟩
  have hQ : 0 < Q := by rw [hQ_def]; positivity
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = ρ / (8 * sublinearSepSheetGradHeat * Q) := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hs_def]; positivity
  have hg := sublinear_sep_sheet_grad_center_estimate (c := q) (R := ρ / 2) (t := s ^ 2)
    (M := M) (D := 2 * L) (B := K * (2 * L)) (by positivity) (by positivity) (hf.mono hsub)
    (fun y hy => by rw [Real.norm_eq_abs]; exact hM y (hsub hy)) hD hB
  rw [Real.sqrt_sq hs.le, ← hL_def] at hg
  have hb1 : ballCutoffFDerivBound (ρ / 2 / 4) (ρ / 2 / 2) =
      32 * CutoffProfile.derivBound / (3 * ρ) := by
    unfold ballCutoffFDerivBound
    field_simp
    ring
  have hb2 : ballCutoffFDeriv2Bound (ρ / 2 / 4) (ρ / 2 / 2) =
      1408 * CutoffProfile.derivBound / (9 * ρ ^ 2) := by
    unfold ballCutoffFDeriv2Bound
    field_simp
    ring
  rw [hb1, hb2] at hg
  have hρL := sublinear_sep_sheet_grad_absorb ha hk hh0 hha hdk hK hρ hρR hL hM0
    (by rw [hQ_def]; linarith) hs_def hg
  have hΨ : sublinearSepSheetGradLaplaceConstant κ =
      32 * sublinearSepSheetGradHeat ^ 2 * Q + 8 := by
    rw [sublinearSepSheetGradLaplaceConstant, hQ_def]
  rw [hΨ]
  linarith only [hmax, hρL]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.sublinear_sep_sheet_grad_weighted_max
#print axioms TwoAxisHelicoid.sublinear_sep_sheet_grad_cutoff_laplacian
#print axioms TwoAxisHelicoid.sublinear_sep_sheet_grad_center_estimate
#print axioms TwoAxisHelicoid.sublinear_sep_sheet_grad_absorb
#print axioms TwoAxisHelicoid.sublinear_sep_sheet_grad_laplace_interior
