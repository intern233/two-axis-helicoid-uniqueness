import TwoAxisHelicoid.OtherHalfThm14
import TwoAxisHelicoid.HalfSpaceOtherHalfPushoff
import TwoAxisHelicoid.HalfSpaceSouthCapExit

/-!
The intervening disk and sphere argument follows HalfSpaceOtherHalfThm14.
At its use of the physical supporting halfspace we retain the known shell
location and the upper bound for the height on the chosen boundary arc.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Topology ContDiff RealInnerProductSpace Manifold

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Half-space arithmetic & region-disjointness helpers -/

private lemma halfSpace_otherHalfBandMap_add_two_pi (ρ φ z : ℝ) :
    otherHalfBandMap (ρ, φ + 2 * Real.pi, z) = otherHalfBandMap (ρ, φ, z) := by
  ext i; fin_cases i <;> simp [otherHalfBandMap, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma halfSpace_inner_decomp (V_s c_s x : 𝔼) :
    ⟪V_s, x - c_s⟫ = x 2 - ⟪verticalUnit - V_s, x⟫ - ⟪V_s, c_s⟫ := by
  have hdot : ⟪verticalUnit, x⟫ = x 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [verticalUnit, dotProduct, Fin.sum_univ_three]
  rw [inner_sub_right, inner_sub_left, hdot]
  ring

private lemma halfSpace_slab_of_top_le {V_s c_s x : 𝔼} {ρstar H_slab M_u : ℝ}
    (hnonneg : 0 ≤ ⟪V_s, x - c_s⟫)
    (hx_norm : ‖x‖ ≤ 2 * ρstar) (hx2_le : x 2 ≤ M_u)
    (hMu_H : M_u ≤ H_slab / 4) (hcs_H : |⟪V_s, c_s⟫| ≤ H_slab / 4)
    (hTilt_H : 2 * ρstar * ‖verticalUnit - V_s‖ ≤ H_slab / 4) :
    |⟪V_s, x - c_s⟫| ≤ 3 * H_slab / 4 := by
  rw [abs_of_nonneg hnonneg, halfSpace_inner_decomp]
  have hcs := (abs_le.mp hcs_H).1
  have h1 : |⟪verticalUnit - V_s, x⟫| ≤ ‖verticalUnit - V_s‖ * ‖x‖ :=
    abs_real_inner_le_norm _ _
  have h2 : ‖verticalUnit - V_s‖ * ‖x‖ ≤ ‖verticalUnit - V_s‖ * (2 * ρstar) :=
    mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _)
  have h2' : ‖verticalUnit - V_s‖ * (2 * ρstar) ≤ H_slab / 4 := by linarith [hTilt_H]
  have h3 := (abs_le.mp (h1.trans (h2.trans h2'))).1
  linarith

private lemma halfSpace_slab_of_abs_le {V_s c_s x : 𝔼} {ρstar H_slab : ℝ}
    (hx_norm : ‖x‖ ≤ 2 * ρstar) (hx2_abs : |x 2| ≤ H_slab / 4)
    (hcs_H : |⟪V_s, c_s⟫| ≤ H_slab / 4)
    (hTilt_H : 2 * ρstar * ‖verticalUnit - V_s‖ ≤ H_slab / 4) :
    |⟪V_s, x - c_s⟫| ≤ 3 * H_slab / 4 := by
  rw [halfSpace_inner_decomp]
  have h1 : |⟪verticalUnit - V_s, x⟫| ≤ ‖verticalUnit - V_s‖ * ‖x‖ :=
    abs_real_inner_le_norm _ _
  have h2 : ‖verticalUnit - V_s‖ * ‖x‖ ≤ ‖verticalUnit - V_s‖ * (2 * ρstar) :=
    mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _)
  have h2' : ‖verticalUnit - V_s‖ * (2 * ρstar) ≤ H_slab / 4 := by linarith [hTilt_H]
  have h3 := abs_le.mp (h1.trans (h2.trans h2'))
  have h4 := abs_le.mp hx2_abs
  have h5 := abs_le.mp hcs_H
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma halfSpace_vert_of_slab {V_s c_s x : 𝔼} {ρstar H_slab : ℝ}
    (hρ_pos : 0 < ρstar) (hH_le : H_slab ≤ otherHalfLemmaBHMax ρstar / 2)
    (hx_norm : ‖x‖ ≤ 2 * ρstar) (hslab : |⟪V_s, x - c_s⟫| ≤ H_slab)
    (hcs_H : |⟪V_s, c_s⟫| ≤ H_slab / 4)
    (hTilt_H : 2 * ρstar * ‖verticalUnit - V_s‖ ≤ H_slab / 4) :
    |x 2| < ρstar / 2 := by
  have hdec := halfSpace_inner_decomp V_s c_s x
  have h1 : |⟪verticalUnit - V_s, x⟫| ≤ H_slab / 4 := by
    have ha := abs_real_inner_le_norm (verticalUnit - V_s) x
    have hb := mul_le_mul_of_nonneg_left hx_norm (norm_nonneg (verticalUnit - V_s))
    linarith
  have h2 := abs_le.mp hslab
  have h3 := abs_le.mp h1
  have h4 := abs_le.mp hcs_H
  have hHmax := otherHalf_thm14_HMax_lt hρ_pos
  have hx2_le : |x 2| ≤ 3 * H_slab / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

private lemma halfSpace_proj_gt_of_sphere_slab {V_s c_s x : 𝔼} {ρstar R_D H_slab : ℝ}
    (hρ_pos : 0 < ρstar) (hRD_lo : 7 * ρstar / 4 < R_D) (hRD_hi : R_D < 15 * ρstar / 8)
    (hH_le : H_slab ≤ otherHalfLemmaBHMax ρstar / 2)
    (hx_lo : R_D - ρstar / 16 ≤ ‖x‖) (hx_hi : ‖x‖ ≤ 2 * ρstar)
    (hslab : |⟪V_s, x - c_s⟫| ≤ H_slab)
    (hcs_H : |⟪V_s, c_s⟫| ≤ H_slab / 4)
    (hTilt_H : 2 * ρstar * ‖verticalUnit - V_s‖ ≤ H_slab / 4) :
    19 * ρstar / 16 < ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv x)‖ := by
  have hx2 := halfSpace_vert_of_slab hρ_pos hH_le hx_hi hslab hcs_H hTilt_H
  have hsq : ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv x)‖ ^ 2 =
      ‖x‖ ^ 2 - (x 2) ^ 2 := by
    have hre : (spatialGraphProjection 0 1 (surfaceCartesianEquiv x)).re = x 0 := rfl
    have him : (spatialGraphProjection 0 1 (surfaceCartesianEquiv x)).im = x 1 := rfl
    rw [EuclideanSpace.norm_sq_eq, Complex.sq_norm, Complex.normSq_apply, hre, him]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    ring
  have h27 : 27 * ρstar / 16 < ‖x‖ := by linarith
  have hx2_sq : (x 2) ^ 2 ≤ (ρstar / 2) ^ 2 := by
    have := abs_lt.mp hx2; nlinarith
  nlinarith [hsq, h27, hx2_sq, hρ_pos, norm_nonneg (spatialGraphProjection 0 1 (surfaceCartesianEquiv x))]

private lemma halfSpace_W_disjoint_ne
    {M : Type*} [TopologicalSpace M]
    {Y : M → Fin 3 → ℝ} {W : TopologicalSpace.Opens M} (F : W ≃ₜ ball (0:ℂ) 1)
    {ρstar φ₁ : ℝ} (hρ_pos : 0 < ρstar)
    {u gl : ℝ × ℝ → ℝ} {αU αG : ℝ × ℝ → M}
    (hαU_W : ∀ x ∈ Ioo (9 * ρstar / 16 - ρstar / 32) (39 * ρstar / 32 + ρstar / 32) ×ˢ
        Ioo (φ₁ - Real.pi / 8 - Real.pi / 16) (φ₁ + Real.pi / 8 + Real.pi / 16), αU x ∈ (W : Set M))
    (hαG_W : ∀ x ∈ Ioo (9 * ρstar / 16 - ρstar / 32) (39 * ρstar / 32 + ρstar / 32) ×ˢ
        Ioo (φ₁ - Real.pi / 8 - Real.pi / 16) (φ₁ + Real.pi / 8 + Real.pi / 16), αG x ∈ (W : Set M))
    (hαU_Y : ∀ x ∈ Ioo (9 * ρstar / 16 - ρstar / 32) (39 * ρstar / 32 + ρstar / 32) ×ˢ
        Ioo (φ₁ - Real.pi / 8 - Real.pi / 16) (φ₁ + Real.pi / 8 + Real.pi / 16),
      Y (αU x) = otherHalfBandMap (x.1, x.2, u x))
    (hαG_Y : ∀ x ∈ Ioo (9 * ρstar / 16 - ρstar / 32) (39 * ρstar / 32 + ρstar / 32) ×ˢ
        Ioo (φ₁ - Real.pi / 8 - Real.pi / 16) (φ₁ + Real.pi / 8 + Real.pi / 16),
      Y (αG x) = otherHalfBandMap (x.1, x.2, gl x))
    (hne : ∀ x ∈ Icc (9 * ρstar / 16) (39 * ρstar / 32) ×ˢ Icc (φ₁ - Real.pi / 8) (φ₁ + Real.pi / 8),
      gl x ≠ u x)
    {W₁ W₂ : Set ℂ}
    (hW₁_cl : closure W₁ ⊆
      (fun x => if hx : x ∈ Ioo (9 * ρstar / 16 - ρstar / 32) (39 * ρstar / 32 + ρstar / 32) ×ˢ
        Ioo (φ₁ - Real.pi / 8 - Real.pi / 16) (φ₁ + Real.pi / 8 + Real.pi / 16)
        then (F ⟨αU x, hαU_W x hx⟩).1 else 0) ''
      (Icc (9 * ρstar / 16) (39 * ρstar / 32) ×ˢ Icc (φ₁ - Real.pi / 8) (φ₁ + Real.pi / 8)))
    (hW₂_cl : closure W₂ ⊆
      (fun x => if hx : x ∈ Ioo (9 * ρstar / 16 - ρstar / 32) (39 * ρstar / 32 + ρstar / 32) ×ˢ
        Ioo (φ₁ - Real.pi / 8 - Real.pi / 16) (φ₁ + Real.pi / 8 + Real.pi / 16)
        then (F ⟨αG x, hαG_W x hx⟩).1 else 0) ''
      (Icc (9 * ρstar / 16) (39 * ρstar / 32) ×ˢ Icc (φ₁ - Real.pi / 8) (φ₁ + Real.pi / 8))) :
    Disjoint (closure W₁) (closure W₂) := by
  classical
  rw [Set.disjoint_left]
  intro w hw1 hw2
  obtain ⟨x₁, hx₁, hfx1⟩ := hW₁_cl hw1
  obtain ⟨x₂, hx₂, hfx2⟩ := hW₂_cl hw2
  have hx1R : x₁ ∈ Ioo (9 * ρstar / 16 - ρstar / 32) (39 * ρstar / 32 + ρstar / 32) ×ˢ
      Ioo (φ₁ - Real.pi / 8 - Real.pi / 16) (φ₁ + Real.pi / 8 + Real.pi / 16) :=
    ⟨⟨by linarith only [hx₁.1.1, hρ_pos], by linarith only [hx₁.1.2, hρ_pos]⟩,
     ⟨by linarith only [hx₁.2.1, Real.pi_pos], by linarith only [hx₁.2.2, Real.pi_pos]⟩⟩
  have hx2R : x₂ ∈ Ioo (9 * ρstar / 16 - ρstar / 32) (39 * ρstar / 32 + ρstar / 32) ×ˢ
      Ioo (φ₁ - Real.pi / 8 - Real.pi / 16) (φ₁ + Real.pi / 8 + Real.pi / 16) :=
    ⟨⟨by linarith only [hx₂.1.1, hρ_pos], by linarith only [hx₂.1.2, hρ_pos]⟩,
     ⟨by linarith only [hx₂.2.1, Real.pi_pos], by linarith only [hx₂.2.2, Real.pi_pos]⟩⟩
  simp only [hx1R, ↓reduceDIte] at hfx1
  simp only [hx2R, ↓reduceDIte] at hfx2
  have heqF : F ⟨αU x₁, hαU_W x₁ hx1R⟩ = F ⟨αG x₂, hαG_W x₂ hx2R⟩ :=
    Subtype.ext (hfx1.trans hfx2.symm)
  have hαeq : αU x₁ = αG x₂ := congrArg Subtype.val (F.injective heqF)
  have hYeq : otherHalfBandMap (x₁.1, x₁.2, u x₁) = otherHalfBandMap (x₂.1, x₂.2, gl x₂) := by
    rw [← hαU_Y x₁ hx1R, ← hαG_Y x₂ hx2R, hαeq]
  have hproj := congrArg (spatialGraphProjection 0 1) hYeq
  rw [spatialGraphProjection_otherHalfBandMap, spatialGraphProjection_otherHalfBandMap] at hproj
  have hnorm := congrArg norm hproj
  simp only [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by linarith only [hx₁.1.1, hρ_pos] : 0 ≤ x₁.1),
    Real.norm_of_nonneg (by linarith only [hx₂.1.1, hρ_pos] : 0 ≤ x₂.1),
    Complex.norm_exp_ofReal_mul_I, mul_one] at hnorm
  have hexp : Complex.exp ((x₁.2 : ℂ) * I) = Complex.exp ((x₂.2 : ℂ) * I) :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by linarith only [hx₁.1.1, hρ_pos] : x₁.1 ≠ 0))
      (by simpa [hnorm] using hproj)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hdiff : x₁.2 - x₂.2 = (n : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im (show ((x₁.2 - x₂.2 : ℝ) : ℂ) * I = ((n : ℝ) * (2 * Real.pi) : ℝ) * I by
      push_cast; linear_combination hn)
    simpa using this
  have hlt2pi : |x₁.2 - x₂.2| < 2 * Real.pi := abs_lt.mpr
    ⟨by linarith only [hx₁.2.1, hx₂.2.2, Real.pi_pos], by linarith only [hx₁.2.2, hx₂.2.1, Real.pi_pos]⟩
  have hn0 : n = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    rw [hdiff, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)] at hlt2pi
    nlinarith only [h1, hlt2pi, Real.pi_pos]
  rw [hn0, Int.cast_zero, zero_mul] at hdiff
  have hx_eq : x₁ = x₂ := Prod.ext hnorm (by linarith only [hdiff])
  have h2eq : u x₁ = gl x₂ := congrArg (fun p : Fin 3 → ℝ => p 2) hYeq
  rw [hx_eq] at h2eq
  exact hne x₂ hx₂ h2eq.symm

private lemma halfSpace_U_regions_disjoint
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {Y : M → Fin 3 → ℝ} (hY_cont : Continuous Y)
    {S_D : Set M} {W : TopologicalSpace.Opens M} (F : W ≃ₜ ball (0:ℂ) 1)
    {Ψ : ℂ → Fin 3 → ℝ} (hΨ_cont : ContinuousOn Ψ (ball (0:ℂ) 1))
    (hΨ_eq : ∀ w (hw : w ∈ ball (0:ℂ) 1), Ψ w = Y (F.symm ⟨w, hw⟩).1)
    {ρstar R_D : ℝ} (hρ_pos : 0 < ρstar) (hRD_Ioo : R_D ∈ Ioo (7 * ρstar / 4) (15 * ρstar / 8))
    (hSD_comp : IsCompact (closure S_D))
    (hSD_maps : ∀ q ∈ S_D, coordinateToEuclidean (Y q) ∈ ball (0:𝔼) R_D)
    (hW_SD : (W : Set M) ⊆ S_D)
    (hKD_W : closure S_D ∩ (coordinateToEuclidean ∘ Y) ⁻¹' closedBall (0:𝔼) (R_D - ρstar / 16) ⊆ (W : Set M))
    {V_s c_s : 𝔼} {H_slab : ℝ}
    (hH_le : H_slab ≤ otherHalfLemmaBHMax ρstar / 2)
    (hcs_H : |⟪V_s, c_s⟫| ≤ H_slab / 4)
    (hTilt_H : 2 * ρstar * ‖verticalUnit - V_s‖ ≤ H_slab / 4) :
    let U_in : Set ℂ := {w : ℂ | w ∈ ball (0:ℂ) 1 ∧
      ‖spatialGraphProjection 0 1 (Ψ w)‖ < 11 * ρstar / 16 ∧
      |⟪V_s, coordinateToEuclidean (Ψ w) - c_s⟫| < H_slab}
    let U_out : Set ℂ := {w : ℂ | w ∈ ball (0:ℂ) 1 ∧
      19 * ρstar / 16 < ‖spatialGraphProjection 0 1 (Ψ w)‖ ∧
      |⟪V_s, coordinateToEuclidean (Ψ w) - c_s⟫| < H_slab}
    IsOpen U_in ∧ IsOpen U_out ∧ Disjoint (closure U_in) (closure U_out) := by
  intro U_in U_out
  have hXcont : Continuous (coordinateToEuclidean ∘ Y) := coordinateToEuclidean.continuous.comp hY_cont
  have hΨ_slab_cont : ContinuousOn (fun w => |⟪V_s, coordinateToEuclidean (Ψ w) - c_s⟫|) (ball (0:ℂ) 1) :=
    (ContinuousOn.inner continuousOn_const
      ((coordinateToEuclidean.continuous.comp_continuousOn hΨ_cont).sub continuousOn_const)).abs
  have hUin_open : IsOpen U_in := by
    have h1 := ((spatialGraphProjection 0 1).continuous.comp_continuousOn hΨ_cont).norm.isOpen_inter_preimage
      isOpen_ball (isOpen_Iio (a := 11 * ρstar / 16))
    have h2 := hΨ_slab_cont.isOpen_inter_preimage isOpen_ball (isOpen_Iio (a := H_slab))
    simpa [U_in, Set.inter_def, and_assoc] using h1.inter h2
  have hUout_open : IsOpen U_out := by
    have h1 := ((spatialGraphProjection 0 1).continuous.comp_continuousOn hΨ_cont).norm.isOpen_inter_preimage
      isOpen_ball (isOpen_Ioi (a := 19 * ρstar / 16))
    have h2 := hΨ_slab_cont.isOpen_inter_preimage isOpen_ball (isOpen_Iio (a := H_slab))
    simpa [U_out, Set.inter_def, and_assoc] using h1.inter h2
  -- Show `K_in := {q ∈ closure W | ‖Π(Y q)‖ ≤ 11 ρ*/16 ∧ |⟪V_s, X q - c_s⟫| ≤ H_slab}` is compact and `⊆ W`!
  let K_in : Set M := {q ∈ closure (W : Set M) |
    ‖spatialGraphProjection 0 1 (Y q)‖ ≤ 11 * ρstar / 16 ∧
    |⟪V_s, coordinateToEuclidean (Y q) - c_s⟫| ≤ H_slab}
  have hKin_closed : IsClosed K_in :=
    isClosed_closure.inter
      ((isClosed_le ((spatialGraphProjection 0 1).continuous.comp hY_cont).norm continuous_const).inter
        (isClosed_le (f := fun q => |⟪V_s, coordinateToEuclidean (Y q) - c_s⟫|)
          (Continuous.abs (Continuous.inner continuous_const (hXcont.sub continuous_const))) continuous_const))
  have hKin_comp : IsCompact K_in :=
    (hSD_comp.of_isClosed_subset isClosed_closure (closure_mono hW_SD)).of_isClosed_subset hKin_closed
      fun _ h => h.1
  have hKin_sub_W : K_in ⊆ (W : Set M) := by
    intro q ⟨hqcl, hqproj, hqslab⟩
    by_contra hqnotW
    have hq_clSD : q ∈ closure S_D := closure_mono hW_SD hqcl
    have hq_norm_le : ‖coordinateToEuclidean (Y q)‖ ≤ R_D :=
      (isClosed_le hXcont.norm continuous_const).closure_subset_iff.mpr
        (fun p hp => (mem_ball_zero_iff.mp (hSD_maps p hp)).le) hq_clSD
    have hq_norm_ge : R_D - ρstar / 16 < ‖coordinateToEuclidean (Y q)‖ := by
      by_contra hle; push Not at hle
      exact hqnotW (hKD_W ⟨hq_clSD, mem_closedBall_zero_iff.mpr hle⟩)
    have hgt := halfSpace_proj_gt_of_sphere_slab hρ_pos hRD_Ioo.1 hRD_Ioo.2 hH_le
      hq_norm_ge.le (by linarith [hq_norm_le, hRD_Ioo.2]) hqslab hcs_H hTilt_H
    have hrew : spatialGraphProjection 0 1 (surfaceCartesianEquiv (coordinateToEuclidean (Y q))) =
        spatialGraphProjection 0 1 (Y q) := by rw [surfaceCartesian_toEuclidean]
    rw [hrew] at hgt
    linarith
  -- Therefore `F '' (Subtype.val ⁻¹' K_in)` is a compact subset of `ball 0 1` containing `U_in`!
  let C_in : Set ℂ := (fun q : W => (F q).1) '' (Subtype.val ⁻¹' K_in)
  have hCin_comp : IsCompact C_in := by
    have hpre_comp : IsCompact ((Subtype.val : W → M) ⁻¹' K_in) := by
      have him : ((fun q : K_in => (⟨q.1, hKin_sub_W q.2⟩ : W)) '' univ) = (Subtype.val : W → M) ⁻¹' K_in := by
        ext q; constructor
        · rintro ⟨⟨x, hx⟩, -, hq⟩; rw [← hq]; exact hx
        · intro hq; exact ⟨⟨q.1, hq⟩, mem_univ _, Subtype.ext rfl⟩
      rw [← him]
      let : CompactSpace K_in := isCompact_iff_compactSpace.mp hKin_comp
      exact isCompact_univ.image (continuous_subtype_val.subtype_mk _)
    exact hpre_comp.image (continuous_subtype_val.comp F.continuous)
  have hUin_sub_Cin : U_in ⊆ C_in := by
    intro w ⟨hw_ball, hw_proj, hw_slab⟩
    refine ⟨F.symm ⟨w, hw_ball⟩, ?_, by simp⟩
    have hqeq := hΨ_eq w hw_ball
    exact ⟨subset_closure (F.symm ⟨w, hw_ball⟩).2, hqeq ▸ hw_proj.le, hqeq ▸ hw_slab.le⟩
  have hCin_sub_ball : C_in ⊆ ball (0:ℂ) 1 := by
    rintro _ ⟨q, -, rfl⟩; exact (F q).2
  have hUin_cl_ball : closure U_in ⊆ ball (0:ℂ) 1 :=
    (closure_minimal hUin_sub_Cin hCin_comp.isClosed).trans hCin_sub_ball
  refine ⟨hUin_open, hUout_open, ?_⟩
  rw [Set.disjoint_left]
  intro w hw1 hw2
  have hw_ball : w ∈ ball (0:ℂ) 1 := hUin_cl_ball hw1
  have hcont_n : ContinuousAt (fun z => ‖spatialGraphProjection 0 1 (Ψ z)‖) w :=
    ((spatialGraphProjection 0 1).continuous.comp_continuousOn hΨ_cont).norm.continuousAt
      (isOpen_ball.mem_nhds hw_ball)
  have hle : ‖spatialGraphProjection 0 1 (Ψ w)‖ ≤ 11 * ρstar / 16 := by
    by_contra hgt; push Not at hgt
    obtain ⟨z, hz_nhd, hz_in⟩ := mem_closure_iff_nhds.mp hw1 _ (hcont_n.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgt))
    simp only [mem_preimage, mem_Ioi] at hz_nhd; linarith only [hz_nhd, hz_in.2.1]
  have hge : 19 * ρstar / 16 ≤ ‖spatialGraphProjection 0 1 (Ψ w)‖ := by
    by_contra hlt; push Not at hlt
    obtain ⟨z, hz_nhd, hz_out⟩ := mem_closure_iff_nhds.mp hw2 _ (hcont_n.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt))
    simp only [mem_preimage, mem_Iio] at hz_nhd; linarith only [hz_nhd, hz_out.2.1]
  linarith only [hle, hge, hρ_pos]

/-! ### 2. Main Half-Space Theorem 1.4 -/

set_option maxHeartbeats 1600000 in
/-- A halfspace condition restricted to the south-facing material in the outer spherical shell suffices for uniqueness of the interleaving sheet. -/
theorem a_halfspace_bound_only_along_south_cap_spherical_material_arcs_from_the_prescribed_main_turn_to_one_prescribed_interleaving_sheet_forces_the_other_half_conclusion
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (hpath : ∀ a b : M, Joined a b)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {V : Set M} (openV : IsOpen V)
    (H : closedBall (0:ℂ) 1 ≃ₜ closure V)
    (hH : ∀ z : closedBall (0:ℂ) 1, z.1 ∈ ball (0:ℂ) 1 ↔ (H z).1 ∈ V)
    {m : ℕ} (hm_pos : 1 ≤ m) {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ} {g : Fin m → ℝ × ℝ → ℝ}
    (hS : OtherHalfOrderedSheets r_in r_out φ_a φ_b u g)
    {ρstar : ℝ} (hρ_pos : 0 < ρstar)
    (hr_in : otherHalfCs * r_in ≤ ρstar / 4)
    (hr_out : 2 * ρstar ≤ r_out)
    (hφ_span : φ_a + 10 * Real.pi ≤ φ_b)
    (hG_2val : OtherHalfTwoValuedGraph r_in ((φ_a + φ_b) / 2 - Real.pi) u)
    (away : ∀ q ∈ frontier V, 4 * ρstar < dist (coordinateToEuclidean (Y q)) 0)
    (hU_in_V : ∀ x ∈ Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi),
      ∃ q ∈ V, Y q = otherHalfBandMap (x.1, x.2, u x))
    (hG_in_V : ∀ l : Fin m, ∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b,
      ∃ q ∈ V, Y q = otherHalfBandMap (x.1, x.2, g l x))
    (hE1_cover : ∀ q ∈ V, Y q ∈ otherHalfBandSpace r_in r_out φ_a φ_b u →
      ∃ l : Fin m, ∃ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b,
        Y q = otherHalfBandMap (x.1, x.2, g l x))
    {N_V : M → 𝔼} (hNV_cont : ContinuousOn N_V V)
    (hNV_unit : ∀ q ∈ V, TubeUnitNormalAt Y q (N_V q))
    (hNV_up_U : ∀ x ∈ Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi),
      ∀ q ∈ V, Y q = otherHalfBandMap (x.1, x.2, u x) → 0 < N_V q 2)
    (hNV_ne_G : ∀ l : Fin m, ∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b,
      ∀ q ∈ V, Y q = otherHalfBandMap (x.1, x.2, g l x) → N_V q 2 ≠ 0)
    {V_s c_s : SurfaceEuclideanSpace} {H_slab M_u : ℝ}
    (hH_pos : 0 < H_slab) (hH_le : H_slab ≤ otherHalfLemmaBHMax ρstar / 2)
    (hV_unit : ‖V_s‖ = 1) (hV_tilt : ‖verticalUnit - V_s‖ ≤ otherHalfLemmaBTiltMax)
    (hV_half : ∀R∈Ioo (7*ρstar/4) (15*ρstar/8),∀r₀∈Ioo (R/2) r_out,∀r₁∈Ioo (R/2) r_out,
      ∀l:Fin m,∀γ:ℝ→M,ContinuousOn γ (Icc (0:ℝ) 1) →
      Y (γ 0)=otherHalfBandMap (r₀,φ_b+15*Real.pi/8,u (r₀,φ_b+15*Real.pi/8)) →
      Y (γ 1)=otherHalfBandMap (r₁,φ_b-Real.pi/4,g l (r₁,φ_b-Real.pi/4)) →
      (∀t∈Icc (0:ℝ) 1,γ t∈V ∧ ‖coordinateToEuclidean (Y (γ t))‖=R ∧ Y (γ t) 2≤M_u) →
      ∀t∈Icc (0:ℝ) 1,0≤⟪V_s,coordinateToEuclidean (Y (γ t))-c_s⟫)
    (hMu_nn : 0 ≤ M_u) (hMu_H : M_u ≤ H_slab / 4)
    (hcs_H : |⟪V_s, c_s⟫| ≤ H_slab / 4)
    (hTilt_H : 2 * ρstar * ‖verticalUnit - V_s‖ ≤ H_slab / 4)
    (hCs_H : otherHalfCs * r_in ≤ H_slab / 4)
    (hu_bound : ∀ x ∈ Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi), |u x| ≤ M_u)
    (hu_lip_r : ∀ φ ∈ Icc φ_a (φ_b + 2 * Real.pi), ∀ ρ₁ ∈ Icc r_in r_out, ∀ ρ₂ ∈ Icc r_in r_out,
      |u (ρ₁, φ) - u (ρ₂, φ)| ≤ (1 / 100 : ℝ) * |ρ₁ - ρ₂|)
    (hg_lip_r : ∀ l : Fin m, ∀ ρ₁ ∈ Icc (77 * ρstar / 64) (15 * ρstar / 8),
      ∀ ρ₂ ∈ Icc (77 * ρstar / 64) (15 * ρstar / 8),
      |g l (ρ₁, φ_b - Real.pi / 4) - g l (ρ₂, φ_b - Real.pi / 4)| ≤ (1 / 100 : ℝ) * |ρ₁ - ρ₂|) :
    m = 1 ∧ ∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b,
      ∀ q ∈ V, Y q = otherHalfBandMap (x.1, x.2, g ⟨0, by omega⟩ x) → N_V q 2 < 0 := by
  classical
  let X : M → 𝔼 := coordinateToEuclidean ∘ Y
  have hXcont : Continuous X := coordinateToEuclidean.continuous.comp embedded.continuous
  have hr_in_pos : 0 < r_in := hS.band.r_in_pos
  have h5r_lt_Cs : 5 * r_in < otherHalfCs * r_in :=
    mul_lt_mul_of_pos_right otherHalf_thm14_Cs_gt_five hr_in_pos
  have h5r : 5 * r_in < ρstar / 4 := h5r_lt_Cs.trans_le hr_in
  have hr_in_le4 : r_in ≤ ρstar / 4 := by linarith only [h5r, hr_in_pos]
  let φ₁ : ℝ := (φ_a + φ_b) / 2
  have hφ₁_in : φ_a + 4 * Real.pi ≤ φ₁ ∧ φ₁ ≤ φ_b - 4 * Real.pi :=
    ⟨by dsimp [φ₁]; linarith only [hφ_span, Real.pi_pos], by dsimp [φ₁]; linarith only [hφ_span, Real.pi_pos]⟩
  have hφ₁_in5 : φ_a + 5 * Real.pi ≤ φ₁ ∧ φ₁ ≤ φ_b - 5 * Real.pi :=
    ⟨by dsimp [φ₁]; linarith only [hφ_span], by dsimp [φ₁]; linarith only [hφ_span]⟩
  let DomU : Set (ℝ × ℝ) := Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi)
  let Strip : Set (ℝ × ℝ) := otherHalfBandStrip r_in r_out φ_a φ_b
  have hStrip_DomU : Strip ⊆ DomU := fun x hx =>
    ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, by linarith [hx.2.2, Real.pi_pos]⟩⟩
  let instNE : Nonempty M := by
    obtain ⟨q, _, _⟩ := hU_in_V (r_in, φ_a)
      ⟨⟨le_rfl, hS.band.radii.le⟩, ⟨le_rfl, by linarith [hS.band.angles, Real.pi_pos]⟩⟩
    exact ⟨q⟩
  -- Sheet lifts `αU` and `αG l`
  have hαU_lift : (∀ x ∈ DomU, invFun Y (otherHalfBandMap (x.1, x.2, u x)) ∈ V ∧
      Y (invFun Y (otherHalfBandMap (x.1, x.2, u x))) = otherHalfBandMap (x.1, x.2, u x)) ∧
      ContinuousOn (fun x => invFun Y (otherHalfBandMap (x.1, x.2, u x))) DomU := by
    have hspec : ∀ x ∈ DomU, invFun Y (otherHalfBandMap (x.1, x.2, u x)) ∈ V ∧
        Y (invFun Y (otherHalfBandMap (x.1, x.2, u x))) = otherHalfBandMap (x.1, x.2, u x) := fun x hx => by
      obtain ⟨q, hqV, hYq⟩ := hU_in_V x hx
      have heq : invFun Y (otherHalfBandMap (x.1, x.2, u x)) = q := by
        rw [← hYq]; exact leftInverse_invFun embedded.injective q
      rw [heq]; exact ⟨hqV, hYq⟩
    refine ⟨hspec, ?_⟩
    rw [continuousOn_iff_continuous_domRestrict]
    have hcomp : Continuous (Y ∘ fun x : DomU => invFun Y (otherHalfBandMap (x.1.1, x.1.2, u x.1))) := by
      have heq : (Y ∘ fun x : DomU => invFun Y (otherHalfBandMap (x.1.1, x.1.2, u x.1))) =
          fun x : DomU => otherHalfBandMap (x.1.1, x.1.2, u x.1) := by
        funext x; exact (hspec x.1 x.2).2
      rw [heq]
      exact otherHalfBandMap_continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).prodMk
            (continuousOn_iff_continuous_domRestrict.mp hS.band.continuousU)))
    exact embedded.isEmbedding.continuous_iff.mpr hcomp
  let αU : ℝ × ℝ → M := fun x => invFun Y (otherHalfBandMap (x.1, x.2, u x))
  have hαU_spec := hαU_lift.1
  have hαU_cont := hαU_lift.2
  have hαG_lift : ∀ l : Fin m,
      (∀ x ∈ Strip, invFun Y (otherHalfBandMap (x.1, x.2, g l x)) ∈ V ∧
        Y (invFun Y (otherHalfBandMap (x.1, x.2, g l x))) = otherHalfBandMap (x.1, x.2, g l x)) ∧
      ContinuousOn (fun x => invFun Y (otherHalfBandMap (x.1, x.2, g l x))) Strip := fun l => by
    have hspec : ∀ x ∈ Strip, invFun Y (otherHalfBandMap (x.1, x.2, g l x)) ∈ V ∧
        Y (invFun Y (otherHalfBandMap (x.1, x.2, g l x))) = otherHalfBandMap (x.1, x.2, g l x) := fun x hx => by
      obtain ⟨q, hqV, hYq⟩ := hG_in_V l x hx
      have heq : invFun Y (otherHalfBandMap (x.1, x.2, g l x)) = q := by
        rw [← hYq]; exact leftInverse_invFun embedded.injective q
      rw [heq]; exact ⟨hqV, hYq⟩
    refine ⟨hspec, ?_⟩
    rw [continuousOn_iff_continuous_domRestrict]
    have hcomp : Continuous (Y ∘ fun x : Strip => invFun Y (otherHalfBandMap (x.1.1, x.1.2, g l x.1))) := by
      have heq : (Y ∘ fun x : Strip => invFun Y (otherHalfBandMap (x.1.1, x.1.2, g l x.1))) =
          fun x : Strip => otherHalfBandMap (x.1.1, x.1.2, g l x.1) := by
        funext x; exact (hspec x.1 x.2).2
      rw [heq]
      exact otherHalfBandMap_continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).prodMk
            (continuousOn_iff_continuous_domRestrict.mp (hS.continuousG l))))
    exact embedded.isEmbedding.continuous_iff.mpr hcomp
  let αG : Fin m → ℝ × ℝ → M := fun l x => invFun Y (otherHalfBandMap (x.1, x.2, g l x))
  have hG_sign_const : ∀ l : Fin m,
      (∀ x ∈ Strip, 0 < N_V (αG l x) 2) ∨ (∀ x ∈ Strip, N_V (αG l x) 2 < 0) := fun l =>
    otherHalf_thm14_sheet_sign_const
      (hNV_cont.comp (hαG_lift l).2 fun x hx => ((hαG_lift l).1 x hx).1)
      (fun x hx => hNV_ne_G l x hx (αG l x) ((hαG_lift l).1 x hx).1 ((hαG_lift l).1 x hx).2)
  have hG_bound : ∀ l : Fin m, ∀ x ∈ Strip, |g l x| ≤ M_u := fun l x hx => by
    have hb := hS.between l x hx
    have h1 := abs_le.mp (hu_bound (x.1, x.2 + 2 * Real.pi)
      ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨by linarith [hx.2.1, Real.pi_pos], by linarith [hx.2.2]⟩⟩)
    have h2 := abs_le.mp (hu_bound x (hStrip_DomU hx))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hMu_lt_R4 : M_u < (7 * ρstar / 4) / 4 := by
    have := otherHalf_thm14_HMax_lt hρ_pos; linarith
  -- Assume for contradiction `¬ (m = 1 ∧ g 0 oppositely oriented)`.
  by_contra hcontra
  -- Step 1: Generic radii `R_D ∈ (7ρ*/4, 15ρ*/8)`, `R_Ω ∈ (2ρ*, 3ρ*)`, disk `S_D` and `Db`.
  obtain ⟨R_D, hRD_Ioo, _, hRD_comp⟩ := thin_slab_transverse_subball_closed_disk_generic
    embedded.continuous regular minimal openV H hH (0:𝔼)
    (by linarith only [hρ_pos] : 0 < 7 * ρstar / 4)
    (by linarith only [hρ_pos] : 7 * ρstar / 4 < 15 * ρstar / 8)
    (fun q hq => by linarith only [away q hq, hρ_pos])
  obtain ⟨R_Ω, hRΩ_Ioo, hRΩ_trans⟩ := minimal_surface_exists_regular_radius regular minimal (0:𝔼)
    (by linarith only [hρ_pos] : 0 ≤ 2 * ρstar) (by linarith only [hρ_pos] : 2 * ρstar < 3 * ρstar)
  have hR_pos : 0 < R_D := by linarith only [hRD_Ioo.1, hρ_pos]
  have hRD_lt_RΩ : R_D < R_Ω := by linarith only [hRD_Ioo.2, hRΩ_Ioo.1, hρ_pos]
  have hx12_strip : (3 * r_in / 2, φ₁) ∈ Strip :=
    ⟨⟨by linarith only [hr_in_pos], by linarith only [hr_in_le4, hr_out, hρ_pos]⟩,
     ⟨by linarith only [hφ₁_in.1, Real.pi_pos], by linarith only [hφ₁_in.2, Real.pi_pos]⟩⟩
  let y₀ : M := αU (3 * r_in / 2, φ₁)
  have hy₀_V : y₀ ∈ V := (hαU_spec _ (hStrip_DomU hx12_strip)).1
  have hy₀_norm : ‖X y₀‖ < 5 * r_in := by
    change ‖coordinateToEuclidean (Y y₀)‖ < _
    rw [(hαU_spec _ (hStrip_DomU hx12_strip)).2]
    exact otherHalfTwoValued_norm_lt hG_2val ⟨⟨by linarith only [hr_in_pos], by linarith only [hr_in_pos]⟩,
      ⟨by dsimp only [φ₁]; linarith only [Real.pi_pos], by dsimp only [φ₁]; linarith only [Real.pi_pos]⟩⟩
  have hy₀_ballRD : X y₀ ∈ ball (0:𝔼) R_D :=
    mem_ball_zero_iff.mpr (by linarith only [hy₀_norm, h5r, hRD_Ioo.1, hρ_pos])
  let S_D : Set M := connectedComponentIn (V ∩ X ⁻¹' ball (0:𝔼) R_D) y₀
  obtain ⟨hSD_open, hy₀_SD, _, hSD_comp, hSD_maps, hSD_fr, Db, hDb⟩ := hRD_comp y₀ hy₀_V hy₀_ballRD
  have hSD_subV : S_D ⊆ V := (connectedComponentIn_subset _ _).trans inter_subset_left
  have hclSD_subV : closure S_D ⊆ V := by
    intro q hqcl
    by_contra hnotV
    have hq_frV : q ∈ frontier V := ⟨closure_mono hSD_subV hqcl, by rwa [openV.interior_eq]⟩
    have hq_far : 4 * ρstar < dist (X q) 0 := away q hq_frV
    have hq_le : dist (X q) 0 ≤ R_D :=
      (isClosed_le (hXcont.dist continuous_const) continuous_const).closure_subset_iff.mpr
        (fun p hp => (mem_ball.mp (hSD_maps hp)).le) hqcl
    linarith only [hq_far, hq_le, hRD_Ioo.2, hρ_pos]
  -- Check `hαU_in_SD`: every `x ∈ DomU` with `‖X (αU x)‖ < R_D` lies in `S_D`!
  have hBand_norm_sq : ∀ (ρ φ z : ℝ),
      ‖coordinateToEuclidean (otherHalfBandMap (ρ, φ, z))‖ ^ 2 = ρ ^ 2 + z ^ 2 := fun ρ φ z => by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, coordinateToEuclidean_apply,
      otherHalfBandMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    nlinarith [Real.cos_sq_add_sin_sq φ]
  have hαU_in_SD : ∀ x ∈ DomU, ‖X (αU x)‖ < R_D → αU x ∈ S_D := by
    intro x hx hnorm_lt
    -- Connect `(3 * r_in / 2, φ₁)` to `(r_in, φ₁)` to `(r_in, x.2)` to `(x.1, x.2)` inside `V ∩ X⁻¹(ball 0 R_D)`!
    have hinner_in : ∀ φ ∈ Icc φ_a (φ_b + 2 * Real.pi), αU (r_in, φ) ∈ S_D := by
      have hseg1 : (fun φ => αU (r_in, φ)) '' Icc φ_a (φ_b + 2 * Real.pi) ⊆ V ∩ X ⁻¹' ball (0:𝔼) R_D := by
        rintro _ ⟨φ, hφ, rfl⟩
        have hdom : (r_in, φ) ∈ DomU := ⟨⟨le_rfl, hS.band.radii.le⟩, hφ⟩
        refine ⟨(hαU_spec _ hdom).1, mem_ball_zero_iff.mpr ?_⟩
        change ‖coordinateToEuclidean (Y (αU (r_in, φ)))‖ < R_D
        rw [(hαU_spec _ hdom).2]
        have hb := abs_le.mp (hu_bound _ hdom)
        have hsq : ‖coordinateToEuclidean (otherHalfBandMap (r_in, φ, u (r_in, φ)))‖ ^ 2 < R_D ^ 2 := by
          rw [hBand_norm_sq]; nlinarith [hr_in_le4, hRD_Ioo.1, hMu_lt_R4, hMu_nn, hb.1, hb.2, hρ_pos]
        nlinarith [hsq, hR_pos, norm_nonneg (coordinateToEuclidean (otherHalfBandMap (r_in, φ, u (r_in, φ))))]
      have hrad0 : (fun ρ => αU (ρ, φ₁)) '' Icc r_in (3 * r_in / 2) ⊆ V ∩ X ⁻¹' ball (0:𝔼) R_D := by
        rintro _ ⟨ρ, hρ, rfl⟩
        have hdom : (ρ, φ₁) ∈ DomU := ⟨⟨hρ.1, by linarith [hρ.2, hr_in_le4, hr_out, hρ_pos]⟩,
          ⟨by linarith [hφ₁_in.1, Real.pi_pos], by linarith [hφ₁_in.2, Real.pi_pos]⟩⟩
        refine ⟨(hαU_spec _ hdom).1, mem_ball_zero_iff.mpr ?_⟩
        change ‖coordinateToEuclidean (Y (αU (ρ, φ₁)))‖ < R_D
        rw [(hαU_spec _ hdom).2]
        have hb := abs_le.mp (hu_bound _ hdom)
        have hsq : ‖coordinateToEuclidean (otherHalfBandMap (ρ, φ₁, u (ρ, φ₁)))‖ ^ 2 < R_D ^ 2 := by
          rw [hBand_norm_sq]; nlinarith [hρ.1, hρ.2, hr_in_le4, hRD_Ioo.1, hMu_lt_R4, hMu_nn, hb.1, hb.2, hρ_pos]
        nlinarith [hsq, hR_pos, norm_nonneg (coordinateToEuclidean (otherHalfBandMap (ρ, φ₁, u (ρ, φ₁))))]
      have hr0_SD : αU (r_in, φ₁) ∈ S_D := by
        have hpc : IsPreconnected ((fun ρ => αU (ρ, φ₁)) '' Icc r_in (3 * r_in / 2)) :=
          isPreconnected_Icc.image _
            (hαU_cont.comp (continuous_id.prodMk continuous_const).continuousOn
              fun ρ hρ => ⟨⟨hρ.1, by linarith [hρ.2, hr_in_le4, hr_out, hρ_pos]⟩,
                ⟨by linarith [hφ₁_in.1, Real.pi_pos], by linarith [hφ₁_in.2, Real.pi_pos]⟩⟩)
        exact hpc.subset_connectedComponentIn ⟨3 * r_in / 2, ⟨by linarith, le_rfl⟩, rfl⟩ hrad0
          ⟨r_in, ⟨le_rfl, by linarith⟩, rfl⟩
      intro φ hφ
      have hpc : IsPreconnected ((fun ψ => αU (r_in, ψ)) '' Icc φ_a (φ_b + 2 * Real.pi)) :=
        isPreconnected_Icc.image _
          (hαU_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            fun ψ hψ => ⟨⟨le_rfl, hS.band.radii.le⟩, hψ⟩)
      dsimp only [S_D] at hr0_SD ⊢
      rw [connectedComponentIn_eq hr0_SD]
      exact hpc.subset_connectedComponentIn
        ⟨φ₁, ⟨by linarith [hφ₁_in.1, Real.pi_pos], by linarith [hφ₁_in.2, Real.pi_pos]⟩, rfl⟩
        hseg1 ⟨φ, hφ, rfl⟩
    have hray_in : (fun ρ => αU (ρ, x.2)) '' Icc r_in x.1 ⊆ V ∩ X ⁻¹' ball (0:𝔼) R_D := by
      rintro _ ⟨ρ, hρ, rfl⟩
      have hdom : (ρ, x.2) ∈ DomU := ⟨⟨hρ.1, hρ.2.trans hx.1.2⟩, hx.2⟩
      refine ⟨(hαU_spec _ hdom).1, mem_ball_zero_iff.mpr ?_⟩
      change ‖coordinateToEuclidean (Y (αU (ρ, x.2)))‖ < R_D
      rw [(hαU_spec _ hdom).2]
      by_cases hρ_small : ρ ≤ R_D / 2
      · have hb := abs_le.mp (hu_bound _ hdom)
        have hsq : ‖coordinateToEuclidean (otherHalfBandMap (ρ, x.2, u (ρ, x.2)))‖ ^ 2 < R_D ^ 2 := by
          rw [hBand_norm_sq]; nlinarith [hρ.1, hρ_small, hMu_lt_R4, hMu_nn, hb.1, hb.2, hRD_Ioo.1, hρ_pos]
        nlinarith [hsq, hR_pos, norm_nonneg (coordinateToEuclidean (otherHalfBandMap (ρ, x.2, u (ρ, x.2))))]
      · push Not at hρ_small
        have hx_sq : x.1 ^ 2 + u x ^ 2 < R_D ^ 2 := by
          have hnorm_lt' : ‖coordinateToEuclidean (Y (αU x))‖ < R_D := hnorm_lt
          have h1 : ‖coordinateToEuclidean (Y (αU x))‖ ^ 2 < R_D ^ 2 :=
            sq_lt_sq' (by linarith [norm_nonneg (coordinateToEuclidean (Y (αU x))), hR_pos]) hnorm_lt'
          rw [(hαU_spec x hx).2, hBand_norm_sq] at h1; exact h1
        rcases hρ.2.eq_or_lt with rfl | hlt
        · have hsq : ‖coordinateToEuclidean (otherHalfBandMap (x.1, x.2, u (x.1, x.2)))‖ ^ 2 < R_D ^ 2 := by
            rw [hBand_norm_sq]; exact hx_sq
          nlinarith [hsq, hR_pos, norm_nonneg (coordinateToEuclidean (otherHalfBandMap (x.1, x.2, u (x.1, x.2))))]
        · have hlip := hu_lip_r x.2 hx.2 x.1 hx.1 ρ hdom.1
          rw [abs_of_pos (sub_pos.mpr hlt)] at hlip
          have hb1 := hu_bound (ρ, x.2) hdom
          have hb2 := hu_bound x hx
          have hsum_u : |u x + u (ρ, x.2)| ≤ R_D / 2 := by
            have := abs_add_le (u x) (u (ρ, x.2)); linarith [hMu_lt_R4, hRD_Ioo.1]
          have hprod_u : |(u x - u (ρ, x.2)) * (u x + u (ρ, x.2))| ≤ (1 / 100 : ℝ) * (x.1 - ρ) * (R_D / 2) := by
            rw [abs_mul]; exact mul_le_mul hlip hsum_u (abs_nonneg _) (by linarith)
          have hdiff : (x.1 ^ 2 + u x ^ 2) - (ρ ^ 2 + u (ρ, x.2) ^ 2) =
              (x.1 - ρ) * (x.1 + ρ) + (u x - u (ρ, x.2)) * (u x + u (ρ, x.2)) := by ring
          have hlb : (x.1 - ρ) * R_D ≤ (x.1 - ρ) * (x.1 + ρ) :=
            mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hlt.le)
          have hlt_sq : ρ ^ 2 + u (ρ, x.2) ^ 2 < R_D ^ 2 := by
            have := (abs_le.mp hprod_u).1; nlinarith [hdiff, hlb, hx_sq, hlt, hR_pos]
          have hsq : ‖coordinateToEuclidean (otherHalfBandMap (ρ, x.2, u (ρ, x.2)))‖ ^ 2 < R_D ^ 2 := by
            rw [hBand_norm_sq]; exact hlt_sq
          nlinarith [hsq, hR_pos, norm_nonneg (coordinateToEuclidean (otherHalfBandMap (ρ, x.2, u (ρ, x.2))))]
    have hpc : IsPreconnected ((fun ρ => αU (ρ, x.2)) '' Icc r_in x.1) :=
      isPreconnected_Icc.image _
        (hαU_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun ρ hρ => ⟨⟨hρ.1, hρ.2.trans hx.1.2⟩, hx.2⟩)
    have hin_x2 : αU (r_in, x.2) ∈ S_D := hinner_in x.2 hx.2
    dsimp only [S_D] at hin_x2 ⊢
    rw [connectedComponentIn_eq hin_x2]
    exact hpc.subset_connectedComponentIn ⟨r_in, ⟨le_rfl, hx.1.1⟩, rfl⟩ hray_in ⟨x.1, ⟨hx.1.1, le_rfl⟩, rfl⟩
  -- Step 2: Invoke `halfSpace_southCap_exit_arc` to get exit arc `τ` hitting `g l` at `(ρ_exit, φ_cut)`!
  obtain ⟨ρ_start, ρ_exit, z_exit, τ, hρ_start_mem, hρ_exit_mem, hz_lo, hz_hi,
      hτ_cont, hτ_norm, hτ0_eq, hτ1_Y, hτ_Y2⟩ :=
    halfSpace_southCap_exit_arc embedded hSD_open hSD_maps hSD_fr Db hDb hr_in_pos hR_pos
      (by linarith only [hr_in_le4, hRD_Ioo.1, hρ_pos]) (by linarith only [hr_out, hRD_Ioo.2, hρ_pos])
      hMu_nn (by linarith only [hMu_lt_R4, hRD_Ioo.1]) (by linarith only [hφ_span, Real.pi_pos])
      hS.band.continuousU hu_bound hu_lip_r hS.band.strictSep
      hαU_cont (fun x hx => (hαU_spec x hx).2) hαU_in_SD
  let φ_cut : ℝ := φ_b - Real.pi / 4
  let φ_start : ℝ := φ_b + 15 * Real.pi / 8
  have hτ1_in_V : (Db (τ 1)).1 ∈ V := hclSD_subV (Db (τ 1)).2
  have hτ1_in_E1 : Y (Db (τ 1)).1 ∈ otherHalfBandSpace r_in r_out φ_a φ_b u := by
    rw [hτ1_Y]
    exact ⟨(ρ_exit, φ_cut, z_exit),
      ⟨⟨by linarith only [hr_in_le4, hRD_Ioo.1, hρ_exit_mem.1, hρ_pos], hρ_exit_mem.2⟩,
       ⟨by dsimp [φ_cut]; linarith only [hφ_span, Real.pi_pos], by dsimp [φ_cut]; linarith only [Real.pi_pos]⟩,
       hz_lo, hz_hi⟩, rfl⟩
  obtain ⟨l, x_ex, hx_ex_strip, hτ1_eqG⟩ := hE1_cover _ hτ1_in_V hτ1_in_E1
  have hx_ex_eq : x_ex = (ρ_exit, φ_cut) := by
    have h1 : otherHalfBandMap (x_ex.1, x_ex.2, g l x_ex) = otherHalfBandMap (ρ_exit, φ_cut, z_exit) :=
      hτ1_eqG.symm.trans hτ1_Y
    have hp := hS.band.map_injOn
      ⟨hx_ex_strip.1, hx_ex_strip.2, (hS.between l x_ex hx_ex_strip).1, (hS.between l x_ex hx_ex_strip).2⟩
      ⟨⟨by linarith only [hr_in_le4, hRD_Ioo.1, hρ_exit_mem.1, hρ_pos], hρ_exit_mem.2⟩,
       ⟨by dsimp [φ_cut]; linarith only [hφ_span, Real.pi_pos], by dsimp [φ_cut]; linarith only [Real.pi_pos]⟩,
       hz_lo, hz_hi⟩ h1
    exact Prod.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.1) hp) (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hp)
  have hτ1_αG : (Db (τ 1)).1 = αG l (ρ_exit, φ_cut) := by
    apply embedded.injective
    rw [hτ1_eqG, hx_ex_eq, ((hαG_lift l).1 (ρ_exit, φ_cut) (hx_ex_eq ▸ hx_ex_strip)).2]
  -- Step 3: 4-case sign choice `(use_plus, k₁, k₂, sgn₁, sgn₂)` so `k₁ ≠ k₂`!
  obtain ⟨use_plus, k₁, k₂, hk_ne, sgn₁, sgn₂, hsgn₁, hsgn₂, hwall₁, hwall₂, hNV_sign₁, hNV_sign₂⟩ :
      ∃ (use_plus : Bool) (k₁ k₂ : Fin (m + 1)), k₁ ≠ k₂ ∧
        ∃ sgn₁ sgn₂ : ℝ, (sgn₁ = 1 ∨ sgn₁ = -1) ∧ (sgn₂ = 1 ∨ sgn₂ = -1) ∧
          (∀ x ∈ Strip,
            let u_use := fun y : ℝ × ℝ => u (y.1, y.2 + if use_plus then 2 * Real.pi else 0)
            (sgn₁ = -1 → u_use x = otherHalfSubBandUpper u g k₁ x) ∧
            (sgn₁ = 1 → u_use x = otherHalfSubBandLower u g k₁ x)) ∧
          (∀ x ∈ Strip,
            (sgn₂ = -1 → g l x = otherHalfSubBandUpper u g k₂ x) ∧
            (sgn₂ = 1 → g l x = otherHalfSubBandLower u g k₂ x)) ∧
          (∀ x ∈ Strip,
            let α_use := fun y : ℝ × ℝ => αU (y.1, y.2 + if use_plus then 2 * Real.pi else 0)
            0 < sgn₁ * ((if use_plus then (1 : ℝ) else -1) * N_V (α_use x) 2)) ∧
          (∀ x ∈ Strip, 0 < sgn₂ * ((if use_plus then (1 : ℝ) else -1) * N_V (αG l x) 2)) := by
    rcases hG_sign_const l with hup | hdn
    · -- Case 1/2: `g l` co-oriented with `Σ₁` (`N_V > 0`), use `-N_V` (`use_plus = false`), `k₁ = 0`, `k₂ = l + 1`.
      refine ⟨false, ⟨0, by omega⟩, ⟨l.1 + 1, by omega⟩,
        fun h => by have := congrArg Fin.val h; dsimp at this; omega,
        -1, -1, Or.inr rfl, Or.inr rfl,
        fun x _ => ⟨fun _ => by simp [otherHalfSubBandUpper], fun h => by norm_num at h⟩,
        fun x _ => ⟨fun _ => by simp [otherHalfSubBandUpper], fun h => by norm_num at h⟩,
        fun x hx => by
          have hpos := hNV_up_U x (hStrip_DomU hx) (αU x) (hαU_spec x (hStrip_DomU hx)).1 (hαU_spec x (hStrip_DomU hx)).2
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; linarith,
        fun x hx => by simp only [Bool.false_eq_true, ↓reduceIte]; linarith [hup x hx]⟩
    · by_cases hm2 : 2 ≤ m
      · by_cases hl0 : l.1 = 0
        · -- Case 4: `2 ≤ m`, `l = 0`, `g 0` oppositely oriented → use `+N_V` (`use_plus = true`), `k₁ = m`, `k₂ = 1`!
          refine ⟨true, ⟨m, by omega⟩, ⟨1, by omega⟩,
            fun h => by have := congrArg Fin.val h; dsimp at this; omega,
            1, -1, Or.inl rfl, Or.inr rfl,
            fun x _ => ⟨fun h => by norm_num at h, fun _ => by simp [otherHalfSubBandLower]⟩,
            fun x _ => ⟨fun _ => by
              simp only [otherHalfSubBandUpper]
              congr 1; exact Fin.ext hl0, fun h => by norm_num at h⟩,
            fun x hx => by
              have hdom : (x.1, x.2 + 2 * Real.pi) ∈ DomU :=
                ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨by linarith [hx.2.1, Real.pi_pos], by linarith [hx.2.2]⟩⟩
              have hpos := hNV_up_U _ hdom (αU (x.1, x.2 + 2 * Real.pi))
                (hαU_spec _ hdom).1 (hαU_spec _ hdom).2
              simp only [↓reduceIte]; linarith,
            fun x hx => by simp only [↓reduceIte]; linarith [hdn x hx]⟩
        · -- Case 3: `2 ≤ m`, `1 ≤ l.1`, `g l` oppositely oriented → use `-N_V` (`use_plus = false`), `k₁ = 0`, `k₂ = l`!
          refine ⟨false, ⟨0, by omega⟩, ⟨l.1, by omega⟩,
            fun h => by have := congrArg Fin.val h; dsimp at this; omega,
            -1, 1, Or.inr rfl, Or.inl rfl,
            fun x _ => ⟨fun _ => by simp [otherHalfSubBandUpper], fun h => by norm_num at h⟩,
            fun x _ => ⟨fun h => by norm_num at h, fun _ => by
              have hlt : l.1 < m := l.2
              simp only [otherHalfSubBandLower, hlt, ↓reduceDIte]⟩,
            fun x hx => by
              have hpos := hNV_up_U x (hStrip_DomU hx) (αU x) (hαU_spec x (hStrip_DomU hx)).1 (hαU_spec x (hStrip_DomU hx)).2
              simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; linarith,
            fun x hx => by simp only [Bool.false_eq_true, ↓reduceIte]; linarith [hdn x hx]⟩
      · -- `m = 1` and `g 0` oppositely oriented contradicts `hcontra`!
        exfalso; apply hcontra
        have hm1 : m = 1 := by omega
        refine ⟨hm1, fun x hx q hqV hYq => ?_⟩
        have hl_eq : (⟨0, by omega⟩ : Fin m) = l := Fin.ext (by omega)
        rw [hl_eq] at hYq
        have hqeq : q = αG l x := embedded.injective (hYq.trans ((hαG_lift l).1 x hx).2.symm)
        rw [hqeq]; exact hdn x hx
  -- Unified shifted top/bottom wall `αU_use` and `u_use`!
  let δφ : ℝ := if use_plus then 2 * Real.pi else 0
  let u_use : ℝ × ℝ → ℝ := fun x => u (x.1, x.2 + δφ)
  let αU_use : ℝ × ℝ → M := fun x => αU (x.1, x.2 + δφ)
  have hshift_dom : ∀ x ∈ Strip, (x.1, x.2 + δφ) ∈ DomU := fun x hx => by
    dsimp [δφ]; cases use_plus
    · simpa only [Bool.false_eq_true, ↓reduceIte, add_zero] using hStrip_DomU hx
    · exact ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨by simp; linarith [hx.2.1, Real.pi_pos], by simp; linarith [hx.2.2]⟩⟩
  have hαU_use_Y : ∀ x ∈ Strip, Y (αU_use x) = otherHalfBandMap (x.1, x.2, u_use x) := fun x hx => by
    have h1 := (hαU_spec (x.1, x.2 + δφ) (hshift_dom x hx)).2
    change Y (αU_use x) = otherHalfBandMap (x.1, x.2 + δφ, u_use x) at h1
    rw [h1]; dsimp [δφ]; cases use_plus
    · simp
    · simpa using halfSpace_otherHalfBandMap_add_two_pi x.1 x.2 (u_use x)
  have hαU_use_cont : ContinuousOn αU_use Strip :=
    hαU_cont.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn hshift_dom
  have hαU_use_ne_G : ∀ x ∈ Strip, g l x ≠ u_use x := fun x hx => by
    dsimp [u_use, δφ]; split_ifs
    · exact ne_of_gt (hS.between l x hx).1
    · rw [add_zero]; exact ne_of_lt (hS.between l x hx).2
  -- Step 4: Node D6 (`otherHalf_lemmaII11`) connects `y₁ = αU_use (3 r_in / 2, φ₁)` to `y₂ = αG l (3 r_in / 2, φ₁)` inside `C_in`!
  let y₁ : M := αU_use (3 * r_in / 2, φ₁)
  let y₂ : M := αG l (3 * r_in / 2, φ₁)
  have hy₁_V : y₁ ∈ V := (hαU_spec _ (hshift_dom _ hx12_strip)).1
  have hy₂_V : y₂ ∈ V := ((hαG_lift l).1 _ hx12_strip).1
  have hy₁_in_2val : X y₁ ∈ otherHalfTwoValuedImage r_in (φ₁ - Real.pi) u := by
    refine ⟨(3 * r_in / 2, φ₁ + δφ), ⟨⟨by linarith, by linarith⟩, ?_⟩, ?_⟩
    · dsimp [δφ]; split_ifs <;> constructor <;> linarith [Real.pi_pos]
    · exact congrArg coordinateToEuclidean (hαU_spec _ (hshift_dom _ hx12_strip)).2.symm
  have hy₁_norm : ‖X y₁‖ < 5 * r_in := by
    obtain ⟨x, hx, hEq⟩ := hy₁_in_2val
    rw [← hEq]; exact otherHalfTwoValued_norm_lt hG_2val hx
  have hSd_in_V : otherHalfTwoValuedImage r_in (φ₁ - Real.pi) u ⊆ X '' V := by
    rintro _ ⟨x, hx, rfl⟩
    have hxDom : x ∈ DomU := ⟨⟨hx.1.1, by linarith only [hx.1.2, h5r, hr_out, hρ_pos]⟩,
      ⟨by linarith only [hx.2.1, hφ₁_in.1, Real.pi_pos], by linarith only [hx.2.2, hφ₁_in.2, Real.pi_pos]⟩⟩
    exact ⟨αU x, (hαU_spec x hxDom).1, congrArg coordinateToEuclidean (hαU_spec x hxDom).2⟩
  obtain ⟨hy₂_conn_in, _⟩ := otherHalf_lemmaII11 embedded hpath regular minimal openV H hH hG_2val
    (fun q hq => by linarith only [away q hq, hr_in, hρ_pos]) hSd_in_V hy₁_V hy₁_in_2val y₂ hy₂_V
    ⟨otherHalfBandMap (3 * r_in / 2, φ₁, g l (3 * r_in / 2, φ₁)),
      ⟨(3 * r_in / 2, φ₁, g l (3 * r_in / 2, φ₁)),
        ⟨⟨by linarith only [hr_in_pos], by linarith only [hr_in_pos]⟩,
          ⟨by dsimp only [φ₁]; linarith only [Real.pi_pos], by dsimp only [φ₁]; linarith only [Real.pi_pos]⟩,
          (hS.between l _ hx12_strip).1, (hS.between l _ hx12_strip).2⟩, rfl⟩,
      congrArg coordinateToEuclidean ((hαG_lift l).1 _ hx12_strip).2.symm⟩
  -- Note `y₁ ∈ S_D` (via `hαU_in_SD`) so `S_D` is ALSO the component of `y₁`!
  have hy₁_SD : y₁ ∈ S_D := hαU_in_SD _ (hshift_dom _ hx12_strip) (by linarith [hy₁_norm, h5r, hRD_Ioo.1, hρ_pos])
  let C_in : Set M := connectedComponentIn (V ∩ X ⁻¹' ball (0:𝔼) (otherHalfCs * r_in)) y₁
  have hy₁_in_Cin : y₁ ∈ V ∩ X ⁻¹' ball (0:𝔼) (otherHalfCs * r_in) :=
    ⟨hy₁_V, mem_ball_zero_iff.mpr (hy₁_norm.trans h5r_lt_Cs)⟩
  have hCin_subSD : C_in ⊆ S_D := by
    dsimp only [S_D] at hy₁_SD ⊢
    rw [connectedComponentIn_eq hy₁_SD]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hy₁_in_Cin)
      ((connectedComponentIn_subset _ _).trans (inter_subset_inter_right V
        (preimage_mono (ball_subset_ball (by linarith only [hr_in, hRD_Ioo.1, hρ_pos])))))
  have hy₂_SD : y₂ ∈ S_D := hCin_subSD hy₂_conn_in
  -- Step 5: Build the pushed-in South-Cap arc `z_in` + bridging arcs `seg₀, seg₁, arcU, arcG` inside `S_D ∩ U_out_M`!
  let U_out_M : Set M := { q : M |
    19 * ρstar / 16 < ‖spatialGraphProjection 0 1 (Y q)‖ ∧
    |⟪V_s, X q - c_s⟫| < H_slab }
  have hUoutM_open : IsOpen U_out_M :=
    (isOpen_lt continuous_const ((spatialGraphProjection 0 1).continuous.comp embedded.continuous).norm).inter
      (isOpen_lt (f := fun q => |⟪V_s, X q - c_s⟫|)
        (Continuous.abs (Continuous.inner continuous_const (hXcont.sub continuous_const))) continuous_const)
  let γ : ℝ→M:=fun t=>(Db (τ t)).1
  have γcont:ContinuousOn γ (Icc (0:ℝ) 1):=(continuous_subtype_val.comp Db.continuous).comp_continuousOn hτ_cont
  have γphysics(t:ℝ)(ht:t∈Icc (0:ℝ) 1):γ t∈V ∧ ‖X (γ t)‖=R_D ∧ Y (γ t) 2≤M_u:=by
    have hq_cl : (Db (τ t)).1 ∈ closure S_D := (Db (τ t)).2
    have hq_V : (Db (τ t)).1 ∈ V := hclSD_subV hq_cl
    have hq_fr : (Db (τ t)).1 ∈ frontier S_D := ⟨hq_cl, by
      rw [hSD_open.interior_eq]; intro hmem
      have hb := (hDb (τ t)).mpr hmem
      have h1 := hτ_norm t ht; rw [mem_ball_zero_iff] at hb; linarith only [h1, hb]⟩
    have hq_norm : ‖X (Db (τ t)).1‖ = R_D := mem_sphere_zero_iff_norm.mp (hSD_fr _ hq_fr)
    exact ⟨hq_V,hq_norm,hτ_Y2 t ht⟩
  have dom0:(ρ_start,φ_start)∈DomU:=
    ⟨⟨by linarith only [hρ_start_mem.1,hr_in_le4,hRD_Ioo.1,hρ_pos],hρ_start_mem.2.le⟩,
      ⟨by dsimp [φ_start];linarith only [hφ_span,Real.pi_pos],by dsimp [φ_start];linarith only [Real.pi_pos]⟩⟩
  have first:Y (γ 0)=otherHalfBandMap (ρ_start,φ_start,u (ρ_start,φ_start)):=by
    change Y (Db (τ 0)).1=_
    rw [hτ0_eq];exact (hαU_spec _ dom0).2
  have last:Y (γ 1)=otherHalfBandMap (ρ_exit,φ_cut,g l (ρ_exit,φ_cut)):=by
    change Y (Db (τ 1)).1=_
    simpa only [hx_ex_eq] using hτ1_eqG
  have actualHalf:=hV_half R_D hRD_Ioo ρ_start hρ_start_mem ρ_exit hρ_exit_mem l γ γcont first last γphysics
  have hτ_in_UoutM : ∀ t ∈ Icc (0:ℝ) 1, (Db (τ t)).1 ∈ U_out_M := fun t ht => by
    have hq_cl : (Db (τ t)).1 ∈ closure S_D := (Db (τ t)).2
    have hq_fr : (Db (τ t)).1 ∈ frontier S_D := ⟨hq_cl, by
      rw [hSD_open.interior_eq]; intro hmem
      have hb := (hDb (τ t)).mpr hmem
      have h1 := hτ_norm t ht; rw [mem_ball_zero_iff] at hb; linarith only [h1, hb]⟩
    have hq_norm : ‖X (Db (τ t)).1‖ = R_D := mem_sphere_zero_iff_norm.mp (hSD_fr _ hq_fr)
    have hq_slab34 : |⟪V_s, X (Db (τ t)).1 - c_s⟫| ≤ 3 * H_slab / 4 :=
      halfSpace_slab_of_top_le (actualHalf t ht) (by linarith only [hq_norm, hRD_Ioo.2, hρ_pos]) (hτ_Y2 t ht)
        hMu_H hcs_H hTilt_H
    have hq_proj := halfSpace_proj_gt_of_sphere_slab (x := X (Db (τ t)).1) hρ_pos hRD_Ioo.1 hRD_Ioo.2 hH_le
      (by linarith only [hq_norm, hρ_pos]) (by linarith only [hq_norm, hRD_Ioo.2, hρ_pos])
      (by linarith only [hq_slab34, hH_pos]) hcs_H hTilt_H
    have hrew : spatialGraphProjection 0 1 (surfaceCartesianEquiv (X (Db (τ t)).1)) =
        spatialGraphProjection 0 1 (Y (Db (τ t)).1) := by
      change spatialGraphProjection 0 1 (surfaceCartesianEquiv (coordinateToEuclidean (Y _))) = _
      rw [surfaceCartesian_toEuclidean]
    rw [hrew] at hq_proj
    exact ⟨hq_proj, by linarith only [hq_slab34, hH_pos]⟩
  -- Uniform radius `δ_rad ∈ (0, 1/2)` in `closedBall 0 1` around `τ '' Icc 0 1` mapping into `U_out_M`!
  let O_disk : Set (closedBall (0:ℂ) 1) := (fun z : closedBall (0:ℂ) 1 => (Db z).1) ⁻¹' U_out_M
  have hO_open : IsOpen O_disk := hUoutM_open.preimage (continuous_subtype_val.comp Db.continuous)
  have hτ_sub_O : τ '' Icc (0:ℝ) 1 ⊆ O_disk := by rintro _ ⟨t, ht, rfl⟩; exact hτ_in_UoutM t ht
  have hτ_comp : IsCompact (τ '' Icc (0:ℝ) 1) := isCompact_Icc.image_of_continuousOn hτ_cont
  -- By compactness of `τ '' Icc 0 1`, find `δ_rad ∈ (0, 1/2)` so every `δ_rad`-ball around `τ t` lies in `O_disk`!
  have hδ_rad_ex : ∃ δ_rad ∈ Ioo (0:ℝ) (1 / 2),
      ∀ t ∈ Icc (0:ℝ) 1, ∀ z : closedBall (0:ℂ) 1, ‖z.1 - (τ t).1‖ < δ_rad → (Db z).1 ∈ U_out_M := by
    have hcov : ∀ p ∈ τ '' Icc (0:ℝ) 1, ∃ r > 0, ball p r ⊆ O_disk := fun p hp =>
      Metric.isOpen_iff.mp hO_open p (hτ_sub_O hp)
    choose rad hrad_pos hrad_sub using hcov
    let rad' : closedBall (0:ℂ) 1 → ℝ := fun p => if hp : p ∈ τ '' Icc (0:ℝ) 1 then rad p hp / 2 else 1
    have hrad'_pos : ∀ p ∈ τ '' Icc (0:ℝ) 1, 0 < rad' p := fun p hp => by
      dsimp [rad']; simp only [hp, ↓reduceDIte]; exact half_pos (hrad_pos p hp)
    obtain ⟨F_set, hF_sub, hF_fin, hF_cov⟩ := hτ_comp.elim_finite_subcover_image
      (c := fun p => ball p (rad' p))
      (fun p _ => isOpen_ball) (fun p hp => mem_biUnion hp (mem_ball_self (hrad'_pos p hp)))
    let F_fin : Finset (closedBall (0:ℂ) 1) := hF_fin.toFinset
    have hF_ne : F_fin.Nonempty := by
      have h0 := hF_cov ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      obtain ⟨p, hpF, -⟩ := mem_iUnion₂.mp h0
      exact ⟨p, hF_fin.mem_toFinset.mpr hpF⟩
    let δ₀ : ℝ := F_fin.inf' hF_ne rad'
    have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hF_ne).mpr fun p hp =>
      hrad'_pos p (hF_sub (hF_fin.mem_toFinset.mp hp))
    refine ⟨min δ₀ (1 / 4), ⟨lt_min hδ₀_pos (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩, ?_⟩
    intro t ht z hz
    obtain ⟨p, hpF, htp⟩ := mem_iUnion₂.mp (hF_cov ⟨t, ht, rfl⟩)
    have hp_im : p ∈ τ '' Icc (0:ℝ) 1 := hF_sub hpF
    have hδ_le : min δ₀ (1 / 4) ≤ rad p hp_im / 2 := by
      refine (min_le_left _ _).trans ?_
      have h1 := Finset.inf'_le (f := rad') (hF_fin.mem_toFinset.mpr hpF)
      simpa only [rad', hp_im, ↓reduceDIte] using h1
    apply hrad_sub p hp_im
    rw [mem_ball]
    have htri := dist_triangle z (τ t) p
    have h1 : dist z (τ t) = ‖z.1 - (τ t).1‖ := by rw [Subtype.dist_eq, dist_eq_norm]
    have h2 : dist (τ t) p < rad p hp_im / 2 := by
      have h2' : dist (τ t) p < rad' p := mem_ball.mp htp
      simpa only [rad', hp_im, ↓reduceDIte] using h2'
    linarith only [htri, h1, hz, hδ_le, h2]
  obtain ⟨δ_rad, hδ_rad_Ioo, hδ_rad⟩ := hδ_rad_ex
  let s_in : ℝ := 1 - δ_rad / 2
  have hsin_Ioo : s_in ∈ Ioo (1 / 2 : ℝ) 1 := ⟨by dsimp [s_in]; linarith only [hδ_rad_Ioo.2], by dsimp [s_in]; linarith only [hδ_rad_Ioo.1]⟩
  let z_in : ℝ → closedBall (0:ℂ) 1 := fun t =>
    ⟨(s_in : ℂ) * (τ t).1, by
      have h1 : ‖(τ t).1‖ ≤ 1 := mem_closedBall_zero_iff.mp (τ t).2
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hsin_Ioo.1])]
      nlinarith only [h1, hsin_Ioo.1, hsin_Ioo.2]⟩
  have hzin_ball : ∀ t ∈ Icc (0:ℝ) 1, (z_in t).1 ∈ ball (0:ℂ) 1 := fun t ht => by
    rw [mem_ball_zero_iff]; dsimp [z_in]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hsin_Ioo.1]), hτ_norm t ht, mul_one]
    exact hsin_Ioo.2
  have hzin_SD : ∀ t ∈ Icc (0:ℝ) 1, (Db (z_in t)).1 ∈ S_D := fun t ht => (hDb (z_in t)).mp (hzin_ball t ht)
  have hzin_Uout : ∀ t ∈ Icc (0:ℝ) 1, (Db (z_in t)).1 ∈ U_out_M := fun t ht => by
    apply hδ_rad t ht (z_in t)
    dsimp [z_in]
    rw [show (s_in : ℂ) * (τ t).1 - (τ t).1 = ((s_in - 1 : ℝ) : ℂ) * (τ t).1 by push_cast; ring,
      norm_mul, Complex.norm_real, hτ_norm t ht, mul_one, Real.norm_eq_abs]
    dsimp [s_in]; rw [show 1 - δ_rad / 2 - 1 = -(δ_rad / 2) by ring, abs_neg, abs_of_pos (half_pos hδ_rad_Ioo.1)]
    linarith only [hδ_rad_Ioo.1]
  have hzin_cont : ContinuousOn z_in (Icc (0:ℝ) 1) :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((continuous_const.mul (continuous_subtype_val.comp (continuousOn_iff_continuous_domRestrict.mp hτ_cont))).subtype_mk _)
  have hτ0_start : (Db (τ 0)).1 = αU (ρ_start, φ_start) := hτ0_eq
  -- Pick `ρ_0 ∈ (77 ρ*/64, ρ_start)` close to `ρ_start` and `ρ_1 ∈ (77 ρ*/64, ρ_exit)` close to `ρ_exit`!
  have hρ_start_gt : 77 * ρstar / 64 < ρ_start := by
    have hnorm : ‖X (Db (τ 0)).1‖ = R_D := mem_sphere_zero_iff_norm.mp (hSD_fr _ ⟨(Db (τ 0)).2, by
      rw [hSD_open.interior_eq]; intro hm; have hb := (hDb (τ 0)).mpr hm
      rw [mem_ball_zero_iff] at hb; linarith only [hb, hτ_norm 0 ⟨le_rfl, zero_le_one⟩]⟩)
    have hY := (hαU_spec (ρ_start, φ_start) ⟨⟨by linarith only [hr_in_le4, hRD_Ioo.1, hρ_start_mem.1, hρ_pos], hρ_start_mem.2.le⟩,
      ⟨by dsimp [φ_start]; linarith only [hφ_span, Real.pi_pos], by dsimp [φ_start]; linarith only [Real.pi_pos]⟩⟩).2
    have hsq : ρ_start ^ 2 + u (ρ_start, φ_start) ^ 2 = R_D ^ 2 := by
      have h1 : ‖X (αU (ρ_start, φ_start))‖ ^ 2 = R_D ^ 2 := by rw [← hτ0_start, hnorm]
      change ‖coordinateToEuclidean (Y (αU (ρ_start, φ_start)))‖ ^ 2 = R_D ^ 2 at h1
      rwa [hY, hBand_norm_sq] at h1
    have hb := abs_le.mp (hu_bound (ρ_start, φ_start) ⟨⟨by linarith only [hr_in_le4, hRD_Ioo.1, hρ_start_mem.1, hρ_pos], hρ_start_mem.2.le⟩,
      ⟨by dsimp [φ_start]; linarith only [hφ_span, Real.pi_pos], by dsimp [φ_start]; linarith only [Real.pi_pos]⟩⟩)
    nlinarith only [hsq, hb.1, hb.2, hMu_lt_R4, hMu_nn, hRD_Ioo.1, hρ_start_mem.1, hρ_pos]
  have hρ_exit_gt : 77 * ρstar / 64 < ρ_exit := by
    have hnorm : ‖X (Db (τ 1)).1‖ = R_D := mem_sphere_zero_iff_norm.mp (hSD_fr _ ⟨(Db (τ 1)).2, by
      rw [hSD_open.interior_eq]; intro hm; have hb := (hDb (τ 1)).mpr hm
      rw [mem_ball_zero_iff] at hb; linarith only [hb, hτ_norm 1 ⟨zero_le_one, le_rfl⟩]⟩)
    have hsq : ρ_exit ^ 2 + z_exit ^ 2 = R_D ^ 2 := by
      have h1 : ‖X (Db (τ 1)).1‖ ^ 2 = R_D ^ 2 := by rw [hnorm]
      change ‖coordinateToEuclidean (Y (Db (τ 1)).1)‖ ^ 2 = R_D ^ 2 at h1
      rwa [hτ1_Y, hBand_norm_sq] at h1
    have hb := abs_le.mp (hG_bound l (ρ_exit, φ_cut) (hx_ex_eq ▸ hx_ex_strip))
    have hzeq : z_exit = g l (ρ_exit, φ_cut) := by
      have h1 := congrArg (fun p : Fin 3 → ℝ => p 2) (hτ1_Y.symm.trans hτ1_eqG)
      rw [hx_ex_eq] at h1; exact h1
    rw [hzeq] at hsq
    nlinarith only [hsq, hb.1, hb.2, hMu_lt_R4, hMu_nn, hRD_Ioo.1, hρ_exit_mem.1, hρ_pos]
  -- Helper: small-radius box on `αG l` lies in `S_D`!
  have hαG_box_SD : ∀ x ∈ Icc (3 * r_in / 2) (39 * ρstar / 32 + ρstar / 32) ×ˢ
      Icc (φ₁ - Real.pi / 4) φ_cut, αG l x ∈ S_D := by
    let BigBox : Set (ℝ × ℝ) := Icc (3 * r_in / 2) (39 * ρstar / 32 + ρstar / 32) ×ˢ
      Icc (φ₁ - Real.pi / 4) φ_cut
    have hBig_strip : BigBox ⊆ Strip := fun x hx =>
      ⟨⟨by linarith only [hx.1.1, hr_in_pos], by linarith only [hx.1.2, hr_out, hρ_pos]⟩,
       ⟨by linarith only [hx.2.1, hφ₁_in.1, Real.pi_pos],
        by dsimp [BigBox, φ_cut] at hx; linarith only [hx.2.2, Real.pi_pos]⟩⟩
    have hBig_in : αG l '' BigBox ⊆ V ∩ X ⁻¹' ball (0:𝔼) R_D := by
      rintro _ ⟨x, hx, rfl⟩
      have hxs := hBig_strip hx
      refine ⟨((hαG_lift l).1 x hxs).1, mem_ball_zero_iff.mpr ?_⟩
      change ‖coordinateToEuclidean (Y (αG l x))‖ < R_D
      rw [((hαG_lift l).1 x hxs).2]
      have hb := abs_le.mp (hG_bound l x hxs)
      have hsq : ‖coordinateToEuclidean (otherHalfBandMap (x.1, x.2, g l x))‖ ^ 2 < R_D ^ 2 := by
        rw [hBand_norm_sq]
        nlinarith only [hx.1.1, hx.1.2, hr_in_pos, hRD_Ioo.1, hMu_lt_R4, hMu_nn, hb.1, hb.2, hρ_pos]
      nlinarith only [hsq, hR_pos, norm_nonneg (coordinateToEuclidean (otherHalfBandMap (x.1, x.2, g l x)))]
    have hpc : IsPreconnected (αG l '' BigBox) :=
      (isPreconnected_Icc.prod isPreconnected_Icc).image _ ((hαG_lift l).2.mono hBig_strip)
    have hy2_in_Big : (3 * r_in / 2, φ₁) ∈ BigBox :=
      ⟨⟨le_rfl, by linarith only [h5r, hr_in_pos, hρ_pos]⟩,
       ⟨by linarith only [Real.pi_pos], by dsimp [φ_cut]; linarith only [hφ₁_in.2, Real.pi_pos]⟩⟩
    intro x hx
    dsimp only [S_D] at hy₂_SD ⊢
    rw [connectedComponentIn_eq hy₂_SD]
    exact hpc.subset_connectedComponentIn ⟨_, hy2_in_Big, rfl⟩ hBig_in ⟨x, hx, rfl⟩
  -- Radial monotonicity along `αG l (·, φ_cut)` and `αU (·, φ_start)` strictly inside `ball 0 R_D`!
  have hρ_start_lt_RD : ρ_start ≤ R_D := by
    have hnorm : ‖X (Db (τ 0)).1‖ = R_D := mem_sphere_zero_iff_norm.mp (hSD_fr _ ⟨(Db (τ 0)).2, by
      rw [hSD_open.interior_eq]; intro hm; have hb := (hDb (τ 0)).mpr hm
      rw [mem_ball_zero_iff] at hb; linarith only [hb, hτ_norm 0 ⟨le_rfl, zero_le_one⟩]⟩)
    have hY := (hαU_spec (ρ_start, φ_start) ⟨⟨by linarith only [hr_in_le4, hRD_Ioo.1, hρ_start_mem.1, hρ_pos], hρ_start_mem.2.le⟩,
      ⟨by dsimp [φ_start]; linarith only [hφ_span, Real.pi_pos], by dsimp [φ_start]; linarith only [Real.pi_pos]⟩⟩).2
    have hsq : ρ_start ^ 2 + u (ρ_start, φ_start) ^ 2 = R_D ^ 2 := by
      have h1 : ‖X (αU (ρ_start, φ_start))‖ ^ 2 = R_D ^ 2 := by rw [← hτ0_start, hnorm]
      change ‖coordinateToEuclidean (Y (αU (ρ_start, φ_start)))‖ ^ 2 = R_D ^ 2 at h1
      rwa [hY, hBand_norm_sq] at h1
    nlinarith only [hsq, sq_nonneg (u (ρ_start, φ_start)), hρ_start_mem.1, hR_pos]
  have hρ_exit_le_RD : ρ_exit ≤ R_D := by
    have hnorm : ‖X (Db (τ 1)).1‖ = R_D := mem_sphere_zero_iff_norm.mp (hSD_fr _ ⟨(Db (τ 1)).2, by
      rw [hSD_open.interior_eq]; intro hm; have hb := (hDb (τ 1)).mpr hm
      rw [mem_ball_zero_iff] at hb; linarith only [hb, hτ_norm 1 ⟨zero_le_one, le_rfl⟩]⟩)
    have hsq : ρ_exit ^ 2 + z_exit ^ 2 = R_D ^ 2 := by
      have h1 : ‖X (Db (τ 1)).1‖ ^ 2 = R_D ^ 2 := by rw [hnorm]
      change ‖coordinateToEuclidean (Y (Db (τ 1)).1)‖ ^ 2 = R_D ^ 2 at h1
      rwa [hτ1_Y, hBand_norm_sq] at h1
    nlinarith only [hsq, sq_nonneg z_exit, hρ_exit_mem.1, hR_pos]
  have hU_start_lt : ∀ ρ ∈ Ico (77 * ρstar / 64) ρ_start, ‖X (αU (ρ, φ_start))‖ < R_D := by
    intro ρ hρ
    have hdom_s : (ρ_start, φ_start) ∈ DomU :=
      ⟨⟨by linarith only [hr_in_le4, hRD_Ioo.1, hρ_start_mem.1, hρ_pos], hρ_start_mem.2.le⟩,
       ⟨by dsimp [φ_start]; linarith only [hφ_span, Real.pi_pos], by dsimp [φ_start]; linarith only [Real.pi_pos]⟩⟩
    have hdom_ρ : (ρ, φ_start) ∈ DomU :=
      ⟨⟨by linarith only [hr_in_le4, hρ.1, hρ_pos], hρ.2.le.trans hρ_start_mem.2.le⟩, hdom_s.2⟩
    have hnorm : ‖X (Db (τ 0)).1‖ = R_D := mem_sphere_zero_iff_norm.mp (hSD_fr _ ⟨(Db (τ 0)).2, by
      rw [hSD_open.interior_eq]; intro hm; have hb := (hDb (τ 0)).mpr hm
      rw [mem_ball_zero_iff] at hb; linarith only [hb, hτ_norm 0 ⟨le_rfl, zero_le_one⟩]⟩)
    have hsq_s : ρ_start ^ 2 + u (ρ_start, φ_start) ^ 2 = R_D ^ 2 := by
      have h1 : ‖X (αU (ρ_start, φ_start))‖ ^ 2 = R_D ^ 2 := by rw [← hτ0_start, hnorm]
      change ‖coordinateToEuclidean (Y (αU (ρ_start, φ_start)))‖ ^ 2 = R_D ^ 2 at h1
      rwa [(hαU_spec _ hdom_s).2, hBand_norm_sq] at h1
    have hlip := hu_lip_r φ_start hdom_s.2 ρ_start hdom_s.1 ρ hdom_ρ.1
    rw [abs_of_pos (sub_pos.mpr hρ.2)] at hlip
    have hsum : |u (ρ_start, φ_start) + u (ρ, φ_start)| ≤ R_D / 2 := by
      have h1 := abs_add_le (u (ρ_start, φ_start)) (u (ρ, φ_start))
      have h2 := hu_bound _ hdom_s
      have h3 := hu_bound _ hdom_ρ
      linarith only [h1, h2, h3, hMu_lt_R4, hRD_Ioo.1]
    have hprod : |(u (ρ_start, φ_start) - u (ρ, φ_start)) * (u (ρ_start, φ_start) + u (ρ, φ_start))| ≤
        (1 / 100 : ℝ) * (ρ_start - ρ) * (R_D / 2) := by
      rw [abs_mul]; exact mul_le_mul hlip hsum (abs_nonneg _) (by linarith only [hρ.2])
    have hdiff : (ρ_start ^ 2 + u (ρ_start, φ_start) ^ 2) - (ρ ^ 2 + u (ρ, φ_start) ^ 2) =
        (ρ_start - ρ) * (ρ_start + ρ) + (u (ρ_start, φ_start) - u (ρ, φ_start)) * (u (ρ_start, φ_start) + u (ρ, φ_start)) := by ring
    have hlb : (ρ_start - ρ) * R_D ≤ (ρ_start - ρ) * (ρ_start + ρ) :=
      mul_le_mul_of_nonneg_left (by linarith only [hρ.1, hRD_Ioo.2, hρ_start_gt, hρ_pos]) (sub_nonneg.mpr hρ.2.le)
    have hlt_sq : ρ ^ 2 + u (ρ, φ_start) ^ 2 < R_D ^ 2 := by
      have hp1 := (abs_le.mp hprod).1; nlinarith only [hp1, hdiff, hlb, hsq_s, hρ.2, hR_pos]
    change ‖coordinateToEuclidean (Y (αU (ρ, φ_start)))‖ < R_D
    rw [(hαU_spec _ hdom_ρ).2]
    have hsq : ‖coordinateToEuclidean (otherHalfBandMap (ρ, φ_start, u (ρ, φ_start)))‖ ^ 2 < R_D ^ 2 := by
      rw [hBand_norm_sq]; exact hlt_sq
    nlinarith only [hsq, hR_pos, norm_nonneg (coordinateToEuclidean (otherHalfBandMap (ρ, φ_start, u (ρ, φ_start))))]
  have hG_cut_lt : ∀ ρ ∈ Ico (77 * ρstar / 64) ρ_exit, ‖X (αG l (ρ, φ_cut))‖ < R_D := by
    intro ρ hρ
    have hst_e : (ρ_exit, φ_cut) ∈ Strip := hx_ex_eq ▸ hx_ex_strip
    have hst_ρ : (ρ, φ_cut) ∈ Strip :=
      ⟨⟨by linarith only [hr_in_le4, hρ.1, hρ_pos], hρ.2.trans hst_e.1.2⟩, hst_e.2⟩
    have hnorm : ‖X (Db (τ 1)).1‖ = R_D := mem_sphere_zero_iff_norm.mp (hSD_fr _ ⟨(Db (τ 1)).2, by
      rw [hSD_open.interior_eq]; intro hm; have hb := (hDb (τ 1)).mpr hm
      rw [mem_ball_zero_iff] at hb; linarith only [hb, hτ_norm 1 ⟨zero_le_one, le_rfl⟩]⟩)
    have hsq_e : ρ_exit ^ 2 + g l (ρ_exit, φ_cut) ^ 2 = R_D ^ 2 := by
      have h1 : ‖X (αG l (ρ_exit, φ_cut))‖ ^ 2 = R_D ^ 2 := by rw [← hτ1_αG, hnorm]
      change ‖coordinateToEuclidean (Y (αG l (ρ_exit, φ_cut)))‖ ^ 2 = R_D ^ 2 at h1
      rwa [((hαG_lift l).1 _ hst_e).2, hBand_norm_sq] at h1
    have hlip := hg_lip_r l ρ_exit ⟨hρ_exit_gt.le, hρ_exit_le_RD.trans hRD_Ioo.2.le⟩
      ρ ⟨hρ.1, hρ.2.le.trans (hρ_exit_le_RD.trans hRD_Ioo.2.le)⟩
    rw [abs_of_pos (sub_pos.mpr hρ.2)] at hlip
    have hsum : |g l (ρ_exit, φ_cut) + g l (ρ, φ_cut)| ≤ R_D / 2 := by
      have h1 := abs_add_le (g l (ρ_exit, φ_cut)) (g l (ρ, φ_cut))
      have h2 := hG_bound l _ hst_e
      have h3 := hG_bound l _ hst_ρ
      linarith only [h1, h2, h3, hMu_lt_R4, hRD_Ioo.1]
    have hprod : |(g l (ρ_exit, φ_cut) - g l (ρ, φ_cut)) * (g l (ρ_exit, φ_cut) + g l (ρ, φ_cut))| ≤
        (1 / 100 : ℝ) * (ρ_exit - ρ) * (R_D / 2) := by
      rw [abs_mul]; exact mul_le_mul hlip hsum (abs_nonneg _) (by linarith only [hρ.2])
    have hdiff : (ρ_exit ^ 2 + g l (ρ_exit, φ_cut) ^ 2) - (ρ ^ 2 + g l (ρ, φ_cut) ^ 2) =
        (ρ_exit - ρ) * (ρ_exit + ρ) + (g l (ρ_exit, φ_cut) - g l (ρ, φ_cut)) * (g l (ρ_exit, φ_cut) + g l (ρ, φ_cut)) := by ring
    have hlb : (ρ_exit - ρ) * R_D ≤ (ρ_exit - ρ) * (ρ_exit + ρ) :=
      mul_le_mul_of_nonneg_left (by linarith only [hρ.1, hRD_Ioo.2, hρ_exit_gt, hρ_pos]) (sub_nonneg.mpr hρ.2.le)
    have hlt_sq : ρ ^ 2 + g l (ρ, φ_cut) ^ 2 < R_D ^ 2 := by
      have hp1 := (abs_le.mp hprod).1; nlinarith only [hp1, hdiff, hlb, hsq_e, hρ.2, hR_pos]
    change ‖coordinateToEuclidean (Y (αG l (ρ, φ_cut)))‖ < R_D
    rw [((hαG_lift l).1 _ hst_ρ).2]
    have hsq : ‖coordinateToEuclidean (otherHalfBandMap (ρ, φ_cut, g l (ρ, φ_cut)))‖ ^ 2 < R_D ^ 2 := by
      rw [hBand_norm_sq]; exact hlt_sq
    nlinarith only [hsq, hR_pos, norm_nonneg (coordinateToEuclidean (otherHalfBandMap (ρ, φ_cut, g l (ρ, φ_cut))))]
  have hG_cut_SD : ∀ ρ ∈ Ico (77 * ρstar / 64) ρ_exit, αG l (ρ, φ_cut) ∈ S_D := by
    intro ρ hρ
    have hbase : αG l (77 * ρstar / 64, φ_cut) ∈ S_D :=
      hαG_box_SD (77 * ρstar / 64, φ_cut)
        ⟨⟨by linarith only [h5r, hr_in_pos, hρ_pos], by linarith only [hρ_pos]⟩,
         ⟨by dsimp [φ_cut]; linarith only [hφ₁_in.2, Real.pi_pos], le_rfl⟩⟩
    have hray_st : ∀ t ∈ Icc (77 * ρstar / 64) ρ, (t, φ_cut) ∈ Strip := fun t ht =>
      ⟨⟨by linarith only [hr_in_le4, ht.1, hρ_pos], (ht.2.trans_lt hρ.2).trans (hx_ex_eq ▸ hx_ex_strip).1.2⟩,
       (hx_ex_eq ▸ hx_ex_strip).2⟩
    have hray_sub : (fun t => αG l (t, φ_cut)) '' Icc (77 * ρstar / 64) ρ ⊆ V ∩ X ⁻¹' ball (0:𝔼) R_D := by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨((hαG_lift l).1 _ (hray_st t ht)).1, mem_ball_zero_iff.mpr (hG_cut_lt t ⟨ht.1, ht.2.trans_lt hρ.2⟩)⟩
    have hpc : IsPreconnected ((fun t => αG l (t, φ_cut)) '' Icc (77 * ρstar / 64) ρ) :=
      isPreconnected_Icc.image _ ((hαG_lift l).2.comp (continuous_id.prodMk continuous_const).continuousOn hray_st)
    dsimp only [S_D] at hbase ⊢
    rw [connectedComponentIn_eq hbase]
    exact hpc.subset_connectedComponentIn ⟨77 * ρstar / 64, ⟨le_rfl, hρ.1⟩, rfl⟩ hray_sub ⟨ρ, ⟨hρ.1, le_rfl⟩, rfl⟩
  -- Pick `ρ_0 ∈ (77 ρ*/64, ρ_start)` with `‖(Db.symm ⟨αU (ρ_0, φ_start), _⟩).1 - (τ 0).1‖ < δ_rad`
  -- and `ρ_1 ∈ (77 ρ*/64, ρ_exit)` with `‖(Db.symm ⟨αG l (ρ_1, φ_cut), _⟩).1 - (τ 1).1‖ < δ_rad`!
  have hρ0_ex : ∃ ρ₀ : ℝ, ∃ hρ₀ : ρ₀ ∈ Ioo (77 * ρstar / 64) ρ_start,
      ‖(Db.symm ⟨αU (ρ₀, φ_start), subset_closure (hαU_in_SD _ ⟨⟨by linarith only [hr_in_le4, hρ₀.1, hρ_pos],
          hρ₀.2.le.trans hρ_start_mem.2.le⟩, ⟨by dsimp [φ_start]; linarith only [hφ_span, Real.pi_pos],
          by dsimp [φ_start]; linarith only [Real.pi_pos]⟩⟩ (hU_start_lt ρ₀ ⟨hρ₀.1.le, hρ₀.2⟩))⟩).1 - (τ 0).1‖ < δ_rad := by
    have hdom_Icc : ∀ ρ ∈ Icc (77 * ρstar / 64) ρ_start, (ρ, φ_start) ∈ DomU := fun ρ hρ =>
      ⟨⟨by linarith only [hr_in_le4, hρ.1, hρ_pos], hρ.2.trans hρ_start_mem.2.le⟩,
       ⟨by dsimp [φ_start]; linarith only [hφ_span, Real.pi_pos], by dsimp [φ_start]; linarith only [Real.pi_pos]⟩⟩
    have hcl_Icc : ∀ ρ ∈ Icc (77 * ρstar / 64) ρ_start, αU (ρ, φ_start) ∈ closure S_D := fun ρ hρ => by
      rcases hρ.2.eq_or_lt with rfl | hlt
      · rw [← hτ0_start]; exact (Db (τ 0)).2
      · exact subset_closure (hαU_in_SD _ (hdom_Icc ρ hρ) (hU_start_lt ρ ⟨hρ.1, hlt⟩))
    let f0 : ℝ → closedBall (0:ℂ) 1 := fun ρ =>
      if hρ : ρ ∈ Icc (77 * ρstar / 64) ρ_start then Db.symm ⟨αU (ρ, φ_start), hcl_Icc ρ hρ⟩ else τ 0
    have hf0_cont : ContinuousOn f0 (Icc (77 * ρstar / 64) ρ_start) := by
      have hsub : ContinuousOn (fun ρ : Icc (77 * ρstar / 64) ρ_start =>
          Db.symm ⟨αU (ρ.1, φ_start), hcl_Icc ρ.1 ρ.2⟩) univ := by
        have h1 : Continuous (fun ρ : Icc (77 * ρstar / 64) ρ_start => αU (ρ.1, φ_start)) :=
          (hαU_cont.comp (continuous_id.prodMk continuous_const).continuousOn hdom_Icc).comp_continuous
            continuous_subtype_val (fun ρ => ρ.2)
        exact (Db.symm.continuous.comp (h1.subtype_mk _)).continuousOn
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuousOn_univ.mp hsub).congr fun ρ => by dsimp [f0]; simp only [ρ.2, ↓reduceDIte]
    have hf0_end : f0 ρ_start = τ 0 := by
      have hmem : ρ_start ∈ Icc (77 * ρstar / 64) ρ_start := ⟨hρ_start_gt.le, le_rfl⟩
      dsimp [f0]; simp only [hmem, ↓reduceDIte]
      have h1 : (⟨αU (ρ_start, φ_start), hcl_Icc ρ_start hmem⟩ : closure S_D) = Db (τ 0) :=
        Subtype.ext hτ0_start.symm
      rw [h1, Db.symm_apply_apply]
    have hcw : ContinuousWithinAt (fun ρ => ‖(f0 ρ).1 - (τ 0).1‖) (Icc (77 * ρstar / 64) ρ_start) ρ_start :=
      ((continuous_subtype_val.continuousAt.comp_continuousWithinAt (hf0_cont ρ_start ⟨hρ_start_gt.le, le_rfl⟩)).sub
        continuousWithinAt_const).norm
    have hev := hcw.eventually (gt_mem_nhds (show ‖(f0 ρ_start).1 - (τ 0).1‖ < δ_rad by
      rw [hf0_end, sub_self, norm_zero]; exact hδ_rad_Ioo.1))
    obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhdsWithin_iff.mp hev
    let ρ₀ : ℝ := max ((77 * ρstar / 64 + ρ_start) / 2) (ρ_start - η / 2)
    have hρ₀_Ioo : ρ₀ ∈ Ioo (77 * ρstar / 64) ρ_start :=
      ⟨lt_of_lt_of_le (by linarith only [hρ_start_gt]) (le_max_left _ _),
       max_lt (by linarith only [hρ_start_gt]) (by linarith only [hη_pos])⟩
    have hρ₀_dist : ρ₀ ∈ ball ρ_start η := by
      rw [mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hρ₀_Ioo.2)]
      have h1 : ρ_start - η / 2 ≤ ρ₀ := le_max_right _ _
      linarith only [h1, hη_pos]
    have hρ₀_Icc : ρ₀ ∈ Icc (77 * ρstar / 64) ρ_start := ⟨hρ₀_Ioo.1.le, hρ₀_Ioo.2.le⟩
    have hval := hη ⟨hρ₀_dist, hρ₀_Icc⟩
    dsimp [f0] at hval; simp only [hρ₀_Icc, ↓reduceDIte] at hval
    exact ⟨ρ₀, hρ₀_Ioo, hval⟩
  have hρ1_ex : ∃ ρ₁ : ℝ, ∃ hρ₁ : ρ₁ ∈ Ioo (77 * ρstar / 64) ρ_exit,
      ‖(Db.symm ⟨αG l (ρ₁, φ_cut), subset_closure (hG_cut_SD ρ₁ ⟨hρ₁.1.le, hρ₁.2⟩)⟩).1 - (τ 1).1‖ < δ_rad := by
    have hst_Icc : ∀ ρ ∈ Icc (77 * ρstar / 64) ρ_exit, (ρ, φ_cut) ∈ Strip := fun ρ hρ =>
      ⟨⟨by linarith only [hr_in_le4, hρ.1, hρ_pos], hρ.2.trans_lt (hx_ex_eq ▸ hx_ex_strip).1.2⟩,
       (hx_ex_eq ▸ hx_ex_strip).2⟩
    have hcl_Icc : ∀ ρ ∈ Icc (77 * ρstar / 64) ρ_exit, αG l (ρ, φ_cut) ∈ closure S_D := fun ρ hρ => by
      rcases hρ.2.eq_or_lt with rfl | hlt
      · rw [← hτ1_αG]; exact (Db (τ 1)).2
      · exact subset_closure (hG_cut_SD ρ ⟨hρ.1, hlt⟩)
    let f1 : ℝ → closedBall (0:ℂ) 1 := fun ρ =>
      if hρ : ρ ∈ Icc (77 * ρstar / 64) ρ_exit then Db.symm ⟨αG l (ρ, φ_cut), hcl_Icc ρ hρ⟩ else τ 1
    have hf1_cont : ContinuousOn f1 (Icc (77 * ρstar / 64) ρ_exit) := by
      have hsub : ContinuousOn (fun ρ : Icc (77 * ρstar / 64) ρ_exit =>
          Db.symm ⟨αG l (ρ.1, φ_cut), hcl_Icc ρ.1 ρ.2⟩) univ := by
        have h1 : Continuous (fun ρ : Icc (77 * ρstar / 64) ρ_exit => αG l (ρ.1, φ_cut)) :=
          ((hαG_lift l).2.comp (continuous_id.prodMk continuous_const).continuousOn hst_Icc).comp_continuous
            continuous_subtype_val (fun ρ => ρ.2)
        exact (Db.symm.continuous.comp (h1.subtype_mk _)).continuousOn
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuousOn_univ.mp hsub).congr fun ρ => by dsimp [f1]; simp only [ρ.2, ↓reduceDIte]
    have hf1_end : f1 ρ_exit = τ 1 := by
      have hmem : ρ_exit ∈ Icc (77 * ρstar / 64) ρ_exit := ⟨hρ_exit_gt.le, le_rfl⟩
      dsimp [f1]; simp only [hmem, ↓reduceDIte]
      have h1 : (⟨αG l (ρ_exit, φ_cut), hcl_Icc ρ_exit hmem⟩ : closure S_D) = Db (τ 1) :=
        Subtype.ext hτ1_αG.symm
      rw [h1, Db.symm_apply_apply]
    have hcw : ContinuousWithinAt (fun ρ => ‖(f1 ρ).1 - (τ 1).1‖) (Icc (77 * ρstar / 64) ρ_exit) ρ_exit :=
      ((continuous_subtype_val.continuousAt.comp_continuousWithinAt (hf1_cont ρ_exit ⟨hρ_exit_gt.le, le_rfl⟩)).sub
        continuousWithinAt_const).norm
    have hev := hcw.eventually (gt_mem_nhds (show ‖(f1 ρ_exit).1 - (τ 1).1‖ < δ_rad by
      rw [hf1_end, sub_self, norm_zero]; exact hδ_rad_Ioo.1))
    obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhdsWithin_iff.mp hev
    let ρ₁ : ℝ := max ((77 * ρstar / 64 + ρ_exit) / 2) (ρ_exit - η / 2)
    have hρ₁_Ioo : ρ₁ ∈ Ioo (77 * ρstar / 64) ρ_exit :=
      ⟨lt_of_lt_of_le (by linarith only [hρ_exit_gt]) (le_max_left _ _),
       max_lt (by linarith only [hρ_exit_gt]) (by linarith only [hη_pos])⟩
    have hρ₁_dist : ρ₁ ∈ ball ρ_exit η := by
      rw [mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hρ₁_Ioo.2)]
      have h1 : ρ_exit - η / 2 ≤ ρ₁ := le_max_right _ _
      linarith only [h1, hη_pos]
    have hρ₁_Icc : ρ₁ ∈ Icc (77 * ρstar / 64) ρ_exit := ⟨hρ₁_Ioo.1.le, hρ₁_Ioo.2.le⟩
    have hval := hη ⟨hρ₁_dist, hρ₁_Icc⟩
    dsimp [f1] at hval; simp only [hρ₁_Icc, ↓reduceDIte] at hval
    exact ⟨ρ₁, hρ₁_Ioo, hval⟩
  obtain ⟨ρ₀, hρ₀_Ioo, hρ₀_near⟩ := hρ0_ex
  obtain ⟨ρ₁, hρ₁_Ioo, hρ₁_near⟩ := hρ1_ex
  -- Assemble the 7 compact preconnected segments in `S_D ∩ U_out_M` connecting `αU_use (77 ρ*/64, φ₁)` to `αG l (77 ρ*/64, φ₁)`!
  have hU_outM : ∀ x ∈ DomU, 77 * ρstar / 64 ≤ x.1 → ‖X (αU x)‖ < R_D → αU x ∈ S_D ∩ U_out_M := by
    intro x hx hxρ hlt
    refine ⟨hαU_in_SD x hx hlt, ?_, ?_⟩
    · rw [(hαU_spec x hx).2, norm_spatialGraphProjection_otherHalfBandMap (by linarith only [hxρ, hρ_pos])]
      linarith only [hxρ, hρ_pos]
    · have hslab34 := halfSpace_slab_of_abs_le (V_s := V_s) (c_s := c_s)
        (by linarith only [hlt, hRD_Ioo.2, hρ_pos])
        (show |X (αU x) 2| ≤ H_slab / 4 from by
          change |Y (αU x) 2| ≤ _; rw [(hαU_spec x hx).2]; exact (hu_bound x hx).trans hMu_H)
        hcs_H hTilt_H
      linarith only [hslab34, hH_pos]
  have hG_outM : ∀ x ∈ Strip, 77 * ρstar / 64 ≤ x.1 → αG l x ∈ S_D → αG l x ∈ S_D ∩ U_out_M := by
    intro x hx hxρ hSD
    refine ⟨hSD, ?_, ?_⟩
    · rw [((hαG_lift l).1 x hx).2, norm_spatialGraphProjection_otherHalfBandMap (by linarith only [hxρ, hρ_pos])]
      linarith only [hxρ, hρ_pos]
    · have hlt : ‖X (αG l x)‖ < R_D := mem_ball_zero_iff.mp (hSD_maps hSD)
      have hslab34 := halfSpace_slab_of_abs_le (V_s := V_s) (c_s := c_s)
        (by linarith only [hlt, hRD_Ioo.2, hρ_pos])
        (show |X (αG l x) 2| ≤ H_slab / 4 from by
          change |Y (αG l x) 2| ≤ _; rw [((hαG_lift l).1 x hx).2]; exact (hG_bound l x hx).trans hMu_H)
        hcs_H hTilt_H
      linarith only [hslab34, hH_pos]
  -- Segment 1: `P1 = αU(77 ρ*/64, [φ₁ + δφ, φ_start])`
  have hφ1δ_le_start : φ₁ + δφ ≤ φ_start := by
    dsimp [δφ, φ_start]; split_ifs <;> linarith only [hφ₁_in.2, Real.pi_pos]
  let P1 : Set M := (fun φ => αU (77 * ρstar / 64, φ)) '' Icc (φ₁ + δφ) φ_start
  have hP1_dom : ∀ φ ∈ Icc (φ₁ + δφ) φ_start, (77 * ρstar / 64, φ) ∈ DomU := fun φ hφ =>
    ⟨⟨by linarith only [hr_in_le4, hρ_pos], by linarith only [hr_out, hρ_pos]⟩,
     ⟨by dsimp [δφ] at hφ; split_ifs at hφ <;> linarith only [hφ.1, hφ₁_in.1, Real.pi_pos],
      by dsimp [φ_start] at hφ; linarith only [hφ.2, Real.pi_pos]⟩⟩
  have hP1_sub : P1 ⊆ S_D ∩ U_out_M := by
    rintro _ ⟨φ, hφ, rfl⟩
    refine hU_outM _ (hP1_dom φ hφ) le_rfl ?_
    change ‖coordinateToEuclidean (Y (αU (77 * ρstar / 64, φ)))‖ < R_D
    rw [(hαU_spec _ (hP1_dom φ hφ)).2]
    have hb := abs_le.mp (hu_bound _ (hP1_dom φ hφ))
    have hsq : ‖coordinateToEuclidean (otherHalfBandMap (77 * ρstar / 64, φ, u (77 * ρstar / 64, φ)))‖ ^ 2 < R_D ^ 2 := by
      rw [hBand_norm_sq]; nlinarith only [hRD_Ioo.1, hMu_lt_R4, hMu_nn, hb.1, hb.2, hρ_pos]
    nlinarith only [hsq, hR_pos, norm_nonneg (coordinateToEuclidean (otherHalfBandMap (77 * ρstar / 64, φ, u (77 * ρstar / 64, φ))))]
  have hP1_comp : IsCompact P1 :=
    isCompact_Icc.image_of_continuousOn (hαU_cont.comp (continuous_const.prodMk continuous_id).continuousOn hP1_dom)
  have hP1_conn : IsPreconnected P1 :=
    isPreconnected_Icc.image _ (hαU_cont.comp (continuous_const.prodMk continuous_id).continuousOn hP1_dom)
  -- Segment 2: `P2 = αU([77 ρ*/64, ρ₀], φ_start)`
  let P2 : Set M := (fun ρ => αU (ρ, φ_start)) '' Icc (77 * ρstar / 64) ρ₀
  have hP2_dom : ∀ ρ ∈ Icc (77 * ρstar / 64) ρ₀, (ρ, φ_start) ∈ DomU := fun ρ hρ =>
    ⟨⟨by linarith only [hr_in_le4, hρ.1, hρ_pos], (hρ.2.trans hρ₀_Ioo.2.le).trans hρ_start_mem.2.le⟩,
     ⟨by dsimp [φ_start]; linarith only [hφ_span, Real.pi_pos], by dsimp [φ_start]; linarith only [Real.pi_pos]⟩⟩
  have hP2_sub : P2 ⊆ S_D ∩ U_out_M := by
    rintro _ ⟨ρ, hρ, rfl⟩
    exact hU_outM _ (hP2_dom ρ hρ) hρ.1 (hU_start_lt ρ ⟨hρ.1, hρ.2.trans_lt hρ₀_Ioo.2⟩)
  have hP2_comp : IsCompact P2 :=
    isCompact_Icc.image_of_continuousOn (hαU_cont.comp (continuous_id.prodMk continuous_const).continuousOn hP2_dom)
  have hP2_conn : IsPreconnected P2 :=
    isPreconnected_Icc.image _ (hαU_cont.comp (continuous_id.prodMk continuous_const).continuousOn hP2_dom)
  -- Segment 3: straight segment `seg₀` from `w₀ = Db.symm (αU (ρ₀, φ_start))` to `z_in 0` in `ball 0 1 ∩ ball (τ 0) δ_rad`
  have hρ₀_SD : αU (ρ₀, φ_start) ∈ S_D := (hP2_sub ⟨ρ₀, ⟨hρ₀_Ioo.1.le, le_rfl⟩, rfl⟩).1
  let w₀ : closedBall (0:ℂ) 1 := Db.symm ⟨αU (ρ₀, φ_start), subset_closure hρ₀_SD⟩
  have hw₀_ball : w₀.1 ∈ ball (0:ℂ) 1 := (hDb w₀).mpr (by dsimp [w₀]; simpa using hρ₀_SD)
  have hw₀_near : ‖w₀.1 - (τ 0).1‖ < δ_rad := hρ₀_near
  have hzin0_near : ‖(z_in 0).1 - (τ 0).1‖ < δ_rad := by
    dsimp [z_in, s_in]
    rw [show ((1 - δ_rad / 2 : ℝ) : ℂ) * (τ 0).1 - (τ 0).1 = ((-(δ_rad / 2) : ℝ) : ℂ) * (τ 0).1 by push_cast; ring,
      norm_mul, Complex.norm_real, hτ_norm 0 ⟨le_rfl, zero_le_one⟩, mul_one, Real.norm_eq_abs,
      abs_neg, abs_of_pos (half_pos hδ_rad_Ioo.1)]
    linarith only [hδ_rad_Ioo.1]
  let seg₀ : unitInterval → closedBall (0:ℂ) 1 := fun s =>
    ⟨((1 - s.1 : ℝ) : ℂ) * w₀.1 + (s.1 : ℂ) * (z_in 0).1,
      ball_subset_closedBall (by
        simpa only [Complex.real_smul] using convex_ball (0:ℂ) 1 hw₀_ball (hzin_ball 0 ⟨le_rfl, zero_le_one⟩)
          (sub_nonneg.mpr s.2.2) s.2.1 (by ring))⟩
  have hseg₀_cont : Continuous seg₀ :=
    (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).mul continuous_const).add
      ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)).subtype_mk _
  let P3 : Set M := (fun s : unitInterval => (Db (seg₀ s)).1) '' univ
  have hP3_sub : P3 ⊆ S_D ∩ U_out_M := by
    rintro _ ⟨s, -, rfl⟩
    refine ⟨(hDb (seg₀ s)).mp (by
        simpa only [seg₀, Complex.real_smul] using convex_ball (0:ℂ) 1 hw₀_ball (hzin_ball 0 ⟨le_rfl, zero_le_one⟩)
          (sub_nonneg.mpr s.2.2) s.2.1 (by ring)), ?_⟩
    apply hδ_rad 0 ⟨le_rfl, zero_le_one⟩ (seg₀ s)
    have hdiff : (seg₀ s).1 - (τ 0).1 =
        ((1 - s.1 : ℝ) : ℂ) * (w₀.1 - (τ 0).1) + (s.1 : ℂ) * ((z_in 0).1 - (τ 0).1) := by
      dsimp [seg₀]; push_cast; ring
    rw [hdiff]
    have htri := norm_add_le (((1 - s.1 : ℝ) : ℂ) * (w₀.1 - (τ 0).1)) ((s.1 : ℂ) * ((z_in 0).1 - (τ 0).1))
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr s.2.2), Real.norm_of_nonneg s.2.1] at htri
    rcases eq_or_lt_of_le s.2.1 with h0 | hpos
    · rw [← h0]; simp only [sub_zero, Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero]; exact hw₀_near
    · nlinarith only [htri, hw₀_near, hzin0_near, hpos, s.2.2]
  have hP3_comp : IsCompact P3 := isCompact_univ.image (continuous_subtype_val.comp (Db.continuous.comp hseg₀_cont))
  have hP3_conn : IsPreconnected P3 :=
    isPreconnected_univ.image _ (continuous_subtype_val.comp (Db.continuous.comp hseg₀_cont)).continuousOn
  -- Segment 4: pushed-in South-Cap arc `P4 = Db (z_in [0, 1])`
  let P4 : Set M := (fun t => (Db (z_in t)).1) '' Icc (0:ℝ) 1
  have hP4_sub : P4 ⊆ S_D ∩ U_out_M := by
    rintro _ ⟨t, ht, rfl⟩; exact ⟨hzin_SD t ht, hzin_Uout t ht⟩
  have hP4_comp : IsCompact P4 :=
    isCompact_Icc.image_of_continuousOn ((continuous_subtype_val.comp Db.continuous).comp_continuousOn hzin_cont)
  have hP4_conn : IsPreconnected P4 :=
    isPreconnected_Icc.image _ ((continuous_subtype_val.comp Db.continuous).comp_continuousOn hzin_cont)
  -- Segment 5: straight segment `seg₁` from `z_in 1` to `w₁ = Db.symm (αG l (ρ₁, φ_cut))` in `ball 0 1 ∩ ball (τ 1) δ_rad`
  have hρ₁_SD : αG l (ρ₁, φ_cut) ∈ S_D := hG_cut_SD ρ₁ ⟨hρ₁_Ioo.1.le, hρ₁_Ioo.2⟩
  let w₁ : closedBall (0:ℂ) 1 := Db.symm ⟨αG l (ρ₁, φ_cut), subset_closure hρ₁_SD⟩
  have hw₁_ball : w₁.1 ∈ ball (0:ℂ) 1 := (hDb w₁).mpr (by dsimp [w₁]; simpa using hρ₁_SD)
  have hw₁_near : ‖w₁.1 - (τ 1).1‖ < δ_rad := hρ₁_near
  have hzin1_near : ‖(z_in 1).1 - (τ 1).1‖ < δ_rad := by
    dsimp [z_in, s_in]
    rw [show ((1 - δ_rad / 2 : ℝ) : ℂ) * (τ 1).1 - (τ 1).1 = ((-(δ_rad / 2) : ℝ) : ℂ) * (τ 1).1 by push_cast; ring,
      norm_mul, Complex.norm_real, hτ_norm 1 ⟨zero_le_one, le_rfl⟩, mul_one, Real.norm_eq_abs,
      abs_neg, abs_of_pos (half_pos hδ_rad_Ioo.1)]
    linarith only [hδ_rad_Ioo.1]
  let seg₁ : unitInterval → closedBall (0:ℂ) 1 := fun s =>
    ⟨((1 - s.1 : ℝ) : ℂ) * (z_in 1).1 + (s.1 : ℂ) * w₁.1,
      ball_subset_closedBall (by
        simpa only [Complex.real_smul] using convex_ball (0:ℂ) 1 (hzin_ball 1 ⟨zero_le_one, le_rfl⟩) hw₁_ball
          (sub_nonneg.mpr s.2.2) s.2.1 (by ring))⟩
  have hseg₁_cont : Continuous seg₁ :=
    (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).mul continuous_const).add
      ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)).subtype_mk _
  let P5 : Set M := (fun s : unitInterval => (Db (seg₁ s)).1) '' univ
  have hP5_sub : P5 ⊆ S_D ∩ U_out_M := by
    rintro _ ⟨s, -, rfl⟩
    refine ⟨(hDb (seg₁ s)).mp (by
        simpa only [seg₁, Complex.real_smul] using convex_ball (0:ℂ) 1 (hzin_ball 1 ⟨zero_le_one, le_rfl⟩) hw₁_ball
          (sub_nonneg.mpr s.2.2) s.2.1 (by ring)), ?_⟩
    apply hδ_rad 1 ⟨zero_le_one, le_rfl⟩ (seg₁ s)
    have hdiff : (seg₁ s).1 - (τ 1).1 =
        ((1 - s.1 : ℝ) : ℂ) * ((z_in 1).1 - (τ 1).1) + (s.1 : ℂ) * (w₁.1 - (τ 1).1) := by
      dsimp [seg₁]; push_cast; ring
    rw [hdiff]
    have htri := norm_add_le (((1 - s.1 : ℝ) : ℂ) * ((z_in 1).1 - (τ 1).1)) ((s.1 : ℂ) * (w₁.1 - (τ 1).1))
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr s.2.2), Real.norm_of_nonneg s.2.1] at htri
    rcases eq_or_lt_of_le s.2.1 with h0 | hpos
    · rw [← h0]; simp only [sub_zero, Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero]; exact hzin1_near
    · nlinarith only [htri, hw₁_near, hzin1_near, hpos, s.2.2]
  have hP5_comp : IsCompact P5 := isCompact_univ.image (continuous_subtype_val.comp (Db.continuous.comp hseg₁_cont))
  have hP5_conn : IsPreconnected P5 :=
    isPreconnected_univ.image _ (continuous_subtype_val.comp (Db.continuous.comp hseg₁_cont)).continuousOn
  -- Segment 6: `P6 = αG l ([77 ρ*/64, ρ₁], φ_cut)`
  let P6 : Set M := (fun ρ => αG l (ρ, φ_cut)) '' Icc (77 * ρstar / 64) ρ₁
  have hP6_st : ∀ ρ ∈ Icc (77 * ρstar / 64) ρ₁, (ρ, φ_cut) ∈ Strip := fun ρ hρ =>
    ⟨⟨by linarith only [hr_in_le4, hρ.1, hρ_pos], (hρ.2.trans_lt hρ₁_Ioo.2).trans (hx_ex_eq ▸ hx_ex_strip).1.2⟩,
     (hx_ex_eq ▸ hx_ex_strip).2⟩
  have hP6_sub : P6 ⊆ S_D ∩ U_out_M := by
    rintro _ ⟨ρ, hρ, rfl⟩
    exact hG_outM _ (hP6_st ρ hρ) hρ.1 (hG_cut_SD ρ ⟨hρ.1, hρ.2.trans_lt hρ₁_Ioo.2⟩)
  have hP6_comp : IsCompact P6 :=
    isCompact_Icc.image_of_continuousOn ((hαG_lift l).2.comp (continuous_id.prodMk continuous_const).continuousOn hP6_st)
  have hP6_conn : IsPreconnected P6 :=
    isPreconnected_Icc.image _ ((hαG_lift l).2.comp (continuous_id.prodMk continuous_const).continuousOn hP6_st)
  -- Segment 7: `P7 = αG l (77 ρ*/64, [φ₁, φ_cut])`
  have hφ1_le_cut : φ₁ ≤ φ_cut := by dsimp [φ_cut]; linarith only [hφ₁_in.2, Real.pi_pos]
  let P7 : Set M := (fun φ => αG l (77 * ρstar / 64, φ)) '' Icc φ₁ φ_cut
  have hP7_st : ∀ φ ∈ Icc φ₁ φ_cut, (77 * ρstar / 64, φ) ∈ Strip := fun φ hφ =>
    ⟨⟨by linarith only [hr_in_le4, hρ_pos], by linarith only [hr_out, hρ_pos]⟩,
     ⟨by linarith only [hφ.1, hφ₁_in.1, Real.pi_pos], by dsimp [φ_cut] at hφ; linarith only [hφ.2, Real.pi_pos]⟩⟩
  have hP7_sub : P7 ⊆ S_D ∩ U_out_M := by
    rintro _ ⟨φ, hφ, rfl⟩
    refine hG_outM _ (hP7_st φ hφ) le_rfl ?_
    exact hαG_box_SD (77 * ρstar / 64, φ)
      ⟨⟨by linarith only [h5r, hr_in_pos, hρ_pos], by linarith only [hρ_pos]⟩, ⟨by linarith only [hφ.1, Real.pi_pos], hφ.2⟩⟩
  have hP7_comp : IsCompact P7 :=
    isCompact_Icc.image_of_continuousOn ((hαG_lift l).2.comp (continuous_const.prodMk continuous_id).continuousOn hP7_st)
  have hP7_conn : IsPreconnected P7 :=
    isPreconnected_Icc.image _ ((hαG_lift l).2.comp (continuous_const.prodMk continuous_id).continuousOn hP7_st)
  -- Chain `P_out := P1 ∪ P2 ∪ P3 ∪ P4 ∪ P5 ∪ P6 ∪ P7`!
  let P_out : Set M := (((((P1 ∪ P2) ∪ P3) ∪ P4) ∪ P5) ∪ P6) ∪ P7
  have hPout_sub : P_out ⊆ S_D ∩ U_out_M :=
    union_subset (union_subset (union_subset (union_subset (union_subset (union_subset hP1_sub hP2_sub) hP3_sub) hP4_sub) hP5_sub) hP6_sub) hP7_sub
  have hPout_comp : IsCompact P_out :=
    ((((((hP1_comp.union hP2_comp).union hP3_comp).union hP4_comp).union hP5_comp).union hP6_comp).union hP7_comp)
  have hPout_conn : IsPreconnected P_out := by
    have h12 : IsPreconnected (P1 ∪ P2) :=
      hP1_conn.union (αU (77 * ρstar / 64, φ_start))
        ⟨φ_start, ⟨hφ1δ_le_start, le_rfl⟩, rfl⟩ ⟨77 * ρstar / 64, ⟨le_rfl, hρ₀_Ioo.1.le⟩, rfl⟩ hP2_conn
    have h3_start : (Db (seg₀ 0)).1 = αU (ρ₀, φ_start) := by
      have h0 : seg₀ 0 = w₀ := by apply Subtype.ext; dsimp [seg₀]; simp
      rw [h0]; exact congrArg Subtype.val (Db.apply_symm_apply _)
    have h123 : IsPreconnected ((P1 ∪ P2) ∪ P3) :=
      h12.union (αU (ρ₀, φ_start))
        (Or.inr ⟨ρ₀, ⟨hρ₀_Ioo.1.le, le_rfl⟩, rfl⟩) ⟨0, mem_univ _, h3_start⟩ hP3_conn
    have h3_end : (Db (seg₀ 1)).1 = (Db (z_in 0)).1 := by
      congr 1; apply congrArg Db; apply Subtype.ext; dsimp [seg₀]; simp
    have h1234 : IsPreconnected (((P1 ∪ P2) ∪ P3) ∪ P4) :=
      h123.union (Db (z_in 0)).1
        (Or.inr ⟨1, mem_univ _, h3_end⟩) ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ hP4_conn
    have h5_start : (Db (seg₁ 0)).1 = (Db (z_in 1)).1 := by
      congr 1; apply congrArg Db; apply Subtype.ext; dsimp [seg₁]; simp
    have h12345 : IsPreconnected ((((P1 ∪ P2) ∪ P3) ∪ P4) ∪ P5) :=
      h1234.union (Db (z_in 1)).1
        (Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩) ⟨0, mem_univ _, h5_start⟩ hP5_conn
    have h5_end : (Db (seg₁ 1)).1 = αG l (ρ₁, φ_cut) := by
      have h1 : seg₁ 1 = w₁ := by apply Subtype.ext; dsimp [seg₁]; simp
      rw [h1]; exact congrArg Subtype.val (Db.apply_symm_apply _)
    have h123456 : IsPreconnected (((((P1 ∪ P2) ∪ P3) ∪ P4) ∪ P5) ∪ P6) :=
      h12345.union (αG l (ρ₁, φ_cut))
        (Or.inr ⟨1, mem_univ _, h5_end⟩) ⟨ρ₁, ⟨hρ₁_Ioo.1.le, le_rfl⟩, rfl⟩ hP6_conn
    exact h123456.union (αG l (77 * ρstar / 64, φ_cut))
      (Or.inr ⟨77 * ρstar / 64, ⟨le_rfl, hρ₁_Ioo.1.le⟩, rfl⟩) ⟨φ_cut, ⟨hφ1_le_cut, le_rfl⟩, rfl⟩ hP7_conn
  -- Step 6: Enlarge `K_D' := K_D ∪ P_out ⊆ S_D`, build Green conformal chart `(W, F, Ψ, N)`!
  let K_D : Set M := closure S_D ∩ X ⁻¹' closedBall (0:𝔼) (R_D - ρstar / 16)
  have hKD_comp : IsCompact K_D :=
    hSD_comp.of_isClosed_subset (isClosed_closure.inter (isClosed_closedBall.preimage hXcont)) inter_subset_left
  have hKD_subSD : K_D ⊆ S_D := fun q ⟨hqcl, hqle⟩ => by
    by_contra hnot
    have hsp : ‖X q‖ = R_D := mem_sphere_zero_iff_norm.mp (hSD_fr q ⟨hqcl, by rwa [hSD_open.interior_eq]⟩)
    linarith only [hsp, mem_closedBall_zero_iff.mp hqle, hρ_pos]
  let K_D' : Set M := K_D ∪ P_out
  have hKD'_comp : IsCompact K_D' := hKD_comp.union hPout_comp
  have hKD'_subSD : K_D' ⊆ S_D := union_subset hKD_subSD (hPout_sub.trans inter_subset_left)
  obtain ⟨T_SD⟩ := otherHalf_closed_disk_interior_homeo_univ Db hDb
  obtain ⟨W, F, Ψ, N, hKD'_W, hW_SD, hΨsm, hNsm, hΨinj, hΨprop⟩ :=
    otherHalf_green_disk_conformal_chart embedded.injective regular minimal (V := ⟨S_D, hSD_open⟩) T_SD hKD'_comp hKD'_subSD
  have hKD_W : K_D ⊆ (W : Set M) := subset_union_left.trans hKD'_W
  have hPout_W : P_out ⊆ (W : Set M) := subset_union_right.trans hKD'_W
  have hW_subV : (W : Set M) ⊆ V := hW_SD.trans hSD_subV
  obtain ⟨τ_n, hτ_n, hN_align⟩ := otherHalf_thm14_normal_align regular F
    hNsm.continuousOn (hNV_cont.mono hW_subV)
    (fun w hw => (hΨprop w hw).2.2.2.2) (fun q hq => hNV_unit q (hW_subV hq))
  let sign : ℝ := (if use_plus then (1 : ℝ) else -1) * τ_n
  have hsign : sign = 1 ∨ sign = -1 := by
    dsimp [sign]; split_ifs <;> rcases hτ_n with rfl | rfl <;> simp
  have hsignN : ∀ w (hw : w ∈ ball (0:ℂ) 1),
      sign • N w = (if use_plus then (1 : ℝ) else -1) • N_V (F.symm ⟨w, hw⟩).1 := fun w hw => by
    rw [hN_align w hw, smul_smul]; dsimp [sign]
    rcases hτ_n with rfl | rfl <;> split_ifs <;> simp
  -- `C_in ⊆ K_D ⊆ W` and both `Box_in` sheets lie in `K_D ⊆ W`!
  have hCin_subW : C_in ⊆ (W : Set M) := fun q hq => hKD_W
    ⟨subset_closure (hCin_subSD hq), mem_closedBall_zero_iff.mpr
      (by linarith only [mem_ball_zero_iff.mp (connectedComponentIn_subset _ _ hq).2, hr_in, hRD_Ioo.1, hρ_pos])⟩
  have hy₁_W : y₁ ∈ (W : Set M) := hCin_subW (mem_connectedComponentIn hy₁_in_Cin)
  have hy₂_W : y₂ ∈ (W : Set M) := hCin_subW hy₂_conn_in
  let Box_in : Set (ℝ × ℝ) := Icc (3 * r_in / 2) (39 * ρstar / 32 + ρstar / 32) ×ˢ
    Icc (φ₁ - Real.pi / 8 - Real.pi / 16) (φ₁ + Real.pi / 8 + Real.pi / 16)
  have hBox_strip : Box_in ⊆ Strip := fun x hx =>
    ⟨⟨by linarith only [hx.1.1, hr_in_pos], by linarith only [hx.1.2, hr_out, hρ_pos]⟩,
     ⟨by linarith only [hx.2.1, hφ₁_in.1, Real.pi_pos], by linarith only [hx.2.2, hφ₁_in.2, Real.pi_pos]⟩⟩
  have hBox_U_W : ∀ x ∈ Box_in, αU_use x ∈ (W : Set M) := fun x hx => by
    have hxdom := hshift_dom x (hBox_strip hx)
    have hnorm_le : ‖X (αU_use x)‖ ≤ R_D - ρstar / 16 := by
      change ‖coordinateToEuclidean (Y (αU_use x))‖ ≤ _
      rw [hαU_use_Y x (hBox_strip hx)]
      have hb := abs_le.mp (hu_bound _ hxdom)
      have hsq : ‖coordinateToEuclidean (otherHalfBandMap (x.1, x.2, u_use x))‖ ^ 2 ≤ (R_D - ρstar / 16) ^ 2 := by
        rw [hBand_norm_sq]; dsimp [u_use]
        nlinarith only [hx.1.1, hx.1.2, hr_in_pos, hRD_Ioo.1, hMu_lt_R4, hMu_nn, hb.1, hb.2, hρ_pos]
      nlinarith only [hsq, hRD_Ioo.1, hρ_pos, norm_nonneg (coordinateToEuclidean (otherHalfBandMap (x.1, x.2, u_use x)))]
    exact hKD_W ⟨subset_closure (hαU_in_SD _ hxdom (by linarith only [hnorm_le, hρ_pos])),
      mem_closedBall_zero_iff.mpr hnorm_le⟩
  have hBox_G_W : ∀ x ∈ Box_in, αG l x ∈ (W : Set M) := fun x hx => by
    have hxs := hBox_strip hx
    have hSD : αG l x ∈ S_D := hαG_box_SD x ⟨hx.1, ⟨by linarith only [hx.2.1, Real.pi_pos],
      by dsimp [φ_cut]; linarith only [hx.2.2, hφ₁_in.2, Real.pi_pos]⟩⟩
    have hnorm_le : ‖X (αG l x)‖ ≤ R_D - ρstar / 16 := by
      change ‖coordinateToEuclidean (Y (αG l x))‖ ≤ _
      rw [((hαG_lift l).1 x hxs).2]
      have hb := abs_le.mp (hG_bound l x hxs)
      have hsq : ‖coordinateToEuclidean (otherHalfBandMap (x.1, x.2, g l x))‖ ^ 2 ≤ (R_D - ρstar / 16) ^ 2 := by
        rw [hBand_norm_sq]
        nlinarith only [hx.1.1, hx.1.2, hr_in_pos, hRD_Ioo.1, hMu_lt_R4, hMu_nn, hb.1, hb.2, hρ_pos]
      nlinarith only [hsq, hRD_Ioo.1, hρ_pos, norm_nonneg (coordinateToEuclidean (otherHalfBandMap (x.1, x.2, g l x)))]
    exact hKD_W ⟨subset_closure hSD, mem_closedBall_zero_iff.mpr hnorm_le⟩
  -- Step 7: Build 4 open regions `W₁, W₂, U_in, U_out ⊆ ball 0 1`, verify connections + localized slab, and invoke `otherHalf_thm14_pushoff_lemmaB_contra_reg`!
  let R_big : Set (ℝ × ℝ) :=
    Ioo (9 * ρstar / 16 - ρstar / 32) (39 * ρstar / 32 + ρstar / 32) ×ˢ
      Ioo (φ₁ - Real.pi / 8 - Real.pi / 16) (φ₁ + Real.pi / 8 + Real.pi / 16)
  let R_rect : Set (ℝ × ℝ) :=
    Ioo (9 * ρstar / 16) (39 * ρstar / 32) ×ˢ Ioo (φ₁ - Real.pi / 8) (φ₁ + Real.pi / 8)
  have hRbig_Box : R_big ⊆ Box_in := fun x hx =>
    ⟨⟨by linarith only [hx.1.1, h5r, hr_in_pos, hρ_pos], hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩
  have hαU_Wbig : ∀ x ∈ R_big, αU_use x ∈ (W : Set M) := fun x hx => hBox_U_W x (hRbig_Box hx)
  have hαG_Wbig : ∀ x ∈ R_big, αG l x ∈ (W : Set M) := fun x hx => hBox_G_W x (hRbig_Box hx)
  let f₁ : ℝ × ℝ → ℂ := fun x => if hx : x ∈ R_big then (F ⟨αU_use x, hαU_Wbig x hx⟩).1 else 0
  let f₂ : ℝ × ℝ → ℂ := fun x => if hx : x ∈ R_big then (F ⟨αG l x, hαG_Wbig x hx⟩).1 else 0
  let W₁ : Set ℂ := f₁ '' R_rect
  let W₂ : Set ℂ := f₂ '' R_rect
  obtain ⟨hW₁_open, hW₁_conn, hW₁_cl, hW₁_ball, s₁, hs₁_pos, hpush₁⟩ :=
    otherHalf_thm14_pushoff_in_subwedge F hΨsm hNsm hΨprop hS hρ_pos hr_in_le4 hr_out hφ₁_in
      k₁ (hαU_use_cont.mono (hRbig_Box.trans hBox_strip)) hαU_Wbig
      (fun x hx => hαU_use_Y x (hBox_strip (hRbig_Box hx)))
      sign sgn₁ hsign hsgn₁
      (fun x hx => hwall₁ x hx)
      (fun x hx hW => by
        rw [hsignN _ (F ⟨αU_use x, hW⟩).2]; simp only [Subtype.coe_eta, Homeomorph.symm_apply_apply]
        have hxR : x ∈ R_big := ⟨⟨by linarith only [hx.1.1, hρ_pos], by linarith only [hx.1.2, hρ_pos]⟩,
          ⟨by linarith only [hx.2.1, Real.pi_pos], by linarith only [hx.2.2, Real.pi_pos]⟩⟩
        have h := hNV_sign₁ x (hBox_strip (hRbig_Box hxR))
        cases use_plus <;> simpa [αU_use, δφ] using h)
  obtain ⟨hW₂_open, hW₂_conn, hW₂_cl, hW₂_ball, s₂, hs₂_pos, hpush₂⟩ :=
    otherHalf_thm14_pushoff_in_subwedge F hΨsm hNsm hΨprop hS hρ_pos hr_in_le4 hr_out hφ₁_in
      k₂ ((hαG_lift l).2.mono (hRbig_Box.trans hBox_strip)) hαG_Wbig
      (fun x hx => ((hαG_lift l).1 x (hBox_strip (hRbig_Box hx))).2)
      sign sgn₂ hsign hsgn₂ hwall₂
      (fun x hx hW => by
        rw [hsignN _ (F ⟨αG l x, hW⟩).2]; simp only [Subtype.coe_eta, Homeomorph.symm_apply_apply]
        have hxR : x ∈ R_big := ⟨⟨by linarith only [hx.1.1, hρ_pos], by linarith only [hx.1.2, hρ_pos]⟩,
          ⟨by linarith only [hx.2.1, Real.pi_pos], by linarith only [hx.2.2, Real.pi_pos]⟩⟩
        have h := hNV_sign₂ x (hBox_strip (hRbig_Box hxR))
        cases use_plus <;> simpa using h)
  have hW_disj : Disjoint (closure W₁) (closure W₂) :=
    halfSpace_W_disjoint_ne F hρ_pos hαU_Wbig hαG_Wbig
      (fun x hx => hαU_use_Y x (hBox_strip (hRbig_Box hx)))
      (fun x hx => ((hαG_lift l).1 x (hBox_strip (hRbig_Box hx))).2)
      (fun x hx => hαU_use_ne_G x (hBox_strip (hRbig_Box ⟨⟨by linarith only [hx.1.1, hρ_pos], by linarith only [hx.1.2, hρ_pos]⟩,
        ⟨by linarith only [hx.2.1, Real.pi_pos], by linarith only [hx.2.2, Real.pi_pos]⟩⟩)))
      hW₁_cl hW₂_cl
  obtain ⟨hUin_open, hUout_open, hU_disj⟩ :=
    halfSpace_U_regions_disjoint embedded.continuous F hΨsm.continuousOn (fun w hw => (hΨprop w hw).1)
      hρ_pos hRD_Ioo hSD_comp hSD_maps hW_SD hKD_W hH_le hcs_H hTilt_H
  let U_in : Set ℂ := {w : ℂ | w ∈ ball (0:ℂ) 1 ∧
    ‖spatialGraphProjection 0 1 (Ψ w)‖ < 11 * ρstar / 16 ∧
    |⟪V_s, coordinateToEuclidean (Ψ w) - c_s⟫| < H_slab}
  let U_out : Set ℂ := {w : ℂ | w ∈ ball (0:ℂ) 1 ∧
    19 * ρstar / 16 < ‖spatialGraphProjection 0 1 (Ψ w)‖ ∧
    |⟪V_s, coordinateToEuclidean (Ψ w) - c_s⟫| < H_slab}
  have hb_inR : (5 * ρstar / 8, φ₁) ∈ R_rect :=
    ⟨⟨by linarith only [hρ_pos], by linarith only [hρ_pos]⟩, ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩⟩
  have ha_inR : (77 * ρstar / 64, φ₁) ∈ R_rect :=
    ⟨⟨by linarith only [hρ_pos], by linarith only [hρ_pos]⟩, ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩⟩
  have hb_Rbig : (5 * ρstar / 8, φ₁) ∈ R_big :=
    ⟨⟨by linarith only [hρ_pos], by linarith only [hρ_pos]⟩, ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩⟩
  have ha_Rbig : (77 * ρstar / 64, φ₁) ∈ R_big :=
    ⟨⟨by linarith only [hρ_pos], by linarith only [hρ_pos]⟩, ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩⟩
  let b₁ : ℂ := f₁ (5 * ρstar / 8, φ₁)
  let b₂ : ℂ := f₂ (5 * ρstar / 8, φ₁)
  let a₁ : ℂ := f₁ (77 * ρstar / 64, φ₁)
  let a₂ : ℂ := f₂ (77 * ρstar / 64, φ₁)
  have hf1_eq : ∀ x (hx : x ∈ R_big), f₁ x = (F ⟨αU_use x, hαU_Wbig x hx⟩).1 := fun x hx => by
    dsimp [f₁]; simp only [hx, ↓reduceDIte]
  have hf2_eq : ∀ x (hx : x ∈ R_big), f₂ x = (F ⟨αG l x, hαG_Wbig x hx⟩).1 := fun x hx => by
    dsimp [f₂]; simp only [hx, ↓reduceDIte]
  have hf1_proj : ∀ x (hx : x ∈ R_big), ‖spatialGraphProjection 0 1 (Ψ (f₁ x))‖ = x.1 := fun x hx => by
    rw [hf1_eq x hx, (hΨprop _ (F _).2).1]; simp only [Subtype.coe_eta, Homeomorph.symm_apply_apply]
    rw [hαU_use_Y x (hBox_strip (hRbig_Box hx)),
      norm_spatialGraphProjection_otherHalfBandMap (by linarith only [hx.1.1, hρ_pos])]
  have hf2_proj : ∀ x (hx : x ∈ R_big), ‖spatialGraphProjection 0 1 (Ψ (f₂ x))‖ = x.1 := fun x hx => by
    rw [hf2_eq x hx, (hΨprop _ (F _).2).1]; simp only [Subtype.coe_eta, Homeomorph.symm_apply_apply]
    rw [((hαG_lift l).1 x (hBox_strip (hRbig_Box hx))).2,
      norm_spatialGraphProjection_otherHalfBandMap (by linarith only [hx.1.1, hρ_pos])]
  have hf1_slab : ∀ x (hx : x ∈ R_big), |⟪V_s, coordinateToEuclidean (Ψ (f₁ x)) - c_s⟫| < H_slab := fun x hx => by
    rw [hf1_eq x hx, (hΨprop _ (F _).2).1]; simp only [Subtype.coe_eta, Homeomorph.symm_apply_apply]
    have hnorm_le : ‖X (αU_use x)‖ ≤ 2 * ρstar :=
      (mem_ball_zero_iff.mp (hSD_maps (hW_SD (hαU_Wbig x hx)))).le.trans (by linarith only [hRD_Ioo.2, hρ_pos])
    have hslab := halfSpace_slab_of_abs_le (V_s := V_s) (c_s := c_s) hnorm_le
      (show |X (αU_use x) 2| ≤ H_slab / 4 from by
        change |Y (αU_use x) 2| ≤ _; rw [hαU_use_Y x (hBox_strip (hRbig_Box hx))]
        exact (hu_bound _ (hshift_dom x (hBox_strip (hRbig_Box hx)))).trans hMu_H)
      hcs_H hTilt_H
    change |⟪V_s, X (αU_use x) - c_s⟫| < H_slab; linarith only [hslab, hH_pos]
  have hf2_slab : ∀ x (hx : x ∈ R_big), |⟪V_s, coordinateToEuclidean (Ψ (f₂ x)) - c_s⟫| < H_slab := fun x hx => by
    rw [hf2_eq x hx, (hΨprop _ (F _).2).1]; simp only [Subtype.coe_eta, Homeomorph.symm_apply_apply]
    have hnorm_le : ‖X (αG l x)‖ ≤ 2 * ρstar :=
      (mem_ball_zero_iff.mp (hSD_maps (hW_SD (hαG_Wbig x hx)))).le.trans (by linarith only [hRD_Ioo.2, hρ_pos])
    have hslab := halfSpace_slab_of_abs_le (V_s := V_s) (c_s := c_s) hnorm_le
      (show |X (αG l x) 2| ≤ H_slab / 4 from by
        change |Y (αG l x) 2| ≤ _; rw [((hαG_lift l).1 x (hBox_strip (hRbig_Box hx))).2]
        exact (hG_bound l x (hBox_strip (hRbig_Box hx))).trans hMu_H)
      hcs_H hTilt_H
    change |⟪V_s, X (αG l x) - c_s⟫| < H_slab; linarith only [hslab, hH_pos]
  have hb₁_mem : b₁ ∈ W₁ ∩ U_in :=
    ⟨⟨_, hb_inR, rfl⟩, by dsimp only [b₁]; rw [hf1_eq _ hb_Rbig]; exact (F _).2,
      by dsimp only [b₁]; rw [hf1_proj _ hb_Rbig]; linarith only [hρ_pos], hf1_slab _ hb_Rbig⟩
  have hb₂_mem : b₂ ∈ W₂ ∩ U_in :=
    ⟨⟨_, hb_inR, rfl⟩, by dsimp only [b₂]; rw [hf2_eq _ hb_Rbig]; exact (F _).2,
      by dsimp only [b₂]; rw [hf2_proj _ hb_Rbig]; linarith only [hρ_pos], hf2_slab _ hb_Rbig⟩
  have ha₁_mem : a₁ ∈ W₁ ∩ U_out :=
    ⟨⟨_, ha_inR, rfl⟩, by dsimp only [a₁]; rw [hf1_eq _ ha_Rbig]; exact (F _).2,
      by dsimp only [a₁]; rw [hf1_proj _ ha_Rbig]; linarith only [hρ_pos], hf1_slab _ ha_Rbig⟩
  have ha₂_mem : a₂ ∈ W₂ ∩ U_out :=
    ⟨⟨_, ha_inR, rfl⟩, by dsimp only [a₂]; rw [hf2_eq _ ha_Rbig]; exact (F _).2,
      by dsimp only [a₂]; rw [hf2_proj _ ha_Rbig]; linarith only [hρ_pos], hf2_slab _ ha_Rbig⟩
  -- Inner connection `b₂ ∈ connectedComponentIn U_in b₁`!
  have hconn_in : b₂ ∈ connectedComponentIn U_in b₁ := by
    let w_y1 : ℂ := (F ⟨y₁, hy₁_W⟩).1
    let w_y2 : ℂ := (F ⟨y₂, hy₂_W⟩).1
    have hCin_to_Uin : (fun q : W => (F q).1) '' (Subtype.val ⁻¹' C_in) ⊆ U_in := by
      rintro _ ⟨q, hq, rfl⟩; refine ⟨(F q).2, ?_, ?_⟩
      · rw [(hΨprop _ (F q).2).1]; simp only [Subtype.coe_eta, Homeomorph.symm_apply_apply]
        have hlt : ‖coordinateToEuclidean (Y q.1)‖ < otherHalfCs * r_in :=
          mem_ball_zero_iff.mp (connectedComponentIn_subset _ _ hq).2
        have hproj_le : ‖spatialGraphProjection 0 1 (Y q.1)‖ ≤ ‖coordinateToEuclidean (Y q.1)‖ := by
          have hsq : ‖spatialGraphProjection 0 1 (Y q.1)‖ ^ 2 ≤ ‖coordinateToEuclidean (Y q.1)‖ ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply, ← real_inner_self_eq_norm_sq,
              coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, star_trivial]
            simp [spatialGraphProjection, dotProduct, Fin.sum_univ_three]
            nlinarith only [sq_nonneg (Y q.1 2)]
          exact le_of_sq_le_sq hsq (norm_nonneg _)
        linarith only [hproj_le, hlt, hr_in, hρ_pos]
      · rw [(hΨprop _ (F q).2).1]; simp only [Subtype.coe_eta, Homeomorph.symm_apply_apply]
        have hlt : ‖X q.1‖ < otherHalfCs * r_in := mem_ball_zero_iff.mp (connectedComponentIn_subset _ _ hq).2
        have hx2_abs : |X q.1 2| ≤ H_slab / 4 := by
          have hcomp : |X q.1 2| ≤ ‖X q.1‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X q.1) (2 : Fin 3)
          linarith only [hcomp, hlt, hCs_H]
        have hslab := halfSpace_slab_of_abs_le (V_s := V_s) (c_s := c_s)
          (by linarith only [hlt, hr_in, hρ_pos]) hx2_abs hcs_H hTilt_H
        change |⟪V_s, X q.1 - c_s⟫| < H_slab; linarith only [hslab, hH_pos]
    have hCin_preconn : IsPreconnected ((fun q : W => (F q).1) '' (Subtype.val ⁻¹' C_in)) := by
      have h1 : (Subtype.val : W → M) ⁻¹' C_in = (fun q : C_in => (⟨q.1, hCin_subW q.2⟩ : W)) '' univ := by
        ext q; constructor
        · intro hq; exact ⟨⟨q.1, hq⟩, mem_univ _, Subtype.ext rfl⟩
        · rintro ⟨⟨x, hx⟩, -, rfl⟩; exact hx
      rw [h1]
      let instConnC : ConnectedSpace C_in :=
        isConnected_iff_connectedSpace.mp ⟨⟨y₁, mem_connectedComponentIn hy₁_in_Cin⟩, isPreconnected_connectedComponentIn⟩
      exact (isPreconnected_univ.image _ (continuous_subtype_val.subtype_mk _).continuousOn).image _
        (continuous_subtype_val.comp F.continuous).continuousOn
    have hwy2_wy1 : w_y2 ∈ connectedComponentIn U_in w_y1 :=
      hCin_preconn.subset_connectedComponentIn ⟨⟨y₁, hy₁_W⟩, mem_connectedComponentIn hy₁_in_Cin, rfl⟩
        hCin_to_Uin ⟨⟨y₂, hy₂_W⟩, hy₂_conn_in, rfl⟩
    have hrSub : Icc (3 * r_in / 2) (5 * ρstar / 8) ×ˢ {φ₁} ⊆ Box_in := fun x ⟨h1, h2⟩ =>
      ⟨⟨h1.1, by linarith only [h1.2, hρ_pos]⟩,
       ⟨by rw [mem_singleton_iff.mp h2]; linarith only [Real.pi_pos],
        by rw [mem_singleton_iff.mp h2]; linarith only [Real.pi_pos]⟩⟩
    have hb1_wy1 : b₁ ∈ connectedComponentIn U_in w_y1 := by
      let γ1 : ℝ → ℂ := fun ρ => if hρ : ρ ∈ Icc (3 * r_in / 2) (5 * ρstar / 8)
        then (F ⟨αU_use (ρ, φ₁), hBox_U_W _ (hrSub ⟨hρ, rfl⟩)⟩).1 else 0
      have hγ1_cont : ContinuousOn γ1 (Icc (3 * r_in / 2) (5 * ρstar / 8)) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have h1 : Continuous (fun ρ : Icc (3 * r_in / 2) (5 * ρstar / 8) =>
            (F ⟨αU_use (ρ.1, φ₁), hBox_U_W _ (hrSub ⟨ρ.2, rfl⟩)⟩).1) :=
          continuous_subtype_val.comp (F.continuous.comp
            (((hαU_use_cont.comp (continuous_id.prodMk continuous_const).continuousOn
              fun ρ hρ => hBox_strip (hrSub ⟨hρ, rfl⟩)).comp_continuous continuous_subtype_val fun ρ => ρ.2).subtype_mk _))
        exact h1.congr fun ρ => by dsimp [γ1]; simp only [ρ.2, ↓reduceDIte]
      have hγ1_sub : γ1 '' Icc (3 * r_in / 2) (5 * ρstar / 8) ⊆ U_in := by
        rintro _ ⟨ρ, hρ, rfl⟩
        dsimp [γ1]; simp only [hρ, ↓reduceDIte]
        refine ⟨(F _).2, ?_, ?_⟩
        · rw [(hΨprop _ (F _).2).1]; simp only [Subtype.coe_eta, Homeomorph.symm_apply_apply]
          rw [hαU_use_Y (ρ, φ₁) (hBox_strip (hrSub ⟨hρ, rfl⟩)), norm_spatialGraphProjection_otherHalfBandMap (by linarith only [hρ.1, hr_in_pos])]
          linarith only [hρ.2, hρ_pos]
        · rw [(hΨprop _ (F _).2).1]; simp only [Subtype.coe_eta, Homeomorph.symm_apply_apply]
          have hnorm_le : ‖X (αU_use (ρ, φ₁))‖ ≤ 2 * ρstar :=
            (mem_ball_zero_iff.mp (hSD_maps (hW_SD (hBox_U_W (ρ, φ₁) (hrSub ⟨hρ, rfl⟩))))).le.trans (by linarith only [hRD_Ioo.2, hρ_pos])
          have hslab := halfSpace_slab_of_abs_le (V_s := V_s) (c_s := c_s) hnorm_le
            (show |X (αU_use (ρ, φ₁)) 2| ≤ H_slab / 4 from by
              change |Y (αU_use (ρ, φ₁)) 2| ≤ _; rw [hαU_use_Y (ρ, φ₁) (hBox_strip (hrSub ⟨hρ, rfl⟩))]
              exact (hu_bound _ (hshift_dom (ρ, φ₁) (hBox_strip (hrSub ⟨hρ, rfl⟩)))).trans hMu_H)
            hcs_H hTilt_H
          change |⟪V_s, X (αU_use (ρ, φ₁)) - c_s⟫| < H_slab; linarith only [hslab, hH_pos]
      have hpc := isPreconnected_Icc.image γ1 hγ1_cont
      have h0 : γ1 (3 * r_in / 2) = w_y1 := by
        have hm : 3 * r_in / 2 ∈ Icc (3 * r_in / 2) (5 * ρstar / 8) := ⟨le_rfl, by linarith only [h5r, hr_in_pos, hρ_pos]⟩
        dsimp [γ1]; simp only [hm, ↓reduceDIte]; rfl
      have h1 : γ1 (5 * ρstar / 8) = b₁ := by
        have hm : 5 * ρstar / 8 ∈ Icc (3 * r_in / 2) (5 * ρstar / 8) := ⟨by linarith only [h5r, hr_in_pos, hρ_pos], le_rfl⟩
        dsimp [γ1, b₁]; simp only [hm, ↓reduceDIte]; rw [hf1_eq _ hb_Rbig]
      exact hpc.subset_connectedComponentIn ⟨3 * r_in / 2, ⟨le_rfl, by linarith only [h5r, hr_in_pos, hρ_pos]⟩, h0⟩
        hγ1_sub ⟨5 * ρstar / 8, ⟨by linarith only [h5r, hr_in_pos, hρ_pos], le_rfl⟩, h1⟩
    have hb2_wy2 : b₂ ∈ connectedComponentIn U_in w_y2 := by
      let γ2 : ℝ → ℂ := fun ρ => if hρ : ρ ∈ Icc (3 * r_in / 2) (5 * ρstar / 8)
        then (F ⟨αG l (ρ, φ₁), hBox_G_W _ (hrSub ⟨hρ, rfl⟩)⟩).1 else 0
      have hγ2_cont : ContinuousOn γ2 (Icc (3 * r_in / 2) (5 * ρstar / 8)) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have h1 : Continuous (fun ρ : Icc (3 * r_in / 2) (5 * ρstar / 8) =>
            (F ⟨αG l (ρ.1, φ₁), hBox_G_W _ (hrSub ⟨ρ.2, rfl⟩)⟩).1) :=
          continuous_subtype_val.comp (F.continuous.comp
            ((((hαG_lift l).2.comp (continuous_id.prodMk continuous_const).continuousOn
              fun ρ hρ => hBox_strip (hrSub ⟨hρ, rfl⟩)).comp_continuous continuous_subtype_val fun ρ => ρ.2).subtype_mk _))
        exact h1.congr fun ρ => by dsimp [γ2]; simp only [ρ.2, ↓reduceDIte]
      have hγ2_sub : γ2 '' Icc (3 * r_in / 2) (5 * ρstar / 8) ⊆ U_in := by
        rintro _ ⟨ρ, hρ, rfl⟩
        dsimp [γ2]; simp only [hρ, ↓reduceDIte]
        refine ⟨(F _).2, ?_, ?_⟩
        · rw [(hΨprop _ (F _).2).1]; simp only [Subtype.coe_eta, Homeomorph.symm_apply_apply]
          rw [((hαG_lift l).1 (ρ, φ₁) (hBox_strip (hrSub ⟨hρ, rfl⟩))).2, norm_spatialGraphProjection_otherHalfBandMap (by linarith only [hρ.1, hr_in_pos])]
          linarith only [hρ.2, hρ_pos]
        · rw [(hΨprop _ (F _).2).1]; simp only [Subtype.coe_eta, Homeomorph.symm_apply_apply]
          have hnorm_le : ‖X (αG l (ρ, φ₁))‖ ≤ 2 * ρstar :=
            (mem_ball_zero_iff.mp (hSD_maps (hW_SD (hBox_G_W (ρ, φ₁) (hrSub ⟨hρ, rfl⟩))))).le.trans (by linarith only [hRD_Ioo.2, hρ_pos])
          have hslab := halfSpace_slab_of_abs_le (V_s := V_s) (c_s := c_s) hnorm_le
            (show |X (αG l (ρ, φ₁)) 2| ≤ H_slab / 4 from by
              change |Y (αG l (ρ, φ₁)) 2| ≤ _; rw [((hαG_lift l).1 (ρ, φ₁) (hBox_strip (hrSub ⟨hρ, rfl⟩))).2]
              exact (hG_bound l (ρ, φ₁) (hBox_strip (hrSub ⟨hρ, rfl⟩))).trans hMu_H)
            hcs_H hTilt_H
          change |⟪V_s, X (αG l (ρ, φ₁)) - c_s⟫| < H_slab; linarith only [hslab, hH_pos]
      have hpc := isPreconnected_Icc.image γ2 hγ2_cont
      have h0 : γ2 (3 * r_in / 2) = w_y2 := by
        have hm : 3 * r_in / 2 ∈ Icc (3 * r_in / 2) (5 * ρstar / 8) := ⟨le_rfl, by linarith only [h5r, hr_in_pos, hρ_pos]⟩
        dsimp [γ2]; simp only [hm, ↓reduceDIte]; rfl
      have h1 : γ2 (5 * ρstar / 8) = b₂ := by
        have hm : 5 * ρstar / 8 ∈ Icc (3 * r_in / 2) (5 * ρstar / 8) := ⟨by linarith only [h5r, hr_in_pos, hρ_pos], le_rfl⟩
        dsimp [γ2, b₂]; simp only [hm, ↓reduceDIte]; rw [hf2_eq _ hb_Rbig]
      exact hpc.subset_connectedComponentIn ⟨3 * r_in / 2, ⟨le_rfl, by linarith only [h5r, hr_in_pos, hρ_pos]⟩, h0⟩
        hγ2_sub ⟨5 * ρstar / 8, ⟨by linarith only [h5r, hr_in_pos, hρ_pos], le_rfl⟩, h1⟩
    rw [← connectedComponentIn_eq hb1_wy1, connectedComponentIn_eq hwy2_wy1]
    exact hb2_wy2
  -- Outer connection `a₁ ∈ connectedComponentIn U_out a₂` from `P_out ⊆ W ∩ U_out_M`!
  have hconn_out : a₁ ∈ connectedComponentIn U_out a₂ := by
    have hPout_to_Uout : (fun q : W => (F q).1) '' (Subtype.val ⁻¹' P_out) ⊆ U_out := by
      rintro _ ⟨q, hq, rfl⟩
      refine ⟨(F q).2, ?_⟩
      rw [(hΨprop _ (F q).2).1]; simp only [Subtype.coe_eta, Homeomorph.symm_apply_apply]
      exact (hPout_sub hq).2
    have hPout_preconn : IsPreconnected ((fun q : W => (F q).1) '' (Subtype.val ⁻¹' P_out)) := by
      have h1 : (Subtype.val : W → M) ⁻¹' P_out = (fun q : P_out => (⟨q.1, hPout_W q.2⟩ : W)) '' univ := by
        ext q; constructor
        · intro hq; exact ⟨⟨q.1, hq⟩, mem_univ _, Subtype.ext rfl⟩
        · rintro ⟨⟨x, hx⟩, -, rfl⟩; exact hx
      rw [h1]
      have ha1_P : αU_use (77 * ρstar / 64, φ₁) ∈ P_out :=
        Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨φ₁ + δφ, ⟨le_rfl, hφ1δ_le_start⟩, rfl⟩)))))
      let instConnP : ConnectedSpace P_out :=
        isConnected_iff_connectedSpace.mp ⟨⟨_, ha1_P⟩, hPout_conn⟩
      exact (isPreconnected_univ.image _ (continuous_subtype_val.subtype_mk _).continuousOn).image _
        (continuous_subtype_val.comp F.continuous).continuousOn
    have ha1_P : αU_use (77 * ρstar / 64, φ₁) ∈ P_out :=
      Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨φ₁ + δφ, ⟨le_rfl, hφ1δ_le_start⟩, rfl⟩)))))
    have ha2_P : αG l (77 * ρstar / 64, φ₁) ∈ P_out :=
      Or.inr ⟨φ₁, ⟨le_rfl, hφ1_le_cut⟩, rfl⟩
    exact hPout_preconn.subset_connectedComponentIn
      ⟨⟨αG l (77 * ρstar / 64, φ₁), hαG_Wbig _ ha_Rbig⟩, ha2_P, (hf2_eq _ ha_Rbig).symm⟩
      hPout_to_Uout
      ⟨⟨αU_use (77 * ρstar / 64, φ₁), hαU_Wbig _ ha_Rbig⟩, ha1_P, (hf1_eq _ ha_Rbig).symm⟩
  -- Localized slab bound on `W₁ ∪ W₂ ∪ U_in ∪ U_out`!
  have hReg_slab : ∀ w ∈ ((W₁ ∪ W₂) ∪ U_in) ∪ U_out,
      |⟪V_s, coordinateToEuclidean (Ψ w) - c_s⟫| ≤ H_slab := by
    intro w hw
    rcases hw with ((hw | hw) | hw) | hw
    · rcases hw with ⟨x, hx, rfl⟩
      have hxR : x ∈ R_big := ⟨⟨by linarith only [hx.1.1, hρ_pos], by linarith only [hx.1.2, hρ_pos]⟩,
        ⟨by linarith only [hx.2.1, Real.pi_pos], by linarith only [hx.2.2, Real.pi_pos]⟩⟩
      exact (hf1_slab x hxR).le
    · rcases hw with ⟨x, hx, rfl⟩
      have hxR : x ∈ R_big := ⟨⟨by linarith only [hx.1.1, hρ_pos], by linarith only [hx.1.2, hρ_pos]⟩,
        ⟨by linarith only [hx.2.1, Real.pi_pos], by linarith only [hx.2.2, Real.pi_pos]⟩⟩
      exact (hf2_slab x hxR).le
    · exact hw.2.2.le
    · exact hw.2.2.le
  -- Step 8: Invoke `otherHalf_thm14_pushoff_lemmaB_contra_reg` → `False`!
  exact otherHalf_thm14_pushoff_lemmaB_contra_reg embedded regular minimal F
    (by linarith only [hRΩ_Ioo.1, hρ_pos]) hRΩ_trans
    (fun q hq => ball_subset_ball hRD_lt_RΩ.le (hSD_maps (hW_SD hq)))
    hΨsm hNsm hΨinj hΨprop sign hsign hS hU_in_V hG_in_V hk_ne
    hρ_pos hr_in_le4 (by linarith only [hr_out, hρ_pos]) hφ₁_in
    hW₁_open hW₂_open hUin_open hUout_open hW₁_conn hW₂_conn hW_disj hU_disj
    (hW₁_cl.trans hW₁_ball) (hW₂_cl.trans hW₂_ball)
    (fun _ h => ⟨h.1, h.2.1⟩) (fun _ h => ⟨h.1, h.2.1⟩) hs₁_pos hs₂_pos
    (fun w hw => hpush₁ w (hW₁_cl hw)) (fun w hw => hpush₂ w (hW₂_cl hw))
    hb₁_mem hb₂_mem hconn_in ha₁_mem ha₂_mem hconn_out
    hH_pos hH_le hV_unit hV_tilt hReg_slab

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.a_halfspace_bound_only_along_south_cap_spherical_material_arcs_from_the_prescribed_main_turn_to_one_prescribed_interleaving_sheet_forces_the_other_half_conclusion
