import TwoAxisHelicoid.OtherHalfThm14Setup
import TwoAxisHelicoid.OtherHalfLemmaII11

/-!
# Node D5 — Theorem 1.4 (`cm3-case-i-and-ii13b.md` §1.4): Uniqueness & Opposite Orientation

Proves `otherHalf_thm14`: under the thin-slab ordered-sheets setup (`OtherHalfOrderedSheets` with
`m ≥ 1` inside an embedded minimal disk `V` in a thin tilted slab `|⟪V_s, X q - c_s⟫| ≤ H_slab`,
`otherHalfCs * r_in ≤ ρ*/4`, `2 * ρ* ≤ r_out`, `φ_b - φ_a ≥ 8π`, and a continuous unit normal `N_V`
on `V` pointing up on `Σ₁`), we MUST have:
* **`m = 1`** (there is a SINGLE sheet `g 0` in `E₁ ∩ Σ \ Σ₁`), AND
* **`g 0` is oppositely oriented to `Σ₁`** (`∀ x, N_V (sheet g 0 x) 2 < 0`).

Completely **E-free**, **unconditional on `T_I`** (`TubeTIUnconditional`), handles **X21**
(generic transverse radii `R_D ∈ (7ρ*/4, 15ρ*/8)` & `R_Ω ∈ (2ρ*, 3ρ*)`), **X23** (tilted slab via
`harmonic_closed_disk_slab_bound`), and **X24** (intrinsic-ball thin-slab graph via `OtherHalfLemmaB`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Topology ContDiff RealInnerProductSpace Manifold

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Focused private helpers (keeping local contexts small and elaboration fast) -/

private lemma otherHalf_thm14_proj_le_norm {M : Type*} (Y : M → Fin 3 → ℝ) (q : M) :
    ‖spatialGraphProjection 0 1 (Y q)‖ ≤ ‖coordinateToEuclidean (Y q)‖ := by
  have hsq : ‖spatialGraphProjection 0 1 (Y q)‖ ^ 2 ≤ ‖coordinateToEuclidean (Y q)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Complex.sq_norm, Complex.normSq_apply]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change Y q 0 * Y q 0 + Y q 1 * Y q 1 ≤ (Y q 0) ^ 2 + (Y q 1) ^ 2 + (Y q 2) ^ 2
    nlinarith only
  nlinarith only [hsq, norm_nonneg (spatialGraphProjection 0 1 (Y q)), norm_nonneg (coordinateToEuclidean (Y q))]

private lemma otherHalf_thm14_sheet_lift
    {M : Type*} [TopologicalSpace M] [Nonempty M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y) {V : Set M}
    {S : Set (ℝ × ℝ)} {h : ℝ × ℝ → ℝ} (hcont : ContinuousOn h S)
    (h_in_V : ∀ x ∈ S, ∃ q ∈ V, Y q = otherHalfBandMap (x.1, x.2, h x)) :
    let α : ℝ × ℝ → M := fun x => invFun Y (otherHalfBandMap (x.1, x.2, h x))
    (∀ x ∈ S, α x ∈ V ∧ Y (α x) = otherHalfBandMap (x.1, x.2, h x)) ∧
    ContinuousOn α S := by
  intro α
  have hspec : ∀ x ∈ S, α x ∈ V ∧ Y (α x) = otherHalfBandMap (x.1, x.2, h x) := fun x hx => by
    obtain ⟨q, hqV, hYq⟩ := h_in_V x hx
    have heq : α x = q := by dsimp [α]; rw [← hYq]; exact leftInverse_invFun embedded.injective q
    rw [heq]; exact ⟨hqV, hYq⟩
  refine ⟨hspec, ?_⟩
  rw [continuousOn_iff_continuous_domRestrict]
  have hcomp : Continuous (Y ∘ fun x : S => α x.1) := by
    have heq : (Y ∘ fun x : S => α x.1) = fun x : S => otherHalfBandMap (x.1.1, x.1.2, h x.1) := by
      funext x; exact (hspec x.1 x.2).2
    rw [heq]
    exact otherHalfBandMap_continuous.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).prodMk
          (continuousOn_iff_continuous_domRestrict.mp hcont)))
  exact embedded.isEmbedding.continuous_iff.mpr hcomp

private lemma otherHalf_thm14_box_in_W
    {M : Type*} [TopologicalSpace M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {W : TopologicalSpace.Opens M}
    {R_D ρstar r_in φ₁ : ℝ} {y₁ : M}
    (hρ_pos : 0 < ρstar) (hr_in_pos : 0 < r_in) (h5r : 5 * r_in < ρstar / 4)
    (hKD_W : closure (connectedComponentIn (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0:𝔼) R_D) y₁) ∩
        (coordinateToEuclidean ∘ Y) ⁻¹' closedBall (0:𝔼) (R_D - ρstar / 16) ⊆ (W : Set M))
    (hnorm_in_KD : ∀ q ∈ V, ‖spatialGraphProjection 0 1 (Y q)‖ ≤ 5 * ρstar / 4 →
      ‖coordinateToEuclidean (Y q)‖ ≤ R_D - ρstar / 16)
    {h : ℝ × ℝ → ℝ} {α : ℝ × ℝ → M}
    (hα_cont : ContinuousOn α (Icc (3 * r_in / 2) (39 * ρstar / 32 + ρstar / 32) ×ˢ
      Icc (φ₁ - Real.pi / 8 - Real.pi / 16) (φ₁ + Real.pi / 8 + Real.pi / 16)))
    (hα_spec : ∀ x ∈ Icc (3 * r_in / 2) (39 * ρstar / 32 + ρstar / 32) ×ˢ
        Icc (φ₁ - Real.pi / 8 - Real.pi / 16) (φ₁ + Real.pi / 8 + Real.pi / 16),
      α x ∈ V ∧ Y (α x) = otherHalfBandMap (x.1, x.2, h x))
    (hanchor : α (3 * r_in / 2, φ₁) ∈
      connectedComponentIn (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0:𝔼) R_D) y₁) :
    ∀ x ∈ Icc (3 * r_in / 2) (39 * ρstar / 32 + ρstar / 32) ×ˢ
        Icc (φ₁ - Real.pi / 8 - Real.pi / 16) (φ₁ + Real.pi / 8 + Real.pi / 16),
      α x ∈ (W : Set M) := by
  let Box_in := Icc (3 * r_in / 2) (39 * ρstar / 32 + ρstar / 32) ×ˢ
    Icc (φ₁ - Real.pi / 8 - Real.pi / 16) (φ₁ + Real.pi / 8 + Real.pi / 16)
  have hsubSD : α '' Box_in ⊆ connectedComponentIn (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0:𝔼) R_D) y₁ := by
    rw [connectedComponentIn_eq hanchor]
    refine ((isPreconnected_Icc.prod isPreconnected_Icc).image α hα_cont).subset_connectedComponentIn
      ⟨(3 * r_in / 2, φ₁), ⟨⟨le_rfl, by linarith only [h5r, hr_in_pos, hρ_pos]⟩,
        ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩⟩, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hspec := hα_spec x hx
    have hproj : ‖spatialGraphProjection 0 1 (Y (α x))‖ = x.1 := by
      rw [hspec.2, norm_spatialGraphProjection_otherHalfBandMap (by linarith only [hx.1.1, hr_in_pos])]
    exact ⟨hspec.1, mem_ball_zero_iff.mpr (by
      change ‖coordinateToEuclidean (Y (α x))‖ < R_D
      linarith only [hnorm_in_KD (α x) hspec.1 (by rw [hproj]; linarith only [hx.1.2, hρ_pos]), hρ_pos])⟩
  intro x hx
  have hspec := hα_spec x hx
  have hproj : ‖spatialGraphProjection 0 1 (Y (α x))‖ = x.1 := by
    rw [hspec.2, norm_spatialGraphProjection_otherHalfBandMap (by linarith only [hx.1.1, hr_in_pos])]
  exact hKD_W ⟨subset_closure (hsubSD ⟨x, hx, rfl⟩),
    mem_closedBall_zero_iff.mpr (hnorm_in_KD (α x) hspec.1 (by rw [hproj]; linarith only [hx.1.2, hρ_pos]))⟩

private lemma otherHalf_thm14_W_disjoint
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
    (hlt : ∀ x ∈ Icc (9 * ρstar / 16) (39 * ρstar / 32) ×ˢ Icc (φ₁ - Real.pi / 8) (φ₁ + Real.pi / 8),
      gl x < u x)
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
  linarith only [h2eq, hlt x₂ hx₂]

private lemma otherHalf_thm14_U_regions
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {Y : M → Fin 3 → ℝ} (hY_cont : Continuous Y)
    {V S_D : Set M} {W : TopologicalSpace.Opens M} (F : W ≃ₜ ball (0:ℂ) 1)
    {Ψ : ℂ → Fin 3 → ℝ} (hΨ_cont : ContinuousOn Ψ (ball (0:ℂ) 1))
    (hΨ_eq : ∀ w (hw : w ∈ ball (0:ℂ) 1), Ψ w = Y (F.symm ⟨w, hw⟩).1)
    {ρstar R_D : ℝ} (hρ_pos : 0 < ρstar) (hRD_Ioo : R_D ∈ Ioo (7 * ρstar / 4) (15 * ρstar / 8))
    (hSD_comp : IsCompact (closure S_D))
    (hSD_subV : S_D ⊆ V)
    (hSD_maps : ∀ q ∈ S_D, coordinateToEuclidean (Y q) ∈ ball (0:𝔼) R_D)
    (hW_SD : (W : Set M) ⊆ S_D)
    (hKD_W : closure S_D ∩ (coordinateToEuclidean ∘ Y) ⁻¹' closedBall (0:𝔼) (R_D - ρstar / 16) ⊆ (W : Set M))
    (hV_vert_lt : ∀ q ∈ V, ‖coordinateToEuclidean (Y q)‖ ≤ 2 * ρstar →
      |(coordinateToEuclidean (Y q)) 2| < ρstar / 2) :
    let U_in : Set ℂ := {w : ℂ | w ∈ ball (0:ℂ) 1 ∧ ‖spatialGraphProjection 0 1 (Ψ w)‖ < 11 * ρstar / 16}
    let U_out : Set ℂ := {w : ℂ | w ∈ ball (0:ℂ) 1 ∧ 19 * ρstar / 16 < ‖spatialGraphProjection 0 1 (Ψ w)‖}
    IsOpen U_in ∧ IsOpen U_out ∧ Disjoint (closure U_in) (closure U_out) ∧
    ∃ r_ann ∈ Ioo (0:ℝ) 1,
      ∀ {ρ_start ρ_end : ℝ}, ρ_start < ρ_end → ∀ {β : ℝ → M},
        ContinuousOn β (Icc ρ_start ρ_end) →
        ∀ (hβ_start : β ρ_start ∈ (W : Set M)), β ρ_end ∉ (W : Set M) →
        (∀ ρ ∈ Icc ρ_start ρ_end, 19 * ρstar / 16 < ‖spatialGraphProjection 0 1 (Y (β ρ))‖) →
        ∀ (w₀ : ℂ), (r_ann < ‖w₀‖ ∧ ‖w₀‖ < 1) →
        (F ⟨β ρ_start, hβ_start⟩).1 ∈ connectedComponentIn U_out w₀ := by
  intro U_in U_out
  have hXcont : Continuous (coordinateToEuclidean ∘ Y) := coordinateToEuclidean.continuous.comp hY_cont
  have hUin_open : IsOpen U_in := by
    have h1 : IsOpen ((ball (0:ℂ) 1) ∩ (fun w => ‖spatialGraphProjection 0 1 (Ψ w)‖) ⁻¹' Iio (11 * ρstar / 16)) :=
      ((spatialGraphProjection 0 1).continuous.comp_continuousOn hΨ_cont).norm.isOpen_inter_preimage
        isOpen_ball isOpen_Iio
    simpa only [U_in, Set.inter_def, mem_preimage, mem_Iio] using h1
  have hFrW_out : ∀ q ∈ frontier (W : Set M), 19 * ρstar / 16 < ‖spatialGraphProjection 0 1 (Y q)‖ := by
    intro q ⟨hqcl, hqnot⟩
    have hq_notW : q ∉ (W : Set M) := by rwa [W.isOpen.interior_eq] at hqnot
    have hq_clSD : q ∈ closure S_D := closure_mono hW_SD hqcl
    have hq_ge : R_D - ρstar / 16 < ‖coordinateToEuclidean (Y q)‖ := by
      by_contra hle; push Not at hle
      exact hq_notW (hKD_W ⟨hq_clSD, mem_closedBall_zero_iff.mpr hle⟩)
    have hq_vert : |(coordinateToEuclidean (Y q)) 2| ≤ ρstar / 2 := by
      have hcl : S_D ⊆ {p : M | |(coordinateToEuclidean (Y p)) 2| ≤ ρstar / 2} := fun p hp =>
        (hV_vert_lt p (hSD_subV hp) (by
          have := mem_ball_zero_iff.mp (hSD_maps p hp); linarith only [this, hRD_Ioo.2, hρ_pos])).le
      exact (isClosed_le (((EuclideanSpace.proj (2 : Fin 3)).continuous.comp hXcont).abs)
        continuous_const).closure_subset_iff.mpr hcl hq_clSD
    have hsq : ‖spatialGraphProjection 0 1 (Y q)‖ ^ 2 =
        ‖coordinateToEuclidean (Y q)‖ ^ 2 - ((coordinateToEuclidean (Y q)) 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Complex.sq_norm, Complex.normSq_apply]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      change Y q 0 * Y q 0 + Y q 1 * Y q 1 = (Y q 0) ^ 2 + (Y q 1) ^ 2 + (Y q 2) ^ 2 - (Y q 2) ^ 2
      ring
    have h27 : 27 * ρstar / 16 < ‖coordinateToEuclidean (Y q)‖ := by linarith only [hq_ge, hRD_Ioo.1]
    have hq2_sq : ((coordinateToEuclidean (Y q)) 2) ^ 2 ≤ (ρstar / 2) ^ 2 := by
      have := abs_le.mp hq_vert; nlinarith only [this.1, this.2]
    nlinarith only [hsq, h27, hq2_sq, hρ_pos, norm_nonneg (spatialGraphProjection 0 1 (Y q))]
  have hW_cl_comp : IsCompact (closure (W : Set M)) :=
    hSD_comp.of_isClosed_subset isClosed_closure (closure_mono hW_SD)
  obtain ⟨hUout_open, r_ann, hr_ann_Ioo, hA_sub, _, hray_conn⟩ :=
    otherHalf_outer_collar_connection hY_cont F hΨ_cont hΨ_eq hW_cl_comp hFrW_out
  have hUin_sub_ann : U_in ⊆ closedBall (0:ℂ) r_ann := fun w ⟨hw_ball, hw_lt⟩ => by
    rw [mem_closedBall_zero_iff]; by_contra hgt; push Not at hgt
    have hw_out := hA_sub ⟨hgt, mem_ball_zero_iff.mp hw_ball⟩
    linarith only [hw_lt, hw_out.2, hρ_pos]
  have hU_disj : Disjoint (closure U_in) (closure U_out) := by
    rw [Set.disjoint_left]; intro w hw1 hw2
    have hw_ball : w ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp (closure_minimal hUin_sub_ann isClosed_closedBall hw1)).trans_lt hr_ann_Ioo.2)
    have hcont_n : ContinuousAt (fun z => ‖spatialGraphProjection 0 1 (Ψ z)‖) w :=
      ((spatialGraphProjection 0 1).continuous.comp_continuousOn hΨ_cont).norm.continuousAt
        (isOpen_ball.mem_nhds hw_ball)
    have hle : ‖spatialGraphProjection 0 1 (Ψ w)‖ ≤ 11 * ρstar / 16 := by
      by_contra hgt; push Not at hgt
      obtain ⟨z, hz_nhd, hz_in⟩ := mem_closure_iff_nhds.mp hw1 _ (hcont_n.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgt))
      simp only [mem_preimage, mem_Ioi] at hz_nhd; linarith only [hz_nhd, hz_in.2]
    have hge : 19 * ρstar / 16 ≤ ‖spatialGraphProjection 0 1 (Ψ w)‖ := by
      by_contra hlt; push Not at hlt
      obtain ⟨z, hz_nhd, hz_out⟩ := mem_closure_iff_nhds.mp hw2 _ (hcont_n.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt))
      simp only [mem_preimage, mem_Iio] at hz_nhd; linarith only [hz_nhd, hz_out.2]
    linarith only [hle, hge, hρ_pos]
  exact ⟨hUin_open, hUout_open, hU_disj, r_ann, hr_ann_Ioo, hray_conn⟩

private lemma otherHalf_thm14_ray_in_Uin
    {M : Type*} [TopologicalSpace M]
    {Y : M → Fin 3 → ℝ} {W : TopologicalSpace.Opens M} (F : W ≃ₜ ball (0:ℂ) 1)
    {Ψ : ℂ → Fin 3 → ℝ}
    (hΨ_eq : ∀ w (hw : w ∈ ball (0:ℂ) 1), Ψ w = Y (F.symm ⟨w, hw⟩).1)
    {r_in ρstar φ₁ : ℝ} (hr_in_pos : 0 < r_in) (hρ_pos : 0 < ρstar) (h5r : 5 * r_in < ρstar / 4)
    {h : ℝ × ℝ → ℝ} {α : ℝ × ℝ → M}
    (hα_cont : ContinuousOn α (Icc (3 * r_in / 2) (5 * ρstar / 8) ×ˢ {φ₁}))
    (hα_W : ∀ ρ ∈ Icc (3 * r_in / 2) (5 * ρstar / 8), α (ρ, φ₁) ∈ (W : Set M))
    (hα_Y : ∀ ρ ∈ Icc (3 * r_in / 2) (5 * ρstar / 8),
      Y (α (ρ, φ₁)) = otherHalfBandMap (ρ, φ₁, h (ρ, φ₁)))
    (hW_lo : α (3 * r_in / 2, φ₁) ∈ (W : Set M))
    (hW_hi : α (5 * ρstar / 8, φ₁) ∈ (W : Set M)) :
    (F ⟨α (5 * ρstar / 8, φ₁), hW_hi⟩).1 ∈
      connectedComponentIn
        {w : ℂ | w ∈ ball (0:ℂ) 1 ∧ ‖spatialGraphProjection 0 1 (Ψ w)‖ < 11 * ρstar / 16}
        (F ⟨α (3 * r_in / 2, φ₁), hW_lo⟩).1 := by
  classical
  let rIcc : Set ℝ := Icc (3 * r_in / 2) (5 * ρstar / 8)
  let γ : ℝ → ℂ := fun ρ => if hρ : ρ ∈ rIcc then (F ⟨α (ρ, φ₁), hα_W ρ hρ⟩).1 else 0
  have hγ_cont : ContinuousOn γ rIcc := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hα1 : Continuous (fun ρ : rIcc => (⟨α (ρ.1, φ₁), hα_W ρ.1 ρ.2⟩ : W)) :=
      ((hα_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun ρ hρ => ⟨hρ, rfl⟩)).comp_continuous continuous_subtype_val (fun ρ => ρ.2)).subtype_mk _
    exact (continuous_subtype_val.comp (F.continuous.comp hα1)).congr fun ρ => by
      change (F _).1 = if hρ : ρ.1 ∈ rIcc then _ else 0; simp only [ρ.2, ↓reduceDIte]
  have hγ_sub : γ '' rIcc ⊆
      {w : ℂ | w ∈ ball (0:ℂ) 1 ∧ ‖spatialGraphProjection 0 1 (Ψ w)‖ < 11 * ρstar / 16} := by
    rintro _ ⟨ρ, hρ, rfl⟩
    have hEq : γ ρ = (F ⟨α (ρ, φ₁), hα_W ρ hρ⟩).1 := by dsimp [γ]; simp only [hρ, ↓reduceDIte]
    rw [hEq]; refine ⟨(F _).2, ?_⟩
    rw [hΨ_eq _ (F _).2]; simp only [Subtype.coe_eta, Homeomorph.symm_apply_apply]
    rw [hα_Y ρ hρ, norm_spatialGraphProjection_otherHalfBandMap (by linarith only [hρ.1, hr_in_pos])]
    linarith only [hρ.2, hρ_pos]
  have hlo : (3 * r_in / 2) ∈ rIcc := ⟨le_rfl, by linarith only [h5r, hr_in_pos, hρ_pos]⟩
  have hhi : (5 * ρstar / 8) ∈ rIcc := ⟨by linarith only [h5r, hr_in_pos, hρ_pos], le_rfl⟩
  exact (isPreconnected_Icc.image γ hγ_cont).subset_connectedComponentIn
    ⟨3 * r_in / 2, hlo, by dsimp [γ]; simp only [hlo, ↓reduceDIte]⟩
    hγ_sub ⟨5 * ρstar / 8, hhi, by dsimp [γ]; simp only [hhi, ↓reduceDIte]⟩

/-! ### 2. Main Theorem 1.4 (`cm3-case-i-and-ii13b.md` §1.4) -/

/-- **Node D5 — Theorem 1.4 (CM IV Prop II.1.3(b) core, E-free, X21/X23/X24, unconditional `T_I`).**
Inside an embedded minimal disk `V` in a thin tilted slab `|⟪V_s, X q - c_s⟫| ≤ H_slab` containing
`m ≥ 1` strictly ordered sheets `g : Fin m → ℝ × ℝ → ℝ` in `E₁ ∩ Σ \ Σ₁` (`OtherHalfOrderedSheets`),
we must have **`m = 1`** and **`g 0` oppositely oriented to `Σ₁`**! -/
theorem otherHalf_thm14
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
    (hφ_span : φ_a + 8 * Real.pi ≤ φ_b)
    (hG_2val : OtherHalfTwoValuedGraph r_in ((φ_a + φ_b) / 2 - Real.pi) u)
    (away : ∀ q ∈ frontier V, 4 * ρstar < dist (coordinateToEuclidean (Y q)) 0)
    (hU_in_V : ∀ x ∈ Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi),
      ∃ q ∈ V, Y q = otherHalfBandMap (x.1, x.2, u x))
    (hG_in_V : ∀ l : Fin m, ∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b,
      ∃ q ∈ V, Y q = otherHalfBandMap (x.1, x.2, g l x))
    {N_V : M → 𝔼} (hNV_cont : ContinuousOn N_V V)
    (hNV_unit : ∀ q ∈ V, TubeUnitNormalAt Y q (N_V q))
    (hNV_up_U : ∀ x ∈ Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi),
      ∀ q ∈ V, Y q = otherHalfBandMap (x.1, x.2, u x) → 0 < N_V q 2)
    (hNV_ne_G : ∀ l : Fin m, ∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b,
      ∀ q ∈ V, Y q = otherHalfBandMap (x.1, x.2, g l x) → N_V q 2 ≠ 0)
    {V_s c_s : SurfaceEuclideanSpace} {H_slab : ℝ}
    (hH_pos : 0 < H_slab) (hH_le : H_slab ≤ otherHalfLemmaBHMax ρstar / 2)
    (hV_unit : ‖V_s‖ = 1) (hV_tilt : ‖verticalUnit - V_s‖ ≤ otherHalfLemmaBTiltMax)
    (hV_slab : ∀ q ∈ V, |⟪V_s, coordinateToEuclidean (Y q) - c_s⟫| ≤ H_slab) :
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
    ⟨by dsimp [φ₁]; linarith only [hφ_span], by dsimp [φ₁]; linarith only [hφ_span]⟩
  let DomU : Set (ℝ × ℝ) := Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi)
  let Strip : Set (ℝ × ℝ) := otherHalfBandStrip r_in r_out φ_a φ_b
  have hStrip_DomU : Strip ⊆ DomU := fun x hx =>
    ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, by linarith [hx.2.2, Real.pi_pos]⟩⟩
  let instNE : Nonempty M := by
    obtain ⟨q, _, _⟩ := hU_in_V (r_in, φ_a)
      ⟨⟨le_rfl, hS.band.radii.le⟩, ⟨le_rfl, by linarith [hS.band.angles, Real.pi_pos]⟩⟩
    exact ⟨q⟩
  obtain ⟨hαU_spec, hαU_cont⟩ := otherHalf_thm14_sheet_lift embedded hS.band.continuousU hU_in_V
  let αU : ℝ × ℝ → M := fun x => invFun Y (otherHalfBandMap (x.1, x.2, u x))
  have hαG_lift : ∀ l : Fin m,
      (∀ x ∈ Strip, invFun Y (otherHalfBandMap (x.1, x.2, g l x)) ∈ V ∧
        Y (invFun Y (otherHalfBandMap (x.1, x.2, g l x))) = otherHalfBandMap (x.1, x.2, g l x)) ∧
      ContinuousOn (fun x => invFun Y (otherHalfBandMap (x.1, x.2, g l x))) Strip :=
    fun l => otherHalf_thm14_sheet_lift embedded (hS.continuousG l) (hG_in_V l)
  let αG : Fin m → ℝ × ℝ → M := fun l x => invFun Y (otherHalfBandMap (x.1, x.2, g l x))
  have hG_sign_const : ∀ l : Fin m,
      (∀ x ∈ Strip, 0 < N_V (αG l x) 2) ∨ (∀ x ∈ Strip, N_V (αG l x) 2 < 0) := fun l =>
    otherHalf_thm14_sheet_sign_const
      (hNV_cont.comp (hαG_lift l).2 fun x hx => ((hαG_lift l).1 x hx).1)
      (fun x hx => hNV_ne_G l x hx (αG l x) ((hαG_lift l).1 x hx).1 ((hαG_lift l).1 x hx).2)
  -- Assume for contradiction `¬ (m = 1 ∧ g 0 oppositely oriented)` and extract `(l, k₂ ≠ 0, sgn₂)`.
  by_contra hcontra
  obtain ⟨l, k₂, hk₂_ne, sgn₂, hsgn₂, hwall₂, hNV_sign₂⟩ :
      ∃ (l : Fin m) (k₂ : Fin (m + 1)), k₂ ≠ ⟨0, by omega⟩ ∧
        ∃ sgn₂ : ℝ, (sgn₂ = 1 ∨ sgn₂ = -1) ∧
          (∀ x ∈ Strip, (sgn₂ = -1 → g l x = otherHalfSubBandUpper u g k₂ x) ∧
            (sgn₂ = 1 → g l x = otherHalfSubBandLower u g k₂ x)) ∧
          (∀ x ∈ Strip, 0 < sgn₂ * (-N_V (αG l x) 2)) := by
    by_cases hm2 : 2 ≤ m
    · let l : Fin m := ⟨1, by omega⟩
      rcases hG_sign_const l with hup | hdn
      · refine ⟨l, ⟨2, by omega⟩, fun h => by have := congrArg Fin.val h; norm_num at this,
          -1, Or.inr rfl, fun x _ => ⟨fun _ => ?_, fun h => by norm_num at h⟩,
          fun x hx => by have := hup x hx; linarith⟩
        unfold otherHalfSubBandUpper; simp [l]
      · refine ⟨l, ⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; norm_num at this,
          1, Or.inl rfl, fun x _ => ⟨fun h => by norm_num at h, fun _ => ?_⟩,
          fun x hx => by have := hdn x hx; linarith⟩
        unfold otherHalfSubBandLower
        have hlt : (1 : ℕ) < m := by omega
        simp only [hlt, ↓reduceDIte]; rfl
    · have hm1 : m = 1 := by omega
      let l : Fin m := ⟨0, by omega⟩
      rcases hG_sign_const l with hup | hdn
      · refine ⟨l, ⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; norm_num at this,
          -1, Or.inr rfl, fun x _ => ⟨fun _ => ?_, fun h => by norm_num at h⟩,
          fun x hx => by have := hup x hx; linarith⟩
        unfold otherHalfSubBandUpper; simp [l]
      · exfalso; apply hcontra; refine ⟨hm1, fun x hx q hqV hYq => ?_⟩
        have hqeq : q = αG l x := embedded.injective (hYq.trans ((hαG_lift l).1 x hx).2.symm)
        rw [hqeq]; exact hdn x hx
  have hx12_strip : (3 * r_in / 2, φ₁) ∈ Strip :=
    ⟨⟨by linarith only [hr_in_pos], by linarith only [hr_in_le4, hr_out, hρ_pos]⟩,
     ⟨by linarith only [hφ₁_in.1, Real.pi_pos], by linarith only [hφ₁_in.2, Real.pi_pos]⟩⟩
  let y₁ : M := αU (3 * r_in / 2, φ₁)
  let y₂ : M := αG l (3 * r_in / 2, φ₁)
  have hy₁_V : y₁ ∈ V := (hαU_spec _ (hStrip_DomU hx12_strip)).1
  have hy₂_V : y₂ ∈ V := ((hαG_lift l).1 _ hx12_strip).1
  have hy₁_norm : ‖X y₁‖ < 5 * r_in := by
    change ‖coordinateToEuclidean (Y y₁)‖ < _
    rw [(hαU_spec _ (hStrip_DomU hx12_strip)).2]
    exact otherHalfTwoValued_norm_lt hG_2val ⟨⟨by linarith only [hr_in_pos], by linarith only [hr_in_pos]⟩,
      ⟨by dsimp only [φ₁]; linarith only [Real.pi_pos], by dsimp only [φ₁]; linarith only [Real.pi_pos]⟩⟩
  have hy₁_in_Cin : y₁ ∈ V ∩ X ⁻¹' ball (0:𝔼) (otherHalfCs * r_in) :=
    ⟨hy₁_V, mem_ball_zero_iff.mpr (hy₁_norm.trans h5r_lt_Cs)⟩
  -- Step 1 (X21): Generic radii `R_D ∈ (7ρ*/4, 15ρ*/8)`, `R_Ω ∈ (2ρ*, 3ρ*)`, Green sub-disk `(W, F, Ψ, N)`.
  obtain ⟨R_D, hRD_Ioo, _, hRD_comp⟩ := thin_slab_transverse_subball_closed_disk_generic
    embedded.continuous regular minimal openV H hH (0:𝔼)
    (by linarith only [hρ_pos] : 0 < 7 * ρstar / 4)
    (by linarith only [hρ_pos] : 7 * ρstar / 4 < 15 * ρstar / 8)
    (fun q hq => by linarith only [away q hq, hρ_pos])
  obtain ⟨R_Ω, hRΩ_Ioo, hRΩ_trans⟩ := minimal_surface_exists_regular_radius regular minimal (0:𝔼)
    (by linarith only [hρ_pos] : 0 ≤ 2 * ρstar) (by linarith only [hρ_pos] : 2 * ρstar < 3 * ρstar)
  have hRD_lt_RΩ : R_D < R_Ω := by linarith only [hRD_Ioo.2, hRΩ_Ioo.1, hρ_pos]
  have ⟨hV_vert_lt, hnorm_in_KD⟩ := otherHalf_thm14_slab_vert_and_KD hρ_pos hRD_Ioo.1
    hH_le hV_tilt hV_slab hy₁_V (hy₁_norm.trans h5r)
  have hy₁_ballRD : X y₁ ∈ ball (0:𝔼) R_D :=
    mem_ball_zero_iff.mpr (by linarith only [hy₁_norm, h5r, hRD_Ioo.1, hρ_pos])
  let S_D : Set M := connectedComponentIn (V ∩ X ⁻¹' ball (0:𝔼) R_D) y₁
  obtain ⟨hSD_open, hy₁_SD, _, hSD_comp, hSD_maps, hSD_fr, Db, hDb⟩ := hRD_comp y₁ hy₁_V hy₁_ballRD
  have hSD_subV : S_D ⊆ V := (connectedComponentIn_subset _ _).trans inter_subset_left
  let K_D : Set M := closure S_D ∩ X ⁻¹' closedBall (0:𝔼) (R_D - ρstar / 16)
  have hKD_comp : IsCompact K_D :=
    hSD_comp.of_isClosed_subset (isClosed_closure.inter (isClosed_closedBall.preimage hXcont)) inter_subset_left
  have hKD_subSD : K_D ⊆ S_D := fun q ⟨hqcl, hqle⟩ => by
    by_contra hnot
    have hsp : ‖X q‖ = R_D := mem_sphere_zero_iff_norm.mp (hSD_fr q ⟨hqcl, by rwa [hSD_open.interior_eq]⟩)
    linarith only [hsp, mem_closedBall_zero_iff.mp hqle, hρ_pos]
  obtain ⟨T_SD⟩ := otherHalf_closed_disk_interior_homeo_univ Db hDb
  obtain ⟨W, F, Ψ, N, hKD_W, hW_SD, hΨsm, hNsm, hΨinj, hΨprop⟩ :=
    otherHalf_green_disk_conformal_chart embedded.injective regular minimal (V := ⟨S_D, hSD_open⟩) T_SD hKD_comp hKD_subSD
  have hW_subV : (W : Set M) ⊆ V := hW_SD.trans hSD_subV
  obtain ⟨τ, hτ, hN_align⟩ := otherHalf_thm14_normal_align regular F
    hNsm.continuousOn (hNV_cont.mono hW_subV)
    (fun w hw => (hΨprop w hw).2.2.2.2) (fun q hq => hNV_unit q (hW_subV hq))
  let sign : ℝ := -τ
  have hsign : sign = 1 ∨ sign = -1 := by rcases hτ with rfl | rfl <;> simp [sign]
  have hsignN : ∀ w (hw : w ∈ ball (0:ℂ) 1), sign • N w = -N_V (F.symm ⟨w, hw⟩).1 := fun w hw => by
    rw [hN_align w hw, smul_smul]; rcases hτ with rfl | rfl <;> simp [sign]
  -- Step 2: Node D6 (`otherHalf_lemmaII11`) connects `y₁` to `y₂` inside `C_in ⊆ K_D ⊆ W`!
  have hSd_in_V : otherHalfTwoValuedImage r_in (φ₁ - Real.pi) u ⊆ X '' V := by
    rintro _ ⟨x, hx, rfl⟩
    have hxDom : x ∈ DomU := ⟨⟨hx.1.1, by linarith only [hx.1.2, h5r, hr_out, hρ_pos]⟩,
      ⟨by linarith only [hx.2.1, hφ₁_in.1, Real.pi_pos], by linarith only [hx.2.2, hφ₁_in.2, Real.pi_pos]⟩⟩
    exact ⟨αU x, (hαU_spec x hxDom).1, congrArg coordinateToEuclidean (hαU_spec x hxDom).2⟩
  obtain ⟨hy₂_conn_in, _⟩ := otherHalf_lemmaII11 embedded hpath regular minimal openV H hH hG_2val
    (fun q hq => by linarith only [away q hq, hr_in, hρ_pos]) hSd_in_V hy₁_V
    ⟨(3 * r_in / 2, φ₁), ⟨⟨by linarith only [hr_in_pos], by linarith only [hr_in_pos]⟩,
      ⟨by dsimp only [φ₁]; linarith only [Real.pi_pos], by dsimp only [φ₁]; linarith only [Real.pi_pos]⟩⟩,
      congrArg coordinateToEuclidean (hαU_spec _ (hStrip_DomU hx12_strip)).2.symm⟩
    y₂ hy₂_V
    ⟨otherHalfBandMap (3 * r_in / 2, φ₁, g l (3 * r_in / 2, φ₁)),
      ⟨(3 * r_in / 2, φ₁, g l (3 * r_in / 2, φ₁)),
        ⟨⟨by linarith only [hr_in_pos], by linarith only [hr_in_pos]⟩,
          ⟨by dsimp only [φ₁]; linarith only [Real.pi_pos], by dsimp only [φ₁]; linarith only [Real.pi_pos]⟩,
          (hS.between l _ hx12_strip).1, (hS.between l _ hx12_strip).2⟩, rfl⟩,
      congrArg coordinateToEuclidean ((hαG_lift l).1 _ hx12_strip).2.symm⟩
  let C_in : Set M := connectedComponentIn (V ∩ X ⁻¹' ball (0:𝔼) (otherHalfCs * r_in)) y₁
  have hCin_subSD : C_in ⊆ S_D :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hy₁_in_Cin)
      ((connectedComponentIn_subset _ _).trans (inter_subset_inter_right V
        (preimage_mono (ball_subset_ball (by linarith only [hr_in, hRD_Ioo.1, hρ_pos])))))
  have hCin_subW : C_in ⊆ (W : Set M) := fun q hq => hKD_W
    ⟨subset_closure (hCin_subSD hq), mem_closedBall_zero_iff.mpr
      (by linarith only [mem_ball_zero_iff.mp (connectedComponentIn_subset _ _ hq).2, hr_in, hRD_Ioo.1, hρ_pos])⟩
  have hy₁_W : y₁ ∈ (W : Set M) := hCin_subW (mem_connectedComponentIn hy₁_in_Cin)
  have hy₂_W : y₂ ∈ (W : Set M) := hCin_subW hy₂_conn_in
  -- Both sheets over `Box_in` lie inside `K_D ⊆ W`!
  let Box_in : Set (ℝ × ℝ) := Icc (3 * r_in / 2) (39 * ρstar / 32 + ρstar / 32) ×ˢ
    Icc (φ₁ - Real.pi / 8 - Real.pi / 16) (φ₁ + Real.pi / 8 + Real.pi / 16)
  have hBox_strip : Box_in ⊆ Strip := fun x hx =>
    ⟨⟨by linarith only [hx.1.1, hr_in_pos], by linarith only [hx.1.2, hr_out, hρ_pos]⟩,
     ⟨by linarith only [hx.2.1, hφ₁_in.1, Real.pi_pos], by linarith only [hx.2.2, hφ₁_in.2, Real.pi_pos]⟩⟩
  have hBox_U_W : ∀ x ∈ Box_in, αU x ∈ (W : Set M) :=
    otherHalf_thm14_box_in_W hρ_pos hr_in_pos h5r hKD_W hnorm_in_KD
      (hαU_cont.mono (hBox_strip.trans hStrip_DomU)) (fun x hx => hαU_spec x (hStrip_DomU (hBox_strip hx))) hy₁_SD
  have hBox_G_W : ∀ x ∈ Box_in, αG l x ∈ (W : Set M) :=
    otherHalf_thm14_box_in_W hρ_pos hr_in_pos h5r hKD_W hnorm_in_KD
      ((hαG_lift l).2.mono hBox_strip) (fun x hx => (hαG_lift l).1 x (hBox_strip hx)) (hW_SD hy₂_W)
  -- Step 3: Build the 4 open regions `W₁, W₂, U_in, U_out ⊆ ball 0 1` + inner/outer connections!
  let R_big : Set (ℝ × ℝ) :=
    Ioo (9 * ρstar / 16 - ρstar / 32) (39 * ρstar / 32 + ρstar / 32) ×ˢ
      Ioo (φ₁ - Real.pi / 8 - Real.pi / 16) (φ₁ + Real.pi / 8 + Real.pi / 16)
  let R_rect : Set (ℝ × ℝ) :=
    Ioo (9 * ρstar / 16) (39 * ρstar / 32) ×ˢ Ioo (φ₁ - Real.pi / 8) (φ₁ + Real.pi / 8)
  have hRbig_Box : R_big ⊆ Box_in := fun x hx =>
    ⟨⟨by linarith only [hx.1.1, h5r, hr_in_pos, hρ_pos], hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩
  have hαU_Wbig : ∀ x ∈ R_big, αU x ∈ (W : Set M) := fun x hx => hBox_U_W x (hRbig_Box hx)
  have hαG_Wbig : ∀ x ∈ R_big, αG l x ∈ (W : Set M) := fun x hx => hBox_G_W x (hRbig_Box hx)
  let f₁ : ℝ × ℝ → ℂ := fun x => if hx : x ∈ R_big then (F ⟨αU x, hαU_Wbig x hx⟩).1 else 0
  let f₂ : ℝ × ℝ → ℂ := fun x => if hx : x ∈ R_big then (F ⟨αG l x, hαG_Wbig x hx⟩).1 else 0
  let W₁ : Set ℂ := f₁ '' R_rect
  let W₂ : Set ℂ := f₂ '' R_rect
  let k₁ : Fin (m + 1) := ⟨0, by omega⟩
  obtain ⟨hW₁_open, hW₁_conn, hW₁_cl, hW₁_ball, s₁, hs₁_pos, hpush₁⟩ :=
    otherHalf_thm14_pushoff_in_subwedge F hΨsm hNsm hΨprop hS hρ_pos hr_in_le4 hr_out hφ₁_in
      k₁ (hαU_cont.mono ((hRbig_Box.trans hBox_strip).trans hStrip_DomU)) hαU_Wbig
      (fun x hx => (hαU_spec x (hStrip_DomU (hBox_strip (hRbig_Box hx)))).2)
      sign (-1) hsign (Or.inr rfl)
      (fun x _ => ⟨fun _ => by unfold otherHalfSubBandUpper; simp [k₁], fun h => by norm_num at h⟩)
      (fun x hx hW => by
        rw [hsignN _ (F ⟨αU x, hW⟩).2]; simp only [Subtype.coe_eta, Homeomorph.symm_apply_apply]
        have hxR : x ∈ R_big := ⟨⟨by linarith only [hx.1.1, hρ_pos], by linarith only [hx.1.2, hρ_pos]⟩,
          ⟨by linarith only [hx.2.1, Real.pi_pos], by linarith only [hx.2.2, Real.pi_pos]⟩⟩
        have hxDom := hStrip_DomU (hBox_strip (hRbig_Box hxR))
        have hup := hNV_up_U x hxDom (αU x) (hαU_spec x hxDom).1 (hαU_spec x hxDom).2
        change 0 < (-1 : ℝ) * (-N_V (αU x) 2); linarith only [hup])
  obtain ⟨hW₂_open, hW₂_conn, hW₂_cl, hW₂_ball, s₂, hs₂_pos, hpush₂⟩ :=
    otherHalf_thm14_pushoff_in_subwedge F hΨsm hNsm hΨprop hS hρ_pos hr_in_le4 hr_out hφ₁_in
      k₂ ((hαG_lift l).2.mono (hRbig_Box.trans hBox_strip)) hαG_Wbig
      (fun x hx => ((hαG_lift l).1 x (hBox_strip (hRbig_Box hx))).2)
      sign sgn₂ hsign hsgn₂ hwall₂
      (fun x hx hW => by
        rw [hsignN _ (F ⟨αG l x, hW⟩).2]; simp only [Subtype.coe_eta, Homeomorph.symm_apply_apply]
        exact hNV_sign₂ x (hBox_strip (hRbig_Box ⟨⟨by linarith only [hx.1.1, hρ_pos], by linarith only [hx.1.2, hρ_pos]⟩,
          ⟨by linarith only [hx.2.1, Real.pi_pos], by linarith only [hx.2.2, Real.pi_pos]⟩⟩)))
  have hW_disj : Disjoint (closure W₁) (closure W₂) :=
    otherHalf_thm14_W_disjoint F hρ_pos hαU_Wbig hαG_Wbig
      (fun x hx => (hαU_spec x (hStrip_DomU (hBox_strip (hRbig_Box hx)))).2)
      (fun x hx => ((hαG_lift l).1 x (hBox_strip (hRbig_Box hx))).2)
      (fun x hx => (hS.between l x (hBox_strip (hRbig_Box ⟨⟨by linarith only [hx.1.1, hρ_pos], by linarith only [hx.1.2, hρ_pos]⟩,
        ⟨by linarith only [hx.2.1, Real.pi_pos], by linarith only [hx.2.2, Real.pi_pos]⟩⟩))).2)
      hW₁_cl hW₂_cl
  obtain ⟨hUin_open, hUout_open, hU_disj, r_ann, hr_ann_Ioo, hray_conn⟩ :=
    otherHalf_thm14_U_regions embedded.continuous F hΨsm.continuousOn (fun w hw => (hΨprop w hw).1)
      hρ_pos hRD_Ioo hSD_comp hSD_subV hSD_maps hW_SD hKD_W hV_vert_lt
  let U_in : Set ℂ := {w : ℂ | w ∈ ball (0:ℂ) 1 ∧ ‖spatialGraphProjection 0 1 (Ψ w)‖ < 11 * ρstar / 16}
  let U_out : Set ℂ := {w : ℂ | w ∈ ball (0:ℂ) 1 ∧ 19 * ρstar / 16 < ‖spatialGraphProjection 0 1 (Ψ w)‖}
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
  have hf1_eq : ∀ x (hx : x ∈ R_big), f₁ x = (F ⟨αU x, hαU_Wbig x hx⟩).1 := fun x hx => by
    dsimp [f₁]; simp only [hx, ↓reduceDIte]
  have hf2_eq : ∀ x (hx : x ∈ R_big), f₂ x = (F ⟨αG l x, hαG_Wbig x hx⟩).1 := fun x hx => by
    dsimp [f₂]; simp only [hx, ↓reduceDIte]
  have hf1_proj : ∀ x (hx : x ∈ R_big), ‖spatialGraphProjection 0 1 (Ψ (f₁ x))‖ = x.1 := fun x hx => by
    rw [hf1_eq x hx, (hΨprop _ (F _).2).1]; simp only [Subtype.coe_eta, Homeomorph.symm_apply_apply]
    rw [(hαU_spec x (hStrip_DomU (hBox_strip (hRbig_Box hx)))).2,
      norm_spatialGraphProjection_otherHalfBandMap (by linarith only [hx.1.1, hρ_pos])]
  have hf2_proj : ∀ x (hx : x ∈ R_big), ‖spatialGraphProjection 0 1 (Ψ (f₂ x))‖ = x.1 := fun x hx => by
    rw [hf2_eq x hx, (hΨprop _ (F _).2).1]; simp only [Subtype.coe_eta, Homeomorph.symm_apply_apply]
    rw [((hαG_lift l).1 x (hBox_strip (hRbig_Box hx))).2,
      norm_spatialGraphProjection_otherHalfBandMap (by linarith only [hx.1.1, hρ_pos])]
  have hb₁_mem : b₁ ∈ W₁ ∩ U_in :=
    ⟨⟨_, hb_inR, rfl⟩, by dsimp only [b₁]; rw [hf1_eq _ hb_Rbig]; exact (F _).2,
      by dsimp only [b₁]; rw [hf1_proj _ hb_Rbig]; linarith only [hρ_pos]⟩
  have hb₂_mem : b₂ ∈ W₂ ∩ U_in :=
    ⟨⟨_, hb_inR, rfl⟩, by dsimp only [b₂]; rw [hf2_eq _ hb_Rbig]; exact (F _).2,
      by dsimp only [b₂]; rw [hf2_proj _ hb_Rbig]; linarith only [hρ_pos]⟩
  have ha₁_mem : a₁ ∈ W₁ ∩ U_out :=
    ⟨⟨_, ha_inR, rfl⟩, by dsimp only [a₁]; rw [hf1_eq _ ha_Rbig]; exact (F _).2,
      by dsimp only [a₁]; rw [hf1_proj _ ha_Rbig]; linarith only [hρ_pos]⟩
  have ha₂_mem : a₂ ∈ W₂ ∩ U_out :=
    ⟨⟨_, ha_inR, rfl⟩, by dsimp only [a₂]; rw [hf2_eq _ ha_Rbig]; exact (F _).2,
      by dsimp only [a₂]; rw [hf2_proj _ ha_Rbig]; linarith only [hρ_pos]⟩
  -- Inner connection `b₂ ∈ connectedComponentIn U_in b₁`!
  have hconn_in : b₂ ∈ connectedComponentIn U_in b₁ := by
    let w_y1 : ℂ := (F ⟨y₁, hy₁_W⟩).1
    let w_y2 : ℂ := (F ⟨y₂, hy₂_W⟩).1
    have hCin_to_Uin : (fun q : W => (F q).1) '' (Subtype.val ⁻¹' C_in) ⊆ U_in := by
      rintro _ ⟨q, hq, rfl⟩; refine ⟨(F q).2, ?_⟩
      rw [(hΨprop _ (F q).2).1]; simp only [Subtype.coe_eta, Homeomorph.symm_apply_apply]
      have hlt : ‖coordinateToEuclidean (Y q.1)‖ < otherHalfCs * r_in :=
        mem_ball_zero_iff.mp (connectedComponentIn_subset _ _ hq).2
      linarith only [otherHalf_thm14_proj_le_norm Y q.1, hlt, hr_in, hρ_pos]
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
      rw [show b₁ = (F ⟨αU (5 * ρstar / 8, φ₁), hαU_Wbig _ hb_Rbig⟩).1 from hf1_eq _ hb_Rbig]
      exact otherHalf_thm14_ray_in_Uin F (fun w hw => (hΨprop w hw).1) hr_in_pos hρ_pos h5r
        (hαU_cont.mono ((hrSub.trans hBox_strip).trans hStrip_DomU))
        (fun ρ hρ => hBox_U_W (ρ, φ₁) (hrSub ⟨hρ, rfl⟩))
        (fun ρ hρ => (hαU_spec (ρ, φ₁) (hStrip_DomU (hBox_strip (hrSub ⟨hρ, rfl⟩)))).2)
        hy₁_W (hαU_Wbig _ hb_Rbig)
    have hb2_wy2 : b₂ ∈ connectedComponentIn U_in w_y2 := by
      rw [show b₂ = (F ⟨αG l (5 * ρstar / 8, φ₁), hαG_Wbig _ hb_Rbig⟩).1 from hf2_eq _ hb_Rbig]
      exact otherHalf_thm14_ray_in_Uin F (fun w hw => (hΨprop w hw).1) hr_in_pos hρ_pos h5r
        ((hαG_lift l).2.mono (hrSub.trans hBox_strip))
        (fun ρ hρ => hBox_G_W (ρ, φ₁) (hrSub ⟨hρ, rfl⟩))
        (fun ρ hρ => ((hαG_lift l).1 (ρ, φ₁) (hBox_strip (hrSub ⟨hρ, rfl⟩))).2)
        hy₂_W (hαG_Wbig _ hb_Rbig)
    rw [← connectedComponentIn_eq hb1_wy1, connectedComponentIn_eq hwy2_wy1]
    exact hb2_wy2
  -- Outer connection `a₁ ∈ connectedComponentIn U_out a₂`!
  have hconn_out : a₁ ∈ connectedComponentIn U_out a₂ := by
    let w_ann : ℂ := ((r_ann + 1) / 2 : ℝ)
    have hw_ann : r_ann < ‖w_ann‖ ∧ ‖w_ann‖ < 1 := by
      dsimp [w_ann]; rw [Complex.norm_real, Real.norm_of_nonneg (by linarith only [hr_ann_Ioo.1])]
      exact ⟨by linarith only [hr_ann_Ioo.2], by linarith only [hr_ann_Ioo.2]⟩
    have hout_sub : ∀ ρ ∈ Icc (77 * ρstar / 64) (31 * ρstar / 16), (ρ, φ₁) ∈ Strip := fun ρ hρ =>
      ⟨⟨by linarith only [hρ.1, hr_in_le4, hρ_pos], by linarith only [hρ.2, hr_out, hρ_pos]⟩,
       ⟨by linarith only [hφ₁_in.1, Real.pi_pos], by linarith only [hφ₁_in.2, Real.pi_pos]⟩⟩
    have h1_ann : a₁ ∈ connectedComponentIn U_out w_ann := by
      rw [show a₁ = (F ⟨αU (77 * ρstar / 64, φ₁), hαU_Wbig _ ha_Rbig⟩).1 from hf1_eq _ ha_Rbig]
      exact hray_conn (by linarith only [hρ_pos])
        (hαU_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun ρ hρ => hStrip_DomU (hout_sub ρ hρ))
        (hαU_Wbig _ ha_Rbig)
        (fun hmemW => by
          dsimp only [Function.comp_apply, id_eq] at hmemW
          have hlt : ‖coordinateToEuclidean (Y (αU (31 * ρstar / 16, φ₁)))‖ < R_D :=
            mem_ball_zero_iff.mp (hSD_maps (hW_SD hmemW))
          have h1 : ‖spatialGraphProjection 0 1 (Y (αU (31 * ρstar / 16, φ₁)))‖ = 31 * ρstar / 16 := by
            rw [(hαU_spec _ (hStrip_DomU (hout_sub _ ⟨by linarith only [hρ_pos], le_rfl⟩))).2,
              norm_spatialGraphProjection_otherHalfBandMap (by linarith only [hρ_pos])]
          linarith only [hlt, h1, otherHalf_thm14_proj_le_norm Y (αU (31 * ρstar / 16, φ₁)), hRD_Ioo.2, hρ_pos])
        (fun ρ hρ => by
          dsimp only [Function.comp_apply, id_eq]
          rw [(hαU_spec _ (hStrip_DomU (hout_sub ρ hρ))).2,
            norm_spatialGraphProjection_otherHalfBandMap (by linarith only [hρ.1, hρ_pos])]
          linarith only [hρ.1, hρ_pos])
        w_ann hw_ann
    have h2_ann : a₂ ∈ connectedComponentIn U_out w_ann := by
      rw [show a₂ = (F ⟨αG l (77 * ρstar / 64, φ₁), hαG_Wbig _ ha_Rbig⟩).1 from hf2_eq _ ha_Rbig]
      exact hray_conn (by linarith only [hρ_pos])
        ((hαG_lift l).2.comp (continuous_id.prodMk continuous_const).continuousOn fun ρ hρ => hout_sub ρ hρ)
        (hαG_Wbig _ ha_Rbig)
        (fun hmemW => by
          dsimp only [Function.comp_apply, id_eq] at hmemW
          have hlt : ‖coordinateToEuclidean (Y (αG l (31 * ρstar / 16, φ₁)))‖ < R_D :=
            mem_ball_zero_iff.mp (hSD_maps (hW_SD hmemW))
          have h1 : ‖spatialGraphProjection 0 1 (Y (αG l (31 * ρstar / 16, φ₁)))‖ = 31 * ρstar / 16 := by
            rw [((hαG_lift l).1 _ (hout_sub _ ⟨by linarith only [hρ_pos], le_rfl⟩)).2,
              norm_spatialGraphProjection_otherHalfBandMap (by linarith only [hρ_pos])]
          linarith only [hlt, h1, otherHalf_thm14_proj_le_norm Y (αG l (31 * ρstar / 16, φ₁)), hRD_Ioo.2, hρ_pos])
        (fun ρ hρ => by
          dsimp only [Function.comp_apply, id_eq]
          rw [((hαG_lift l).1 _ (hout_sub ρ hρ)).2,
            norm_spatialGraphProjection_otherHalfBandMap (by linarith only [hρ.1, hρ_pos])]
          linarith only [hρ.1, hρ_pos])
        w_ann hw_ann
    rw [← connectedComponentIn_eq h2_ann]; exact h1_ann
  -- Steps 4–7: Invoke `otherHalf_thm14_pushoff_lemmaB_contra` → `False`!
  exact otherHalf_thm14_pushoff_lemmaB_contra embedded regular minimal F hW_subV
    (by linarith only [hRΩ_Ioo.1, hρ_pos]) hRΩ_trans
    (fun q hq => ball_subset_ball hRD_lt_RΩ.le (hSD_maps (hW_SD hq)))
    hΨsm hNsm hΨinj hΨprop sign hsign hS hU_in_V hG_in_V hk₂_ne.symm
    hρ_pos hr_in_le4 (by linarith only [hr_out, hρ_pos]) hφ₁_in
    hW₁_open hW₂_open hUin_open hUout_open hW₁_conn hW₂_conn hW_disj hU_disj
    (hW₁_cl.trans hW₁_ball) (hW₂_cl.trans hW₂_ball)
    (fun _ h => h) (fun _ h => h) hs₁_pos hs₂_pos
    (fun w hw => hpush₁ w (hW₁_cl hw)) (fun w hw => hpush₂ w (hW₂_cl hw))
    hb₁_mem hb₂_mem hconn_in ha₁_mem ha₂_mem hconn_out
    hH_pos hH_le hV_unit hV_tilt hV_slab

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.otherHalf_thm14
