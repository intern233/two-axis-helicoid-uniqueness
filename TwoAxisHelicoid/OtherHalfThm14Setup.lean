import TwoAxisHelicoid.OtherHalfThm14Helpers
import TwoAxisHelicoid.OtherHalfSmoothLoop
import TwoAxisHelicoid.OtherHalfLemmaB
import TwoAxisHelicoid.OtherHalfFootTransverse
import TwoAxisHelicoid.HarmonicClosedDiskHull

/-!
# Node D5 — Theorem 1.4 Setup & Push-Off Contradiction (`OtherHalfThm14Setup`)

Modular building blocks for `OtherHalfThm14` (keeping each module fast and well under 800 lines):
1. `otherHalf_thm14_sheet_sign_const`: constant normal-sign dichotomy on a connected strip.
2. `otherHalf_thm14_normal_align`: aligns conformal Green-chart normal `N` with `± N_V` on `ball 0 1`.
3. `otherHalf_thm14_pushoff_in_subwedge`: uniform push-off containment in `otherHalfLemmaBSubWedge`.
4. `otherHalf_thm14_pullback_arcs`: pulls back the 4 boundary intervals along any degree `±1`
   weakly monotone Morrey trace lift `ψ`.
5. `otherHalf_thm14_Cs_gt_five`, `otherHalf_thm14_HMax_lt`, `otherHalf_thm14_slab_vert_and_KD`:
   tilted-slab vertical & extrinsic-ball bounds for `K_D` and `frontier W`.
6. `otherHalf_thm14_pushoff_lemmaB_contra`: given the 4 open regions `W₁, W₂, U_in, U_out` in the
   Green disk chart `ball 0 1` with push-offs into distinct sub-bands `k₁ ≠ k₂`, constructs the
   4-region `C^∞` embedded loop (`otherHalf_four_region_smooth_loop`), lifts it to an unconditionally
   immersed F6 push-off Morrey disk (`tube_pushoff_stable_disk_immersed`), verifies the X23 tilted-slab
   bound (`harmonic_closed_disk_slab_bound`), pulls back the 4 arcs along the weak-monotone Morrey
   trace, and derives `False` from `otherHalf_lemmaB`!
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Topology ContDiff RealInnerProductSpace Manifold

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Continuity helpers: constant sign on connected strips & normal alignment on `ball 0 1` -/

theorem otherHalf_thm14_sheet_sign_const
    {r_in r_out φ_a φ_b : ℝ} {α : ℝ × ℝ → 𝔼}
    (hcont : ContinuousOn α (otherHalfBandStrip r_in r_out φ_a φ_b))
    (hne : ∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b, α x 2 ≠ 0) :
    (∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b, 0 < α x 2) ∨
    (∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b, α x 2 < 0) := by
  by_cases hemp : (otherHalfBandStrip r_in r_out φ_a φ_b).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hemp
    have hconn : IsPreconnected (otherHalfBandStrip r_in r_out φ_a φ_b) :=
      isPreconnected_Ioo.prod isPreconnected_Ioo
    have hf_cont : ContinuousOn (fun x => α x 2) (otherHalfBandStrip r_in r_out φ_a φ_b) :=
      (EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn hcont
    have him : IsPreconnected ((fun x => α x 2) '' otherHalfBandStrip r_in r_out φ_a φ_b) :=
      hconn.image _ hf_cont
    rcases lt_or_gt_of_ne (hne x₀ hx₀) with hneg0 | hpos0
    · right
      intro x hx
      by_contra hge; push Not at hge
      obtain ⟨y, hy, hy0⟩ := him.Icc_subset ⟨x₀, hx₀, rfl⟩ ⟨x, hx, rfl⟩ ⟨hneg0.le, hge⟩
      exact hne y hy hy0
    · left
      intro x hx
      by_contra hle; push Not at hle
      obtain ⟨y, hy, hy0⟩ := him.Icc_subset ⟨x, hx, rfl⟩ ⟨x₀, hx₀, rfl⟩ ⟨hle, hpos0.le⟩
      exact hne y hy hy0
  · rw [Set.not_nonempty_iff_eq_empty] at hemp
    left; intro x hx; rw [hemp] at hx; exact False.elim hx

theorem otherHalf_thm14_normal_align
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {W : TopologicalSpace.Opens M} (F : W ≃ₜ ball (0:ℂ) 1)
    {N : ℂ → 𝔼} {N_V : M → 𝔼}
    (hN_cont : ContinuousOn N (ball (0:ℂ) 1))
    (hNV_cont : ContinuousOn N_V (W : Set M))
    (hN_unit : ∀ w (hw : w ∈ ball (0:ℂ) 1), TubeUnitNormalAt Y (F.symm ⟨w, hw⟩).1 (N w))
    (hNV_unit : ∀ q ∈ (W : Set M), TubeUnitNormalAt Y q (N_V q)) :
    ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧
      ∀ w (hw : w ∈ ball (0:ℂ) 1), N w = τ • N_V (F.symm ⟨w, hw⟩).1 := by
  classical
  have hpm : ∀ w (hw : w ∈ ball (0:ℂ) 1),
      N w = N_V (F.symm ⟨w, hw⟩).1 ∨ N w = -N_V (F.symm ⟨w, hw⟩).1 := by
    intro w hw
    let q : M := (F.symm ⟨w, hw⟩).1
    have hq_src : q ∈ (chartAt ℂ q).source := mem_chart_source ℂ q
    have h1 := tubeUnitNormalAt_eq (regular q) hq_src (hN_unit w hw)
    have h2 := tubeUnitNormalAt_eq (regular q) hq_src (hNV_unit q (F.symm ⟨w, hw⟩).2)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · left; rw [h1, h2]
    · right; rw [h1, h2, neg_neg]
    · right; rw [h1, h2]
    · left; rw [h1, h2]
  let g : ℂ → ℝ := fun w => if hw : w ∈ ball (0:ℂ) 1 then ⟪N w, N_V (F.symm ⟨w, hw⟩).1⟫ else 0
  have hg_val : ∀ w (hw : w ∈ ball (0:ℂ) 1), g w = 1 ∨ g w = -1 := by
    intro w hw
    have hg_eq : g w = ⟪N w, N_V (F.symm ⟨w, hw⟩).1⟫ := by dsimp [g]; simp only [hw, ↓reduceDIte]
    have hn1 : ‖N_V (F.symm ⟨w, hw⟩).1‖ = 1 := (hNV_unit _ (F.symm ⟨w, hw⟩).2).1
    rw [hg_eq]
    rcases hpm w hw with h | h
    · left; rw [h, real_inner_self_eq_norm_sq, hn1, one_pow]
    · right; rw [h, inner_neg_left, real_inner_self_eq_norm_sq, hn1, one_pow]
  have hg_cont : ContinuousOn g (ball (0:ℂ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hFsymm : Continuous (fun w : ball (0:ℂ) 1 => (F.symm w).1) :=
      continuous_subtype_val.comp F.symm.continuous
    have hNV_w : Continuous (fun w : ball (0:ℂ) 1 => N_V (F.symm w).1) :=
      hNV_cont.comp_continuous hFsymm fun w => (F.symm w).2
    have hN_w : Continuous (fun w : ball (0:ℂ) 1 => N w.1) :=
      continuousOn_iff_continuous_domRestrict.mp hN_cont
    refine (hN_w.inner hNV_w).congr fun w => ?_
    change ⟪N w.1, N_V (F.symm w).1⟫ = if hw : w.1 ∈ ball (0:ℂ) 1 then ⟪N w.1, N_V (F.symm ⟨w.1, hw⟩).1⟫ else 0
    simp only [w.2, ↓reduceDIte, Subtype.coe_eta]
  have h0_ball : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self zero_lt_one
  have him : IsPreconnected (g '' ball (0:ℂ) 1) := (convex_ball (0:ℂ) 1).isPreconnected.image g hg_cont
  have hconst : ∀ w ∈ ball (0:ℂ) 1, g w = g 0 := fun w hw => by
    by_contra hne
    rcases hg_val 0 h0_ball with h0 | h0 <;> rcases hg_val w hw with h1 | h1
    · exact hne (h1.trans h0.symm)
    · obtain ⟨z, hz, hz0⟩ := him.Icc_subset ⟨w, hw, rfl⟩ ⟨0, h0_ball, rfl⟩
        (show (0 : ℝ) ∈ Icc (g w) (g 0) from ⟨by linarith, by linarith⟩)
      rcases hg_val z hz with h | h <;> linarith
    · obtain ⟨z, hz, hz0⟩ := him.Icc_subset ⟨0, h0_ball, rfl⟩ ⟨w, hw, rfl⟩
        (show (0 : ℝ) ∈ Icc (g 0) (g w) from ⟨by linarith, by linarith⟩)
      rcases hg_val z hz with h | h <;> linarith
    · exact hne (h1.trans h0.symm)
  refine ⟨g 0, hg_val 0 h0_ball, fun w hw => ?_⟩
  have hgw := hconst w hw
  have hg_eq : g w = ⟪N w, N_V (F.symm ⟨w, hw⟩).1⟫ := by dsimp [g]; simp only [hw, ↓reduceDIte]
  have hn1 : ‖N_V (F.symm ⟨w, hw⟩).1‖ = 1 := (hNV_unit _ (F.symm ⟨w, hw⟩).2).1
  rcases hpm w hw with h | h
  · have h1 : g w = 1 := by rw [hg_eq, h, real_inner_self_eq_norm_sq, hn1, one_pow]
    rw [← hgw, h1, one_smul]; exact h
  · have h1 : g w = -1 := by rw [hg_eq, h, inner_neg_left, real_inner_self_eq_norm_sq, hn1, one_pow]
    rw [← hgw, h1, neg_one_smul]; exact h

/-! ### 2. Uniform push-off containment in `otherHalfLemmaBSubWedge` -/

theorem otherHalf_thm14_pushoff_in_subwedge
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {W : TopologicalSpace.Opens M} (F : W ≃ₜ ball (0:ℂ) 1)
    {Ψ : ℂ → Fin 3 → ℝ} {N : ℂ → 𝔼}
    (hΨsm : ContDiffOn ℝ ∞ Ψ (ball (0:ℂ) 1))
    (hNsm : ContDiffOn ℝ ∞ N (ball (0:ℂ) 1))
    (hΨprop : ∀ w (hw : w ∈ ball (0:ℂ) 1),
      Ψ w = Y (F.symm ⟨w, hw⟩).1 ∧
      Injective (fderiv ℝ Ψ w) ∧
      ‖N w‖ = 1 ∧
      (∀ v : ℂ, ⟪N w, coordinateToEuclidean (fderiv ℝ Ψ w v)⟫ = 0) ∧
      TubeUnitNormalAt Y (F.symm ⟨w, hw⟩).1 (N w))
    {m : ℕ} {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ} {g : Fin m → ℝ × ℝ → ℝ}
    (hS : OtherHalfOrderedSheets r_in r_out φ_a φ_b u g)
    {ρstar φ₁ : ℝ} (hρ_pos : 0 < ρstar)
    (hr_in : r_in ≤ ρstar / 4) (hr_out : 2 * ρstar ≤ r_out)
    (hφ₁_in : φ_a + 4 * Real.pi ≤ φ₁ ∧ φ₁ ≤ φ_b - 4 * Real.pi)
    (k : Fin (m + 1)) {h : ℝ × ℝ → ℝ} {α : ℝ × ℝ → M}
    (hα_cont : ContinuousOn α
      (Ioo (9 * ρstar / 16 - ρstar / 32) (39 * ρstar / 32 + ρstar / 32) ×ˢ
        Ioo (φ₁ - Real.pi / 8 - Real.pi / 16) (φ₁ + Real.pi / 8 + Real.pi / 16)))
    (hα_W : ∀ x ∈ Ioo (9 * ρstar / 16 - ρstar / 32) (39 * ρstar / 32 + ρstar / 32) ×ˢ
        Ioo (φ₁ - Real.pi / 8 - Real.pi / 16) (φ₁ + Real.pi / 8 + Real.pi / 16), α x ∈ (W : Set M))
    (hα_Y : ∀ x ∈ Ioo (9 * ρstar / 16 - ρstar / 32) (39 * ρstar / 32 + ρstar / 32) ×ˢ
        Ioo (φ₁ - Real.pi / 8 - Real.pi / 16) (φ₁ + Real.pi / 8 + Real.pi / 16),
      Y (α x) = otherHalfBandMap (x.1, x.2, h x))
    (sign sgn_v : ℝ) (hsign : sign = 1 ∨ sign = -1) (hsgn_v : sgn_v = 1 ∨ sgn_v = -1)
    (hwall_eq : ∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b,
      (sgn_v = -1 → h x = otherHalfSubBandUpper u g k x) ∧
      (sgn_v = 1 → h x = otherHalfSubBandLower u g k x))
    (hN_sign : ∀ x ∈ Icc (9 * ρstar / 16) (39 * ρstar / 32) ×ˢ
        Icc (φ₁ - Real.pi / 8) (φ₁ + Real.pi / 8),
      ∀ (hW : α x ∈ (W : Set M)), 0 < sgn_v * ((sign • N (F ⟨α x, hW⟩).1) 2)) :
    let R_big : Set (ℝ × ℝ) :=
      Ioo (9 * ρstar / 16 - ρstar / 32) (39 * ρstar / 32 + ρstar / 32) ×ˢ
        Ioo (φ₁ - Real.pi / 8 - Real.pi / 16) (φ₁ + Real.pi / 8 + Real.pi / 16)
    let K_rect : Set (ℝ × ℝ) :=
      Icc (9 * ρstar / 16) (39 * ρstar / 32) ×ˢ Icc (φ₁ - Real.pi / 8) (φ₁ + Real.pi / 8)
    let R_rect : Set (ℝ × ℝ) :=
      Ioo (9 * ρstar / 16) (39 * ρstar / 32) ×ˢ Ioo (φ₁ - Real.pi / 8) (φ₁ + Real.pi / 8)
    let f : ℝ × ℝ → ℂ := fun x => if hx : x ∈ R_big then (F ⟨α x, hα_W x hx⟩).1 else 0
    IsOpen (f '' R_rect) ∧
    IsPreconnected (f '' R_rect) ∧
    closure (f '' R_rect) ⊆ f '' K_rect ∧
    f '' K_rect ⊆ ball (0:ℂ) 1 ∧
    ∃ s₁ > 0, ∀ w ∈ f '' K_rect, ∀ s ∈ Ioo (0:ℝ) s₁,
      coordinateToEuclidean (Ψ w) + s • (sign • N w) ∈
        otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k ρstar φ₁ := by
  intro R_big K_rect R_rect f
  obtain ⟨hopen, hpreconn, hcl, hball, s₀, hs₀_pos, hpush⟩ :=
    otherHalf_sheet_open_chart_and_pushoff F hΨsm hNsm hΨprop
      (by linarith) (by linarith) (by linarith [Real.pi_pos])
      hα_cont hα_W hα_Y sign sgn_v hsign hsgn_v hN_sign
  refine ⟨hopen, hpreconn, hcl, hball, ?_⟩
  let K_big : Set (ℝ × ℝ) :=
    Icc (9 * ρstar / 16 - ρstar / 32) (39 * ρstar / 32 + ρstar / 32) ×ˢ
      Icc (φ₁ - Real.pi / 8 - Real.pi / 16) (φ₁ + Real.pi / 8 + Real.pi / 16)
  have hKbig_comp : IsCompact K_big := isCompact_Icc.prod isCompact_Icc
  have hKbig_strip : K_big ⊆ otherHalfBandStrip r_in r_out φ_a φ_b := fun x hx =>
    ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩,
     ⟨by linarith [hx.2.1, hφ₁_in.1, Real.pi_pos], by linarith [hx.2.2, hφ₁_in.2, Real.pi_pos]⟩⟩
  have hRbig_Kbig : R_big ⊆ K_big := fun x hx =>
    ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩
  have hKrect_Kbig : K_rect ⊆ K_big := fun x hx =>
    ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩,
     ⟨by linarith [hx.2.1, Real.pi_pos], by linarith [hx.2.2, Real.pi_pos]⟩⟩
  obtain ⟨hcLow, hcHi⟩ := otherHalfSubBand_walls_continuousOn hS k
  have hgap_cont : ContinuousOn (fun x => otherHalfSubBandUpper u g k x - otherHalfSubBandLower u g k x) K_big :=
    (hcHi.mono hKbig_strip).sub (hcLow.mono hKbig_strip)
  have hKbig_ne : K_big.Nonempty := ⟨(ρstar, φ₁),
    ⟨by linarith, by linarith⟩, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
  obtain ⟨x_min, hx_min, hmin⟩ := hKbig_comp.exists_isMinOn hKbig_ne hgap_cont
  let gap : ℝ := otherHalfSubBandUpper u g k x_min - otherHalfSubBandLower u g k x_min
  have hgap_pos : 0 < gap := sub_pos.mpr (hS.lower_lt_upper k (hKbig_strip hx_min))
  have hgap_le : ∀ x ∈ K_big, gap ≤ otherHalfSubBandUpper u g k x - otherHalfSubBandLower u g k x :=
    fun x hx => hmin hx
  have hucLow := hKbig_comp.uniformContinuousOn_of_continuous (hcLow.mono hKbig_strip)
  have hucHi := hKbig_comp.uniformContinuousOn_of_continuous (hcHi.mono hKbig_strip)
  rw [Metric.uniformContinuousOn_iff] at hucLow hucHi
  obtain ⟨δL, hδL_pos, hδL⟩ := hucLow (gap / 3) (by positivity)
  obtain ⟨δH, hδH_pos, hδH⟩ := hucHi (gap / 3) (by positivity)
  let δ_u : ℝ := min δL δH
  have hδu_pos : 0 < δ_u := lt_min hδL_pos hδH_pos
  let polar : ℝ × ℝ → ℂ := fun x => (x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * I)
  have hpolar_cont : Continuous polar :=
    (Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  have hpolar_inj : InjOn polar K_big := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hr1 : 0 < x₁.1 := by linarith [hx₁.1.1]
    have hr2 : 0 < x₂.1 := by linarith [hx₂.1.1]
    have hnorm := congrArg norm heq
    simp only [polar, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr1.le, Real.norm_of_nonneg hr2.le,
      Complex.norm_exp_ofReal_mul_I, mul_one] at hnorm
    have hexp : Complex.exp ((x₁.2 : ℂ) * I) = Complex.exp ((x₂.2 : ℂ) * I) :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr1.ne') (by simpa [polar, hnorm] using heq)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hdiff : x₁.2 - x₂.2 = (n : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im (show ((x₁.2 - x₂.2 : ℝ) : ℂ) * I = ((n : ℝ) * (2 * Real.pi) : ℝ) * I by
        push_cast; linear_combination hn)
      simpa using this
    have hlt2pi : |x₁.2 - x₂.2| < 2 * Real.pi := abs_lt.mpr
      ⟨by linarith [hx₁.2.1, hx₂.2.2, Real.pi_pos], by linarith [hx₁.2.2, hx₂.2.1, Real.pi_pos]⟩
    have hn0 : n = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      rw [hdiff, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)] at hlt2pi
      nlinarith [Real.pi_pos]
    rw [hn0, Int.cast_zero, zero_mul] at hdiff
    exact Prod.ext hnorm (by linarith)
  let Far : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {p | p.1 ∈ K_big ∧ p.2 ∈ K_big ∧ δ_u ≤ dist p.1 p.2}
  have hFar_comp : IsCompact Far :=
    (hKbig_comp.prod hKbig_comp).of_isClosed_subset
      ((hKbig_comp.isClosed.preimage continuous_fst).inter
        ((hKbig_comp.isClosed.preimage continuous_snd).inter
          (isClosed_le continuous_const (continuous_fst.dist continuous_snd))))
      (fun _ h => ⟨h.1, h.2.1⟩)
  obtain ⟨η_u, hηu_pos, hηu⟩ : ∃ η_u > 0, ∀ x₁ ∈ K_big, ∀ x₂ ∈ K_big,
      ‖polar x₁ - polar x₂‖ < η_u → dist x₁ x₂ < δ_u := by
    by_cases hne : Far.Nonempty
    · obtain ⟨p₀, hp₀, hmin_p⟩ := hFar_comp.exists_isMinOn hne
        ((hpolar_cont.comp continuous_fst).sub (hpolar_cont.comp continuous_snd)).norm.continuousOn
      have hpos : 0 < ‖polar p₀.1 - polar p₀.2‖ := by
        refine norm_pos_iff.mpr (sub_ne_zero.mpr fun heq => ?_)
        have h1 := hpolar_inj hp₀.1 hp₀.2.1 heq
        have hd : δ_u ≤ dist p₀.1 p₀.2 := hp₀.2.2
        rw [h1, dist_self] at hd
        linarith
      refine ⟨‖polar p₀.1 - polar p₀.2‖, hpos, fun x₁ hx₁ x₂ hx₂ hlt => ?_⟩
      by_contra hge; push Not at hge
      have hle : ‖polar p₀.1 - polar p₀.2‖ ≤ ‖polar x₁ - polar x₂‖ :=
        hmin_p (a := (x₁, x₂)) ⟨hx₁, hx₂, hge⟩
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, zero_lt_one, fun x₁ hx₁ x₂ hx₂ _ => ?_⟩
      by_contra hge; push Not at hge
      have : (x₁, x₂) ∈ Far := ⟨hx₁, hx₂, hge⟩
      rw [hne] at this; exact this
  let s₁ : ℝ := min s₀ (min (gap / 3) η_u)
  have hs₁_pos : 0 < s₁ := lt_min hs₀_pos (lt_min (by positivity) hηu_pos)
  refine ⟨s₁, hs₁_pos, fun w hw s hs => ?_⟩
  have hs_s0 : s < s₀ := hs.2.trans_le (min_le_left _ _)
  have hs_gap : s < gap / 3 := hs.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hs_eta : s < η_u := hs.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨x', hx'_Rbig, hP_eq, hside⟩ := hpush w hw s ⟨hs.1, hs_s0⟩
  obtain ⟨x, hx_Krect, hw_fx⟩ := hw
  have hx_Rbig : x ∈ R_big := ⟨⟨by linarith [hx_Krect.1.1], by linarith [hx_Krect.1.2]⟩,
    ⟨by linarith [hx_Krect.2.1, Real.pi_pos], by linarith [hx_Krect.2.2, Real.pi_pos]⟩⟩
  have hΨw_eq : Ψ w = otherHalfBandMap (x.1, x.2, h x) := by
    rw [← hw_fx]
    have hf_eq : f x = (F ⟨α x, hα_W x hx_Rbig⟩).1 := by dsimp [f]; simp only [hx_Rbig, ↓reduceDIte]
    have hwb : f x ∈ ball (0:ℂ) 1 := by rw [hf_eq]; exact (F _).2
    rw [(hΨprop (f x) hwb).1]
    have hsub : (F.symm ⟨f x, hwb⟩ : W) = ⟨α x, hα_W x hx_Rbig⟩ := by
      have : (⟨f x, hwb⟩ : ball (0:ℂ) 1) = F ⟨α x, hα_W x hx_Rbig⟩ := Subtype.ext hf_eq
      rw [this, Homeomorph.symm_apply_apply]
    rw [congrArg Subtype.val hsub]
    exact hα_Y x hx_Rbig
  have hN'1 : ‖sign • N w‖ = 1 := by
    have hsign_abs : |sign| = 1 := by rcases hsign with rfl | rfl <;> norm_num
    rw [norm_smul, Real.norm_eq_abs, hsign_abs, one_mul, (hΨprop w (hball ⟨x, hx_Krect, hw_fx⟩)).2.2.1]
  let P : 𝔼 := coordinateToEuclidean (Ψ w) + s • (sign • N w)
  have hpolar_diff : ‖polar x' - polar x‖ ≤ s := by
    have h1 : polar x' = spatialGraphProjection 0 1 (surfaceCartesianEquiv P) := by
      change polar x' = spatialGraphProjection 0 1 (surfaceCartesianEquiv (coordinateToEuclidean (Ψ w) + s • (sign • N w)))
      rw [hP_eq, surfaceCartesian_toEuclidean, spatialGraphProjection_otherHalfBandMap]
    have h2 : polar x = spatialGraphProjection 0 1 (surfaceCartesianEquiv (coordinateToEuclidean (Ψ w))) := by
      rw [surfaceCartesian_toEuclidean, hΨw_eq, spatialGraphProjection_otherHalfBandMap]
    have hsub : polar x' - polar x =
        spatialGraphProjection 0 1 (surfaceCartesianEquiv (s • (sign • N w))) := by
      rw [h1, h2, ← map_sub, ← map_sub]
      have : P - coordinateToEuclidean (Ψ w) = s • (sign • N w) := by dsimp [P]; abel
      rw [this]
    rw [hsub]
    have hproj_le : ∀ v : 𝔼, ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv v)‖ ≤ ‖v‖ := fun v => by
      have hsq : ‖spatialGraphProjection 0 1 (surfaceCartesianEquiv v)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Complex.sq_norm, Complex.normSq_apply]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        change v 0 * v 0 + v 1 * v 1 ≤ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
        nlinarith only
      nlinarith only [hsq, norm_nonneg (spatialGraphProjection 0 1 (surfaceCartesianEquiv v)), norm_nonneg v]
    exact (hproj_le _).trans (by rw [norm_smul, Real.norm_of_nonneg hs.1.le, hN'1, mul_one])
  have hdist_x : dist x' x < δ_u :=
    hηu x' (hRbig_Kbig hx'_Rbig) x (hKrect_Kbig hx_Krect) (hpolar_diff.trans_lt hs_eta)
  have hP2_diff : |P 2 - h x| ≤ s := by
    have hdiff : P 2 - h x = s * (sign • N w) 2 := by
      change (coordinateToEuclidean (Ψ w) + s • (sign • N w)) 2 - h x = _
      rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hΨw_eq]
      change h x + s * (sign • N w) 2 - h x = _; ring
    rw [hdiff, abs_mul, abs_of_pos hs.1]
    have hc2 : |(sign • N w) 2| ≤ 1 := by
      have hsq : ((sign • N w) 2) ^ 2 ≤ 1 := by
        have hns := congrArg (fun t : ℝ => t ^ 2) hN'1
        rw [one_pow, EuclideanSpace.norm_sq_eq] at hns
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hns
        nlinarith only [hns]
      exact abs_le.mpr ⟨by nlinarith only [hsq], by nlinarith only [hsq]⟩
    nlinarith only [hc2, hs.1]
  have hlow_lt : otherHalfSubBandLower u g k x' < P 2 := by
    rcases hsgn_v with rfl | rfl
    · rw [one_mul] at hside
      rw [(hwall_eq x' (hKbig_strip (hRbig_Kbig hx'_Rbig))).2 rfl] at hside
      linarith
    · have hgap_x := hgap_le x (hKrect_Kbig hx_Krect)
      have hh_x := (hwall_eq x (hKbig_strip (hKrect_Kbig hx_Krect))).1 rfl
      have hL_diff : |otherHalfSubBandLower u g k x' - otherHalfSubBandLower u g k x| < gap / 3 := by
        simpa [Real.dist_eq] using hδL x' (hRbig_Kbig hx'_Rbig) x (hKrect_Kbig hx_Krect)
          (hdist_x.trans_le (min_le_left _ _))
      linarith [(abs_le.mp hP2_diff).1, (abs_lt.mp hL_diff).2]
  have hhi_lt : P 2 < otherHalfSubBandUpper u g k x' := by
    rcases hsgn_v with rfl | rfl
    · have hgap_x := hgap_le x (hKrect_Kbig hx_Krect)
      have hh_x := (hwall_eq x (hKbig_strip (hKrect_Kbig hx_Krect))).2 rfl
      have hH_diff : |otherHalfSubBandUpper u g k x' - otherHalfSubBandUpper u g k x| < gap / 3 := by
        simpa [Real.dist_eq] using hδH x' (hRbig_Kbig hx'_Rbig) x (hKrect_Kbig hx_Krect)
          (hdist_x.trans_le (min_le_right _ _))
      linarith [(abs_le.mp hP2_diff).2, (abs_lt.mp hH_diff).1]
    · rw [neg_one_mul] at hside
      rw [(hwall_eq x' (hKbig_strip (hRbig_Kbig hx'_Rbig))).1 rfl] at hside
      linarith
  have hx'_strip := hKbig_strip (hRbig_Kbig hx'_Rbig)
  refine ⟨otherHalfBandMap (x'.1, x'.2, P 2),
    ⟨(x'.1, x'.2, P 2), ⟨⟨hx'_strip.1, hx'_strip.2, hlow_lt, hhi_lt⟩,
      ⟨by linarith [hx'_Rbig.1.1], by linarith [hx'_Rbig.1.2]⟩,
      abs_lt.mpr ⟨by linarith [hx'_Rbig.2.1, Real.pi_pos], by linarith [hx'_Rbig.2.2, Real.pi_pos]⟩⟩, rfl⟩,
    hP_eq.symm⟩

/-! ### 3. Pullback of the 4 boundary intervals along a weakly monotone Morrey trace lift -/

private lemma otherHalf_thm14_pullback_arcs_mono {ψ : ℝ → ℝ}
    (hψc : Continuous ψ) (hmono : Monotone ψ) (hper : ∀ s : ℝ, ψ (s + 1) = ψ s + 1)
    {t₁ t₂ t₃ : ℝ} (ht₁0 : 0 < t₁) (ht₁₂ : t₁ < t₂) (ht₂₃ : t₂ < t₃) (ht₃1 : t₃ < 1) :
    ∃ s₀ s₁ s₂ s₃ : ℝ,
      s₀ ≤ s₁ ∧ s₁ < s₂ ∧ s₂ ≤ s₃ ∧ s₃ < s₀ + 1 ∧
      (∀ s ∈ Icc s₀ s₁, ψ s ∈ Icc (0:ℝ) t₁) ∧
      (∀ s ∈ Ioo s₁ s₂, ψ s ∈ Ioo t₁ t₂) ∧
      (∀ s ∈ Icc s₂ s₃, ψ s ∈ Icc t₂ t₃) ∧
      (∀ s ∈ Ioo s₃ (s₀ + 1), ψ s ∈ Ioo t₃ 1) := by
  have hshiftN : ∀ (n : ℕ) (s : ℝ), ψ (s + (n : ℝ)) = ψ s + (n : ℝ) := fun n => by
    induction n with
    | zero => intro s; simp
    | succ n ih =>
      intro s; push_cast
      rw [show s + ((n : ℝ) + 1) = (s + (n : ℝ)) + 1 by ring, hper, ih]; ring
  have hshiftZ : ∀ (n : ℤ) (s : ℝ), ψ (s + (n : ℝ)) = ψ s + (n : ℝ) := fun n s => by
    rcases n with m | m
    · simpa using hshiftN m s
    · have h1 := hshiftN (m + 1) (s + (Int.negSucc m : ℝ))
      have hsum : s + (Int.negSucc m : ℝ) + ((m + 1 : ℕ) : ℝ) = s := by
        rw [Int.cast_negSucc]; push_cast; ring
      rw [hsum] at h1
      rw [Int.cast_negSucc] at h1 ⊢; push_cast at h1 ⊢; linarith
  have hex_lo : ∀ y : ℝ, ∃ s_lo : ℝ, ψ s_lo = y ∧ ∀ s < s_lo, ψ s < y := fun y => by
    let S : Set ℝ := {s : ℝ | y ≤ ψ s}
    have hS_ne : S.Nonempty := ⟨(⌈y - ψ 0⌉ : ℝ), by
      have h := hshiftZ ⌈y - ψ 0⌉ 0; rw [zero_add] at h
      have hc := Int.le_ceil (y - ψ 0)
      change y ≤ ψ _; linarith⟩
    have hS_bdd : BddBelow S := ⟨((⌊y - ψ 0⌋ - 1 : ℤ) : ℝ), fun s hs => by
      by_contra hlt; push Not at hlt
      have h1 := hmono hlt.le
      have h2 := hshiftZ (⌊y - ψ 0⌋ - 1) 0; rw [zero_add] at h2
      push_cast at h1 h2
      have hf := Int.floor_le (y - ψ 0)
      change y ≤ ψ s at hs; linarith⟩
    let s_lo : ℝ := sInf S
    have hs_mem : y ≤ ψ s_lo := (isClosed_le continuous_const hψc).csInf_mem hS_ne hS_bdd
    have hs_lt : ∀ s < s_lo, ψ s < y := fun s hs => by
      by_contra hge; push Not at hge; exact hs.not_ge (csInf_le hS_bdd hge)
    have hs_le : ψ s_lo ≤ y := by
      have htend : Tendsto (fun n : ℕ => s_lo - 1 / ((n : ℝ) + 1)) atTop (𝓝 s_lo) := by
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.sub h1
      exact le_of_tendsto (hψc.continuousAt.tendsto.comp htend)
        (Filter.Eventually.of_forall fun n => (hs_lt _ (by
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith)).le)
    exact ⟨s_lo, le_antisymm hs_le hs_mem, hs_lt⟩
  have hex_hi : ∀ y : ℝ, ∃ s_hi : ℝ, ψ s_hi = y ∧ ∀ s, s_hi < s → y < ψ s := fun y => by
    let S : Set ℝ := {s : ℝ | ψ s ≤ y}
    have hS_ne : S.Nonempty := ⟨(⌊y - ψ 0⌋ : ℝ), by
      have h := hshiftZ ⌊y - ψ 0⌋ 0; rw [zero_add] at h
      have hf := Int.floor_le (y - ψ 0)
      change ψ _ ≤ y; linarith⟩
    have hS_bdd : BddAbove S := ⟨((⌈y - ψ 0⌉ + 1 : ℤ) : ℝ), fun s hs => by
      by_contra hgt; push Not at hgt
      have h1 := hmono hgt.le
      have h2 := hshiftZ (⌈y - ψ 0⌉ + 1) 0; rw [zero_add] at h2
      push_cast at h1 h2
      have hc := Int.le_ceil (y - ψ 0)
      change ψ s ≤ y at hs; linarith⟩
    let s_hi : ℝ := sSup S
    have hs_mem : ψ s_hi ≤ y := (isClosed_le hψc continuous_const).csSup_mem hS_ne hS_bdd
    have hs_gt : ∀ s, s_hi < s → y < ψ s := fun s hs => by
      by_contra hle; push Not at hle; exact hs.not_ge (le_csSup hS_bdd hle)
    have hs_ge : y ≤ ψ s_hi := by
      have htend : Tendsto (fun n : ℕ => s_hi + 1 / ((n : ℝ) + 1)) atTop (𝓝 s_hi) := by
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.add h1
      exact ge_of_tendsto (hψc.continuousAt.tendsto.comp htend)
        (Filter.Eventually.of_forall fun n => (hs_gt _ (by
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith)).le)
    exact ⟨s_hi, le_antisymm hs_mem hs_ge, hs_gt⟩
  obtain ⟨s₀, hs₀_eq, hs₀_lt⟩ := hex_lo 0
  obtain ⟨s₁, hs₁_eq, hs₁_gt⟩ := hex_hi t₁
  obtain ⟨s₂, hs₂_eq, hs₂_lt⟩ := hex_lo t₂
  obtain ⟨s₃, hs₃_eq, hs₃_gt⟩ := hex_hi t₃
  have hs₀₁ : s₀ ≤ s₁ := by
    by_contra hgt; push Not at hgt
    have := hs₁_gt s₀ hgt; linarith
  have hs₁₂ : s₁ < s₂ := by
    by_contra hle; push Not at hle
    have := hmono hle; linarith
  have hs₂₃ : s₂ ≤ s₃ := by
    by_contra hgt; push Not at hgt
    have := hs₃_gt s₂ hgt; linarith
  have hs₃₄ : s₃ < s₀ + 1 := by
    by_contra hle; push Not at hle
    have := hmono hle; rw [hper, hs₀_eq] at this; linarith
  refine ⟨s₀, s₁, s₂, s₃, hs₀₁, hs₁₂, hs₂₃, hs₃₄,
    fun s hs => ⟨by have := hmono hs.1; linarith, by have := hmono hs.2; linarith⟩,
    fun s hs => ⟨hs₁_gt s hs.1, hs₂_lt s hs.2⟩,
    fun s hs => ⟨by have := hmono hs.1; linarith, by have := hmono hs.2; linarith⟩,
    fun s hs => ⟨hs₃_gt s hs.1, ?_⟩⟩
  have h1 := hs₀_lt (s - 1) (by linarith [hs.2])
  have h2 := hper (s - 1); rw [sub_add_cancel] at h2; linarith

theorem otherHalf_thm14_pullback_arcs {ψ : ℝ → ℝ} (hψc : Continuous ψ)
    (hψsign : (Monotone ψ ∧ ∀ s : ℝ, ψ (s + 1) = ψ s + 1) ∨
      (Antitone ψ ∧ ∀ s : ℝ, ψ (s + 1) = ψ s - 1))
    {t₁ t₂ t₃ : ℝ} (ht₁0 : 0 < t₁) (ht₁₂ : t₁ < t₂) (ht₂₃ : t₂ < t₃) (ht₃1 : t₃ < 1) :
    (∃ s₀ s₁ s₂ s₃ : ℝ,
      s₀ ≤ s₁ ∧ s₁ < s₂ ∧ s₂ ≤ s₃ ∧ s₃ < s₀ + 1 ∧
      (∀ s ∈ Icc s₀ s₁, ψ s ∈ Icc (0:ℝ) t₁) ∧
      (∀ s ∈ Ioo s₁ s₂, ψ s ∈ Ioo t₁ t₂) ∧
      (∀ s ∈ Icc s₂ s₃, ψ s ∈ Icc t₂ t₃) ∧
      (∀ s ∈ Ioo s₃ (s₀ + 1), ψ s ∈ Ioo t₃ 1)) ∨
    (∃ s₀ s₁ s₂ s₃ : ℝ,
      s₀ ≤ s₁ ∧ s₁ < s₂ ∧ s₂ ≤ s₃ ∧ s₃ < s₀ + 1 ∧
      (∀ s ∈ Icc s₀ s₁, ψ s ∈ Icc t₂ t₃) ∧
      (∀ s ∈ Ioo s₁ s₂, ψ s ∈ Ioo t₁ t₂) ∧
      (∀ s ∈ Icc s₂ s₃, ψ s ∈ Icc (0:ℝ) t₁) ∧
      (∀ s ∈ Ioo s₃ (s₀ + 1), ψ s + 1 ∈ Ioo t₃ 1)) := by
  rcases hψsign with ⟨hmono, hper⟩ | ⟨hanti, hper⟩
  · exact Or.inl (otherHalf_thm14_pullback_arcs_mono hψc hmono hper ht₁0 ht₁₂ ht₂₃ ht₃1)
  · let ψ' : ℝ → ℝ := fun s => t₃ - ψ s
    have hψ'c : Continuous ψ' := continuous_const.sub hψc
    have hψ'm : Monotone ψ' := fun a b hab => by dsimp [ψ']; linarith [hanti hab]
    have hψ'p : ∀ s : ℝ, ψ' (s + 1) = ψ' s + 1 := fun s => by dsimp [ψ']; rw [hper s]; ring
    obtain ⟨s₀, s₁, s₂, s₃, hs₀₁, hs₁₂, hs₂₃, hs₃₄, h1, h2, h3, h4⟩ :=
      otherHalf_thm14_pullback_arcs_mono hψ'c hψ'm hψ'p
        (by linarith : 0 < t₃ - t₂) (by linarith : t₃ - t₂ < t₃ - t₁)
        (by linarith : t₃ - t₁ < t₃) ht₃1
    refine Or.inr ⟨s₀, s₁, s₂, s₃, hs₀₁, hs₁₂, hs₂₃, hs₃₄,
      fun s hs => ⟨by linarith [(h1 s hs).2], by linarith [(h1 s hs).1]⟩,
      fun s hs => ⟨by linarith [(h2 s hs).2], by linarith [(h2 s hs).1]⟩,
      fun s hs => ⟨by linarith [(h3 s hs).2], by linarith [(h3 s hs).1]⟩,
      fun s hs => ⟨by linarith [(h4 s hs).2], by linarith [(h4 s hs).1]⟩⟩

/-! ### 4. Constant & tilted-slab arithmetic helpers -/

theorem otherHalf_thm14_Cs_gt_five : (5 : ℝ) < otherHalfCs := by
  unfold otherHalfCs
  have hC := universalStableCurvatureConstant_ge_one
  linarith

theorem otherHalf_thm14_HMax_lt {ρstar : ℝ} (hρ_pos : 0 < ρstar) :
    otherHalfLemmaBHMax ρstar < ρstar / 1000 := by
  have h1 : otherHalfLemmaBHMax ρstar =
      ρstar / (80 * otherHalfSmoothTransBound) / universalStableCurvatureConstant *
        ((1 / 1600 : ℝ) / 163577856) / 10000 := rfl
  have hM1 : 1 ≤ otherHalfSmoothTransBound := otherHalfSmoothTransBound_ge_one
  have hC1 : 1 ≤ universalStableCurvatureConstant := universalStableCurvatureConstant_ge_one
  have hdiv1 : ρstar / (80 * otherHalfSmoothTransBound) ≤ ρstar / 80 :=
    div_le_div_of_nonneg_left hρ_pos.le (by positivity) (by linarith)
  have hdiv2 : ρstar / (80 * otherHalfSmoothTransBound) / universalStableCurvatureConstant ≤ ρstar / 80 :=
    (div_le_self (by positivity) hC1).trans hdiv1
  rw [h1]; linarith

/-- Tilted-slab vertical & extrinsic-ball bounds on `V` relative to `y₁` with `‖X y₁‖ < ρ*/4`. -/
theorem otherHalf_thm14_slab_vert_and_KD
    {M : Type*} {Y : M → Fin 3 → ℝ} {V : Set M}
    {V_s c_s : SurfaceEuclideanSpace} {H_slab ρstar R_D : ℝ}
    (hρ_pos : 0 < ρstar) (hRD_lo : 7 * ρstar / 4 < R_D)
    (hH_le : H_slab ≤ otherHalfLemmaBHMax ρstar / 2)
    (hV_tilt : ‖verticalUnit - V_s‖ ≤ otherHalfLemmaBTiltMax)
    (hV_slab : ∀ q ∈ V, |⟪V_s, coordinateToEuclidean (Y q) - c_s⟫| ≤ H_slab)
    {y₁ : M} (hy₁_V : y₁ ∈ V) (hy₁_norm : ‖coordinateToEuclidean (Y y₁)‖ < ρstar / 4) :
    (∀ q ∈ V, ‖coordinateToEuclidean (Y q)‖ ≤ 2 * ρstar →
      |(coordinateToEuclidean (Y q)) 2| < ρstar / 2) ∧
    (∀ q ∈ V, ‖spatialGraphProjection 0 1 (Y q)‖ ≤ 5 * ρstar / 4 →
      ‖coordinateToEuclidean (Y q)‖ ≤ R_D - ρstar / 16) := by
  have hH_tiny := otherHalf_thm14_HMax_lt hρ_pos
  have hy1_2 : |(coordinateToEuclidean (Y y₁)) 2| ≤ ‖coordinateToEuclidean (Y y₁)‖ := by
    have hsq : ((coordinateToEuclidean (Y y₁)) 2) ^ 2 ≤ ‖coordinateToEuclidean (Y y₁)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      nlinarith only
    exact abs_le.mpr ⟨by nlinarith only [hsq, norm_nonneg (coordinateToEuclidean (Y y₁))],
      by nlinarith only [hsq, norm_nonneg (coordinateToEuclidean (Y y₁))]⟩
  have htilt : otherHalfLemmaBTiltMax = 1 / 480000 := rfl
  have hvert : ∀ q ∈ V, ‖coordinateToEuclidean (Y q)‖ ≤ 2 * ρstar →
      |(coordinateToEuclidean (Y q)) 2| < ρstar / 2 := fun q hqV hqnorm => by
    have hdiff := otherHalf_slab_vertical_bound_from_ref (hV_slab q hqV) (hV_slab y₁ hy₁_V) hV_tilt
    rw [htilt] at hdiff
    have habs : |(coordinateToEuclidean (Y q)) 2| ≤
        |(coordinateToEuclidean (Y y₁)) 2| +
        |(coordinateToEuclidean (Y q)) 2 - (coordinateToEuclidean (Y y₁)) 2| := by
      have := abs_add_le ((coordinateToEuclidean (Y y₁)) 2)
        ((coordinateToEuclidean (Y q)) 2 - (coordinateToEuclidean (Y y₁)) 2)
      rwa [add_sub_cancel] at this
    linarith only [hdiff, hy1_2, hy₁_norm, habs, hH_le, hH_tiny, hqnorm, hρ_pos]
  refine ⟨hvert, fun q hqV hproj => ?_⟩
  have hdiff := otherHalf_slab_vertical_bound_from_ref (hV_slab q hqV) (hV_slab y₁ hy₁_V) hV_tilt
  rw [htilt] at hdiff
  have hsq_id : ‖coordinateToEuclidean (Y q)‖ ^ 2 =
      ‖spatialGraphProjection 0 1 (Y q)‖ ^ 2 + ((coordinateToEuclidean (Y q)) 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Complex.sq_norm, Complex.normSq_apply]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change (Y q 0) ^ 2 + (Y q 1) ^ 2 + (Y q 2) ^ 2 = Y q 0 * Y q 0 + Y q 1 * Y q 1 + (Y q 2) ^ 2
    ring
  have htri_X : ‖coordinateToEuclidean (Y q)‖ ≤
      ‖spatialGraphProjection 0 1 (Y q)‖ + |(coordinateToEuclidean (Y q)) 2| := by
    have hle : ‖coordinateToEuclidean (Y q)‖ ^ 2 ≤
        (‖spatialGraphProjection 0 1 (Y q)‖ + |(coordinateToEuclidean (Y q)) 2|) ^ 2 := by
      rw [hsq_id, add_sq, sq_abs]
      nlinarith only [norm_nonneg (spatialGraphProjection 0 1 (Y q)), abs_nonneg ((coordinateToEuclidean (Y q)) 2)]
    nlinarith only [hle, norm_nonneg (coordinateToEuclidean (Y q)),
      norm_nonneg (spatialGraphProjection 0 1 (Y q)), abs_nonneg ((coordinateToEuclidean (Y q)) 2)]
  have habs2 : |(coordinateToEuclidean (Y q)) 2| ≤
      |(coordinateToEuclidean (Y y₁)) 2| +
      |(coordinateToEuclidean (Y q)) 2 - (coordinateToEuclidean (Y y₁)) 2| := by
    have := abs_add_le ((coordinateToEuclidean (Y y₁)) 2)
      ((coordinateToEuclidean (Y q)) 2 - (coordinateToEuclidean (Y y₁)) 2)
    rwa [add_sub_cancel] at this
  have hXq_le2 : ‖coordinateToEuclidean (Y q)‖ ≤ 2 * ρstar := by
    linarith only [hdiff, hy1_2, htri_X, hproj, habs2, hH_tiny, hH_le, hy₁_norm, hρ_pos]
  have hq2_lt : |(coordinateToEuclidean (Y q)) 2| < ρstar / 2 := hvert q hqV hXq_le2
  have hsq : ‖coordinateToEuclidean (Y q)‖ ^ 2 ≤ (5 * ρstar / 4) ^ 2 + (ρstar / 2) ^ 2 := by
    rw [hsq_id]
    nlinarith only [hproj, norm_nonneg (spatialGraphProjection 0 1 (Y q)),
      (abs_lt.mp hq2_lt).1, (abs_lt.mp hq2_lt).2]
  have hRsub : 27 * ρstar / 16 < R_D - ρstar / 16 := by linarith only [hRD_lo]
  nlinarith only [hsq, hRsub, hρ_pos, norm_nonneg (coordinateToEuclidean (Y q))]

/-! ### 5. Steps 4–7: 4-region smooth loop + F6 push-off Morrey disk + Lemma B contradiction -/

/-- Steps 4–7 of Theorem 1.4: given the 4 open regions `W₁, W₂, U_in, U_out` in `ball 0 1`
associated with a Green conformal disk chart `(W, F, Ψ, N)` inside `V ∩ X⁻¹(ball 0 R_D)` and
uniform push-offs into distinct sub-bands `k₁ ≠ k₂`, derives `False` from `otherHalf_lemmaB`! -/
theorem otherHalf_thm14_pushoff_lemmaB_contra
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {V : Set M} {W : TopologicalSpace.Opens M} (F : W ≃ₜ ball (0:ℂ) 1)
    {Ψ : ℂ → Fin 3 → ℝ} {N : ℂ → 𝔼}
    (hW_subV : (W : Set M) ⊆ V)
    {R_Ω : ℝ} (hRΩ_pos : 0 < R_Ω)
    (hRΩ_trans : ∀ q : M, dist (coordinateToEuclidean (Y q)) 0 = R_Ω → ∃ p : M,
      q ∈ (chartAt ℂ p).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) (chartAt ℂ p q) v),
          (0:𝔼) - coordinateToEuclidean (Y q)⟫ ≠ 0)
    (hW_ballRΩ : ∀ q ∈ (W : Set M), coordinateToEuclidean (Y q) ∈ ball (0:𝔼) R_Ω)
    (hΨsm : ContDiffOn ℝ ∞ Ψ (ball (0:ℂ) 1))
    (hNsm : ContDiffOn ℝ ∞ N (ball (0:ℂ) 1))
    (hΨinj : InjOn Ψ (ball (0:ℂ) 1))
    (hΨprop : ∀ w (hw : w ∈ ball (0:ℂ) 1),
      Ψ w = Y (F.symm ⟨w, hw⟩).1 ∧
      Injective (fderiv ℝ Ψ w) ∧
      ‖N w‖ = 1 ∧
      (∀ v : ℂ, ⟪N w, coordinateToEuclidean (fderiv ℝ Ψ w v)⟫ = 0) ∧
      TubeUnitNormalAt Y (F.symm ⟨w, hw⟩).1 (N w))
    (sign : ℝ) (hsign : sign = 1 ∨ sign = -1)
    {m : ℕ} {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ} {g : Fin m → ℝ × ℝ → ℝ}
    (hS : OtherHalfOrderedSheets r_in r_out φ_a φ_b u g)
    (hU_in_V : ∀ x ∈ Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi),
      ∃ q ∈ V, Y q = otherHalfBandMap (x.1, x.2, u x))
    (hG_in_V : ∀ l : Fin m, ∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b,
      ∃ q ∈ V, Y q = otherHalfBandMap (x.1, x.2, g l x))
    {k₁ k₂ : Fin (m + 1)} (hk_ne : k₁ ≠ k₂)
    {ρstar φ₁ : ℝ} (hρ_pos : 0 < ρstar)
    (hr_in : r_in ≤ ρstar / 4) (hr_out : 3 * ρstar / 2 ≤ r_out)
    (hφ₁_in : φ_a + 4 * Real.pi ≤ φ₁ ∧ φ₁ ≤ φ_b - 4 * Real.pi)
    {W₁ W₂ U_in U_out : Set ℂ}
    (hW₁_open : IsOpen W₁) (hW₂_open : IsOpen W₂)
    (hUin_open : IsOpen U_in) (hUout_open : IsOpen U_out)
    (hW₁_conn : IsPreconnected W₁) (hW₂_conn : IsPreconnected W₂)
    (hW_disj : Disjoint (closure W₁) (closure W₂))
    (hU_disj : Disjoint (closure U_in) (closure U_out))
    (hW₁_ball : closure W₁ ⊆ ball (0:ℂ) 1) (hW₂_ball : closure W₂ ⊆ ball (0:ℂ) 1)
    (hUin_spec : ∀ w ∈ U_in, w ∈ ball (0:ℂ) 1 ∧ ‖spatialGraphProjection 0 1 (Ψ w)‖ < 11 * ρstar / 16)
    (hUout_spec : ∀ w ∈ U_out, w ∈ ball (0:ℂ) 1 ∧ 19 * ρstar / 16 < ‖spatialGraphProjection 0 1 (Ψ w)‖)
    {s₁ s₂ : ℝ} (hs₁_pos : 0 < s₁) (hs₂_pos : 0 < s₂)
    (hpush₁ : ∀ w ∈ closure W₁, ∀ s ∈ Ioo (0:ℝ) s₁,
      coordinateToEuclidean (Ψ w) + s • (sign • N w) ∈
        otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k₁ ρstar φ₁)
    (hpush₂ : ∀ w ∈ closure W₂, ∀ s ∈ Ioo (0:ℝ) s₂,
      coordinateToEuclidean (Ψ w) + s • (sign • N w) ∈
        otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k₂ ρstar φ₁)
    {b₁ b₂ a₁ a₂ : ℂ}
    (hb₁_mem : b₁ ∈ W₁ ∩ U_in) (hb₂_mem : b₂ ∈ W₂ ∩ U_in)
    (hconn_in : b₂ ∈ connectedComponentIn U_in b₁)
    (ha₁_mem : a₁ ∈ W₁ ∩ U_out) (ha₂_mem : a₂ ∈ W₂ ∩ U_out)
    (hconn_out : a₁ ∈ connectedComponentIn U_out a₂)
    {V_s c_s : SurfaceEuclideanSpace} {H_slab : ℝ}
    (hH_pos : 0 < H_slab) (hH_le : H_slab ≤ otherHalfLemmaBHMax ρstar / 2)
    (hV_unit : ‖V_s‖ = 1) (hV_tilt : ‖verticalUnit - V_s‖ ≤ otherHalfLemmaBTiltMax)
    (hV_slab : ∀ q ∈ V, |⟪V_s, coordinateToEuclidean (Y q) - c_s⟫| ≤ H_slab) :
    False := by
  let X : M → 𝔼 := coordinateToEuclidean ∘ Y
  have hXclosed : IsClosed (range X) :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph.isClosedEmbedding.comp embedded).isClosed_range
  -- Step 4: Smooth `C^∞` embedded 4-region loop `γ` and push-off data `(φ, n)`!
  obtain ⟨γ, t₁, t₂, t₃, ht₁0, ht₁₂, ht₂₃, ht₃1, hγ_sm, hγ_per, hγ_inj, hγ_imm,
      hγ_W1, hγ_Uin, hγ_W2, hγ_Uout, hγ_all⟩ :=
    otherHalf_four_region_smooth_loop hW₁_open hW₂_open hUin_open hUout_open
      hW₁_conn hW₂_conn hW_disj hU_disj hb₁_mem hb₂_mem hconn_in ha₁_mem ha₂_mem hconn_out
  have hγ_ball : ∀ t : ℝ, γ t ∈ ball (0:ℂ) 1 := fun t => by
    rcases hγ_all t with ((h | h) | h) | h
    · exact hW₁_ball (subset_closure h)
    · exact (hUin_spec _ h).1
    · exact hW₂_ball (subset_closure h)
    · exact (hUout_spec _ h).1
  obtain ⟨φ, n, hφsm, hnsm, hsurfW, hφ_exp, hn_exp, hφ_inj, hφ_imm⟩ :=
    otherHalf_smooth_disk_from_embedded_loop F hΨsm hNsm hΨinj hΨprop
      hγ_sm hγ_per hγ_ball hγ_inj hγ_imm sign hsign
  -- Choose the open ambient component `Ω ⊆ ball 0 R_Ω \ range X` on the `n 0` side of `φ 0`!
  obtain ⟨m₀, hm₀W, hφ0_eq, hn0_unit⟩ := hsurfW 0 (mem_closedBall_self zero_le_one)
  have hm₀_ballRΩ : X m₀ ∈ ball (0:𝔼) R_Ω := hW_ballRΩ m₀ hm₀W
  obtain ⟨W_loc, hWloc_nhd, -, δ_loc, hδloc_pos, hpush_loc⟩ :=
    tube_pushoff_local embedded (regular m₀) (mem_chart_source ℂ m₀)
  have hpm_m0 := tubeUnitNormalAt_eq (regular m₀) (mem_chart_source ℂ m₀) hn0_unit
  let s_side : ℝ := min δ_loc (R_Ω - ‖X m₀‖)
  have hs_side_pos : 0 < s_side := lt_min hδloc_pos (sub_pos.mpr (mem_ball_zero_iff.mp hm₀_ballRΩ))
  have hseg_avoid : ∀ s ∈ Ioo (0:ℝ) s_side, φ 0 + s • n 0 ∈ ball (0:𝔼) R_Ω \ range X := by
    intro s hs
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, hφ0_eq]
      change ‖X m₀ + s • n 0‖ < R_Ω
      have hn1 : ‖n 0‖ = 1 := hn0_unit.1
      have htri := norm_add_le (X m₀) (s • n 0)
      rw [norm_smul, Real.norm_of_nonneg hs.1.le, hn1, mul_one] at htri
      linarith [hs.2.trans_le (min_le_right _ _)]
    · rintro ⟨m', hm'⟩
      have hs_lt : |s| < δ_loc := by rw [abs_of_pos hs.1]; exact hs.2.trans_le (min_le_left _ _)
      rcases hpm_m0 with h | h
      · have hinf := (hpush_loc m₀ (mem_of_mem_nhds hWloc_nhd) s hs_lt).1
        rw [← h, ← hφ0_eq, ← hm'] at hinf
        have h0 : infDist (X m') (range X) = 0 := Metric.infDist_zero_of_mem ⟨m', rfl⟩
        change infDist (X m') (range X) = |s| at hinf
        rw [h0, abs_of_pos hs.1] at hinf; linarith [hs.1]
      · have hinf := (hpush_loc m₀ (mem_of_mem_nhds hWloc_nhd) (-s) (by rwa [abs_neg])).1
        have hrew : coordinateToEuclidean (Y m₀) + (-s) • euclideanUnitChartNormal (Y ∘ (chartAt ℂ m₀).symm) ((chartAt ℂ m₀) m₀) =
            φ 0 + s • n 0 := by rw [hφ0_eq, h, smul_neg, neg_smul]
        rw [hrew, ← hm'] at hinf
        have h0 : infDist (X m') (range X) = 0 := Metric.infDist_zero_of_mem ⟨m', rfl⟩
        change infDist (X m') (range X) = |(-s)| at hinf
        rw [h0, abs_neg, abs_of_pos hs.1] at hinf; linarith [hs.1]
  let Ω : Set 𝔼 := connectedComponentIn (ball (0:𝔼) R_Ω \ range X) (φ 0 + (s_side / 2) • n 0)
  have hΩ_open : IsOpen Ω := (isOpen_ball.sdiff hXclosed).connectedComponentIn
  have hΩ_sub : Ω ⊆ ball (0:𝔼) R_Ω \ range X := connectedComponentIn_subset _ _
  have hΩ_clopen : IsOpen ((ball (0:𝔼) R_Ω \ range X) \ Ω) := by
    rw [isOpen_iff_mem_nhds]
    intro x ⟨hxU, hxnot⟩
    have hcx_open : IsOpen (connectedComponentIn (ball (0:𝔼) R_Ω \ range X) x) :=
      (isOpen_ball.sdiff hXclosed).connectedComponentIn
    refine Filter.mem_of_superset (hcx_open.mem_nhds (mem_connectedComponentIn hxU)) fun z hz =>
      ⟨connectedComponentIn_subset _ _ hz, fun hzΩ => ?_⟩
    have h1 : connectedComponentIn (ball (0:𝔼) R_Ω \ range X) x =
        connectedComponentIn (ball (0:𝔼) R_Ω \ range X) z := connectedComponentIn_eq hz
    have h2 : Ω = connectedComponentIn (ball (0:𝔼) R_Ω \ range X) z := connectedComponentIn_eq hzΩ
    exact hxnot ((h1.trans h2.symm) ▸ mem_connectedComponentIn hxU)
  have hside : ∀ᶠ s in 𝓝[>] (0:ℝ), φ 0 + s • n 0 ∈ Ω := by
    refine Filter.mem_of_superset (Ioo_mem_nhdsGT hs_side_pos) fun s hs => ?_
    have hseg_conn : IsPreconnected ((fun t : ℝ => φ 0 + t • n 0) '' Ioo 0 s_side) :=
      isPreconnected_Ioo.image _ (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    exact hseg_conn.subset_connectedComponentIn
      ⟨s_side / 2, ⟨half_pos hs_side_pos, half_lt_self hs_side_pos⟩, rfl⟩
      (by rintro _ ⟨t, ht, rfl⟩; exact hseg_avoid t ht) ⟨s, hs, rfl⟩
  -- Step 5: Unconditional `T_I` F6 push-off Morrey disk (`tube_pushoff_stable_disk_immersed`)!
  obtain ⟨ℓ₀, hℓ₀_pos, hDisk⟩ := tube_pushoff_stable_disk_immersed embedded regular minimal
    hRΩ_pos hRΩ_trans hΩ_open hΩ_sub hΩ_clopen hφsm hnsm
    (fun z hz => let ⟨m, _, h1, h2⟩ := hsurfW z hz; ⟨m, h1, h2⟩)
    (fun z hz => let ⟨m, hmW, h1, _⟩ := hsurfW z hz; h1 ▸ hW_ballRΩ m hmW)
    hφ_inj hφ_imm hside
  let ℓ : ℝ := min (ℓ₀ / 2) (min (H_slab / 3) (min (ρstar / 96) (min (s₁ / 6) (s₂ / 6))))
  have hℓ_pos : 0 < ℓ := lt_min (half_pos hℓ₀_pos)
    (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have hℓ_lt : ℓ < ℓ₀ := (min_le_left _ _).trans_lt (half_lt_self hℓ₀_pos)
  have h3ℓ_H : 3 * ℓ ≤ H_slab := by
    have h : ℓ ≤ H_slab / 3 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have h3ℓ_rho : 3 * ℓ ≤ ρstar / 32 := by
    have h : ℓ ≤ ρstar / 96 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have h3ℓ_s1 : 3 * ℓ < s₁ := by
    have h : ℓ ≤ s₁ / 6 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have h3ℓ_s2 : 3 * ℓ < s₂ := by
    have h : ℓ ≤ s₂ / 6 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  obtain ⟨hBar, γU, hγU, hformula, -, -, -, -, -, q, Q, hq, hQ, coreQ, harmonicQ, inΩB, -, -, hReg⟩ :=
    hDisk ℓ hℓ_pos hℓ_lt
  have hγU_eq : ∀ t : ℝ, (γU (t : loopCircle) : 𝔼) =
      coordinateToEuclidean (Ψ (γ t)) + (3 * ℓ) • (sign • N (γ t)) := fun t => by
    rw [hformula t]
    have hcm : circleMap (0:ℂ) 1 (2 * Real.pi * t) = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * I) := by
      simp [circleMap]
    rw [hcm, hφ_exp, hn_exp]
    have hdiv : 2 * Real.pi * t / (2 * Real.pi) = t := by
      field_simp [(by positivity : (2 * Real.pi : ℝ) ≠ 0)]
    rw [hdiv]
  obtain ⟨σ, ⟨ψ, hψc, hψσ, hψsign⟩, htrace⟩ := hq.trace
  have hQ_trav : ∀ s : ℝ, (Q (complexCircleTraversal s) : 𝔼) =
      coordinateToEuclidean (Ψ (γ (ψ s))) + (3 * ℓ) • (sign • N (γ (ψ s))) := fun s => by
    have htr_eq : (complexCircleTraversal s : ℂ) = (diskBoundary (s : loopCircle) : ℂ) := by
      change circleMap (0:ℂ) 1 (2 * Real.pi * s) = _
      rw [diskBoundary_coe, circleMap, zero_add, Complex.ofReal_one, one_mul]
    have hQ_eq : (Q (complexCircleTraversal s) : 𝔼) = (q (diskBoundary (s : loopCircle)) : 𝔼) := by
      rw [htr_eq]
      exact congrArg Subtype.val (hQ.1 (diskBoundary (s : loopCircle)))
    have hq_eq : q (diskBoundary (s : loopCircle)) = γU (σ (s : loopCircle)) :=
      congrArg (fun F : freeLoop _ => F (s : loopCircle)) htrace
    rw [hQ_eq, hq_eq, ← hψσ s, hγU_eq (ψ s)]
  have hproj_pert : ∀ w ∈ ball (0:ℂ) 1,
      |‖otherHalfStep2Proj (coordinateToEuclidean (Ψ w) + (3 * ℓ) • (sign • N w))‖ -
        ‖spatialGraphProjection 0 1 (Ψ w)‖| ≤ 3 * ℓ := fun w hw => by
    have hN1 : ‖sign • N w‖ = 1 := by
      have hs1 : |sign| = 1 := by rcases hsign with rfl | rfl <;> norm_num
      rw [norm_smul, Real.norm_eq_abs, hs1, one_mul, (hΨprop w hw).2.2.1]
    have h1 : otherHalfStep2Proj (coordinateToEuclidean (Ψ w)) = spatialGraphProjection 0 1 (Ψ w) := by
      change spatialGraphProjection 0 1 (surfaceCartesianEquiv (coordinateToEuclidean (Ψ w))) = _
      rw [surfaceCartesian_toEuclidean]
    rw [map_add, h1]
    have hdiff := abs_norm_sub_norm_le (spatialGraphProjection 0 1 (Ψ w) + otherHalfStep2Proj ((3 * ℓ) • (sign • N w)))
      (spatialGraphProjection 0 1 (Ψ w))
    rw [add_sub_cancel_left] at hdiff
    exact hdiff.trans ((otherHalfStep2Proj_norm_le _).trans
      (by rw [norm_smul, Real.norm_of_nonneg (by positivity), hN1, mul_one]))
  -- Step 6: Boundary cover & X23 tilted-slab bound (`harmonic_closed_disk_slab_bound`)!
  have hγ_cover : ∀ θ : loopCircle,
      ‖otherHalfStep2Proj (γU θ : 𝔼)‖ < 3 * ρstar / 4 ∨
      9 * ρstar / 8 < ‖otherHalfStep2Proj (γU θ : 𝔼)‖ ∨
      (γU θ : 𝔼) ∈ otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k₁ ρstar φ₁ ∨
      (γU θ : 𝔼) ∈ otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k₂ ρstar φ₁ := by
    intro θ
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [hγU_eq t]
    have hpert := abs_le.mp (hproj_pert (γ t) (hγ_ball t))
    rcases hγ_all t with ((h | h) | h) | h
    · right; right; left
      exact hpush₁ (γ t) (subset_closure h) (3 * ℓ) ⟨by positivity, h3ℓ_s1⟩
    · left; linarith [(hUin_spec _ h).2, hpert.2, h3ℓ_rho]
    · right; right; right
      exact hpush₂ (γ t) (subset_closure h) (3 * ℓ) ⟨by positivity, h3ℓ_s2⟩
    · right; left; linarith [(hUout_spec _ h).2, hpert.1, h3ℓ_rho]
  have hSlabQ : ∀ z ∈ ball (0:ℂ) 1, |⟪V_s, (Q z : 𝔼) - c_s⟫| ≤ H_slab + 3 * ℓ := by
    have hQ_cont : ContinuousOn (fun z : ℂ => (Q z : 𝔼)) (closedBall (0:ℂ) 1) := by
      obtain ⟨_, O, _, subO, smoothQ⟩ := hQ
      exact ((contMDiff_subtype_val.comp_contMDiffOn smoothQ).continuousOn).mono subO
    have hbd : ∀ z ∈ sphere (0:ℂ) 1, |innerSL ℝ V_s (Q z : 𝔼) - ⟪V_s, c_s⟫| ≤ H_slab + 3 * ℓ := by
      intro z hz
      obtain ⟨θ, hθ⟩ := morrey_extension_boundary_mem_range hq hQ hz
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
      have hQeq : (Q z : 𝔼) = (γU (t : loopCircle) : 𝔼) := congrArg Subtype.val hθ.symm
      have h1 : innerSL ℝ V_s (Q z : 𝔼) - ⟪V_s, c_s⟫ = ⟪V_s, (Q z : 𝔼) - c_s⟫ := by
        change ⟪V_s, (Q z : 𝔼)⟫_ℝ - ⟪V_s, c_s⟫_ℝ = ⟪V_s, (Q z : 𝔼) - c_s⟫_ℝ
        rw [inner_sub_right]
      rw [h1, hQeq, hγU_eq t]
      have hΨ_V : coordinateToEuclidean (Ψ (γ t)) = X (F.symm ⟨γ t, hγ_ball t⟩).1 := by
        change coordinateToEuclidean (Ψ (γ t)) = coordinateToEuclidean (Y (F.symm ⟨γ t, hγ_ball t⟩).1)
        rw [(hΨprop (γ t) (hγ_ball t)).1]
      have hrew : coordinateToEuclidean (Ψ (γ t)) + (3 * ℓ) • (sign • N (γ t)) - c_s =
          (coordinateToEuclidean (Ψ (γ t)) - c_s) + (3 * ℓ) • (sign • N (γ t)) := by abel
      rw [hrew, inner_add_right, real_inner_smul_right]
      have hA : |⟪V_s, coordinateToEuclidean (Ψ (γ t)) - c_s⟫| ≤ H_slab := by
        rw [hΨ_V]; exact hV_slab _ (hW_subV (F.symm ⟨γ t, hγ_ball t⟩).2)
      have hN1 : ‖sign • N (γ t)‖ = 1 := by
        have hs1 : |sign| = 1 := by rcases hsign with rfl | rfl <;> norm_num
        rw [norm_smul, Real.norm_eq_abs, hs1, one_mul, (hΨprop (γ t) (hγ_ball t)).2.2.1]
      have hB : |3 * ℓ * ⟪V_s, sign • N (γ t)⟫| ≤ 3 * ℓ := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 3 * ℓ)]
        have hcs : |⟪V_s, sign • N (γ t)⟫| ≤ 1 := by
          have := abs_real_inner_le_norm V_s (sign • N (γ t)); rwa [hV_unit, hN1, mul_one] at this
        nlinarith only [hcs, hℓ_pos]
      exact (abs_add_le _ _).trans (add_le_add hA hB)
    have hall := harmonic_closed_disk_slab_bound zero_lt_one hQ_cont harmonicQ (innerSL ℝ V_s) hbd
    intro z hz
    have h1 := hall z (ball_subset_closedBall hz)
    change |⟪V_s, (Q z : 𝔼)⟫_ℝ - ⟪V_s, c_s⟫_ℝ| ≤ H_slab + 3 * ℓ at h1
    rwa [← inner_sub_right] at h1
  -- Step 7: Pull back the 4 arcs along the weak-monotone lift `ψ` and apply `otherHalf_lemmaB`!
  rcases otherHalf_thm14_pullback_arcs hψc hψsign ht₁0 ht₁₂ ht₂₃ ht₃1 with
      ⟨s₀, s₁, s₂, s₃, hs₀₁, hs₁₂, hs₂₃, hs₃₄, hA1, hIn, hA2, hOut⟩ |
      ⟨s₀, s₁, s₂, s₃, hs₀₁, hs₁₂, hs₂₃, hs₃₄, hA2, hIn, hA1, hOut⟩
  · exact otherHalf_lemmaB embedded.continuous
      (fun K hK => embedded.isProperMap.isCompact_preimage hK) regular minimal
      hBar.flat hγU hq hQ coreQ harmonicQ hReg hS
      (fun x hx => let ⟨q, _, hYq⟩ := hU_in_V x hx; ⟨q, hYq⟩)
      (fun l' x hx => let ⟨q, _, hYq⟩ := hG_in_V l' x hx; ⟨q, hYq⟩)
      (fun z hz q_m hEq => (hΩ_sub (inΩB z (ball_subset_closedBall hz)).1).2 ⟨q_m, hEq.symm⟩)
      hk_ne hρ_pos hr_in hr_out hφ₁_in hφ₁_in
      hγ_cover hs₀₁ hs₁₂ hs₂₃ hs₃₄
      (fun s hs => by
        rw [hQ_trav s]
        have hpert := abs_le.mp (hproj_pert (γ (ψ s)) (hγ_ball (ψ s)))
        have hin := hUin_spec _ (hγ_Uin (ψ s) ⟨(hIn s hs).1.le, (hIn s hs).2.le⟩)
        linarith only [hin.2, hpert.2, h3ℓ_rho, hρ_pos])
      (fun s hs => by
        rw [hQ_trav s]
        have hpert := abs_le.mp (hproj_pert (γ (ψ s)) (hγ_ball (ψ s)))
        have hout := hUout_spec _ (hγ_Uout (ψ s) ⟨(hOut s hs).1.le, (hOut s hs).2.le⟩)
        linarith only [hout.2, hpert.1, h3ℓ_rho, hρ_pos])
      (fun s hs => by
        rw [hQ_trav s]
        exact hpush₁ (γ (ψ s)) (subset_closure (hγ_W1 (ψ s) (hA1 s hs))) (3 * ℓ)
          ⟨by positivity, h3ℓ_s1⟩)
      (fun s hs => by
        rw [hQ_trav s]
        exact hpush₂ (γ (ψ s)) (subset_closure (hγ_W2 (ψ s) (hA2 s hs))) (3 * ℓ)
          ⟨by positivity, h3ℓ_s2⟩)
      (by positivity : 0 < H_slab + 3 * ℓ) (by linarith only [hH_le, h3ℓ_H]) hV_unit hV_tilt hSlabQ
  · have hγ_cover_swap : ∀ θ : loopCircle,
        ‖otherHalfStep2Proj (γU θ : 𝔼)‖ < 3 * ρstar / 4 ∨
        9 * ρstar / 8 < ‖otherHalfStep2Proj (γU θ : 𝔼)‖ ∨
        (γU θ : 𝔼) ∈ otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k₂ ρstar φ₁ ∨
        (γU θ : 𝔼) ∈ otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k₁ ρstar φ₁ := fun θ => by
      rcases hγ_cover θ with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))
    exact otherHalf_lemmaB embedded.continuous
      (fun K hK => embedded.isProperMap.isCompact_preimage hK) regular minimal
      hBar.flat hγU hq hQ coreQ harmonicQ hReg hS
      (fun x hx => let ⟨q, _, hYq⟩ := hU_in_V x hx; ⟨q, hYq⟩)
      (fun l' x hx => let ⟨q, _, hYq⟩ := hG_in_V l' x hx; ⟨q, hYq⟩)
      (fun z hz q_m hEq => (hΩ_sub (inΩB z (ball_subset_closedBall hz)).1).2 ⟨q_m, hEq.symm⟩)
      hk_ne.symm hρ_pos hr_in hr_out hφ₁_in hφ₁_in
      hγ_cover_swap hs₀₁ hs₁₂ hs₂₃ hs₃₄
      (fun s hs => by
        rw [hQ_trav s]
        have hpert := abs_le.mp (hproj_pert (γ (ψ s)) (hγ_ball (ψ s)))
        have hin := hUin_spec _ (hγ_Uin (ψ s) ⟨(hIn s hs).1.le, (hIn s hs).2.le⟩)
        linarith only [hin.2, hpert.2, h3ℓ_rho, hρ_pos])
      (fun s hs => by
        rw [hQ_trav s, ← hγ_per (ψ s)]
        have hpert := abs_le.mp (hproj_pert (γ (ψ s + 1)) (hγ_ball (ψ s + 1)))
        have hout := hUout_spec _ (hγ_Uout (ψ s + 1) ⟨(hOut s hs).1.le, (hOut s hs).2.le⟩)
        linarith only [hout.2, hpert.1, h3ℓ_rho, hρ_pos])
      (fun s hs => by
        rw [hQ_trav s]
        exact hpush₂ (γ (ψ s)) (subset_closure (hγ_W2 (ψ s) (hA2 s hs))) (3 * ℓ)
          ⟨by positivity, h3ℓ_s2⟩)
      (fun s hs => by
        rw [hQ_trav s]
        exact hpush₁ (γ (ψ s)) (subset_closure (hγ_W1 (ψ s) (hA1 s hs))) (3 * ℓ)
          ⟨by positivity, h3ℓ_s1⟩)
      (by positivity : 0 < H_slab + 3 * ℓ) (by linarith only [hH_le, h3ℓ_H]) hV_unit hV_tilt hSlabQ

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.otherHalf_thm14_sheet_sign_const
#print axioms TwoAxisHelicoid.otherHalf_thm14_normal_align
#print axioms TwoAxisHelicoid.otherHalf_thm14_pushoff_in_subwedge
#print axioms TwoAxisHelicoid.otherHalf_thm14_pullback_arcs
#print axioms TwoAxisHelicoid.otherHalf_thm14_slab_vert_and_KD
#print axioms TwoAxisHelicoid.otherHalf_thm14_pushoff_lemmaB_contra
