import TwoAxisHelicoid.TwoAxisBlowdownSubsequence
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Track A2-3b: Punctured Limit Graph & One-Sided Regularity at Nonzero Singular Points

Zero-`TraceData`, pure-axiom bridge combining:
- `OneSidedEmbeddedMinimalDiskEstimate` (Track A1, CM IV Theorem 0.2),
- `paper_singular_blowdown_large_multigraphs_anchored` &
  `dilated_surface_curvature_bound_of_two_ordered_graphs` (`TwoAxisSingularDiskPlane`),
- `blowdown_orthogonal_frame_ultrafilter_limit`, `blowdown_diagonalize_atTop`, &
  `almostFlatMultigraph_sublinear_sqrt_sep` (`TwoAxisBlowdownSubsequence`).

Main results:
1. `almostFlatMultigraph_flip_z` & `almostFlatMultigraph_positive_sep_or_flip`:
   every injective `AlmostFlatMultigraph` (`N ≥ 2`) has strictly signed consecutive-sheet
   separation, which can be made strictly positive by flipping the 3rd frame coordinate.
2. `almostFlatMultigraph_local_branch_lipschitz`:
   on any ball `ball z r` (`2 * r ≤ ‖z‖`) avoiding `0`, the smooth complex log branch
   `log_b w = log (w * exp (-i θ_z)) + i θ_z` yields a `C^∞`, `ε`-Lipschitz graph `g = u ∘ log_b`
   over `ball z r`.
3. `paper_singular_blowdown_punctured_limit_graph`:
   at EVERY nonzero blowdown singular point `x₀ ∈ S \ {0}`, produces a radius `r₀ > 0`, an
   orthogonal frame `T_lim`, and a continuous `ε`-Lipschitz function `u_lim : ℂ → ℝ` with
   `∀ w ∈ ball 0 r₀ \ {0}, |u_lim w| ≤ 4 * ‖w‖` such that EVERY punctured-disk point
   `y(w) := x₀ + coordinateToEuclidean (T_lim.symm ![w.re, w.im, u_lim w])` lies in the
   **regular** blowdown set `L \ S` (and is uniformly approached by TWO disjoint ordered
   smooth sheets of `a n • s`!).
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid.Paper
open TwoAxisHelicoid
open Complex Set Metric Filter Topology Function Matrix InnerProductSpace
open scoped ContDiff Manifold RealInnerProductSpace

/-! ### Part 1: Reflection Flip and Strict Sign of Consecutive-Sheet Separation -/

/-- Orthogonal reflection flipping the 3rd coordinate `![v 0, v 1, -v 2]`. -/
def flipZEquiv : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) where
  toFun := fun v => ![v 0, v 1, -v 2]
  invFun := fun v => ![v 0, v 1, -v 2]
  left_inv := fun v => by ext idx; fin_cases idx <;> simp
  right_inv := fun v => by ext idx; fin_cases idx <;> simp
  map_add' := fun x y => by ext idx; fin_cases idx <;> simp [add_comm]
  map_smul' := fun c x => by ext idx; fin_cases idx <;> simp
  continuous_toFun := by
    apply continuous_pi; intro idx; fin_cases idx
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact (continuous_apply 2).neg
  continuous_invFun := by
    apply continuous_pi; intro idx; fin_cases idx
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact (continuous_apply 2).neg

private lemma flipZEquiv_orth (a b : Fin 3 → ℝ) : flipZEquiv a ⬝ᵥ flipZEquiv b = a ⬝ᵥ b := by
  rw [dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
  dsimp [flipZEquiv]
  ring

/-- Negating the 3rd frame axis and the height function preserves `AlmostFlatMultigraph`. -/
theorem almostFlatMultigraph_flip_z {P : Type*} [TopologicalSpace P] {X : P → Fin 3 → ℝ}
    {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ : ℂ → P} {u : ℂ → ℝ}
    {ρ₁ ρ₂ α ε : ℝ} {N : ℕ}
    (mg : AlmostFlatMultigraph X κ T Ψ u ρ₁ ρ₂ α N ε) :
    AlmostFlatMultigraph X κ (T.trans flipZEquiv) Ψ (-u) ρ₁ ρ₂ α N ε where
  orthogonal := fun a b => by
    change flipZEquiv (T a) ⬝ᵥ flipZEquiv (T b) = a ⬝ᵥ b
    rw [flipZEquiv_orth, mg.orthogonal]
  continuous := mg.continuous
  graph := fun w hw => by
    change flipZEquiv (T (X (Ψ w))) = logarithmicGraph (-u) w
    rw [mg.graph w hw]
    ext idx; fin_cases idx <;> simp [flipZEquiv, logarithmicGraph]
  smooth := fun w hw => (mg.smooth w hw).neg
  minimal := fun w hw => by
    have heq : logarithmicGraph (-u) = flipZEquiv ∘ logarithmicGraph u := by
      funext z; ext idx; fin_cases idx <;> simp [flipZEquiv, logarithmicGraph]
    rw [heq]
    exact coordinate_minimal_linear_similarity flipZEquiv
      (fun a b => by rw [one_mul]; exact flipZEquiv_orth a b) (mg.minimal w hw)
  gradient := fun w hw => by
    have hneg : fderiv ℝ (-u) w = -fderiv ℝ u w := by
      have hd := (mg.smooth w hw).differentiableAt (by simp)
      exact hd.hasFDerivAt.neg.fderiv
    rw [hneg]
    simpa only [_root_.neg_apply, neg_sq] using mg.gradient w hw
  curvature := mg.curvature

/-- Every embedded `AlmostFlatMultigraph` (`N ≥ 2`) has strictly positive consecutive-sheet
separation after possibly flipping the 3rd frame axis. -/
theorem almostFlatMultigraph_positive_sep_or_flip {P : Type*} [TopologicalSpace P]
    {X : P → Fin 3 → ℝ} {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ : ℂ → P} {u : ℂ → ℝ} {ρ₁ ρ₂ α ε : ℝ} {N : ℕ}
    (hX_inj : Function.Injective X)
    (hΨ_inj : InjOn Ψ (almostFlatLogRegion ρ₁ ρ₂ α N))
    (hN : 2 ≤ N) (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ < ρ₂)
    (mg : AlmostFlatMultigraph X κ T Ψ u ρ₁ ρ₂ α N ε) :
    ∃ (T' : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (u' : ℂ → ℝ),
      AlmostFlatMultigraph X κ T' Ψ u' ρ₁ ρ₂ α N ε ∧
      (∀ w, |u' w| = |u w|) ∧
      ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α (N - 1), 0 < sublinearSepSeparation u' w := by
  let R := almostFlatLogRegion ρ₁ ρ₂ α (N - 1)
  have hsub_in : ∀ w ∈ R, w ∈ almostFlatLogRegion ρ₁ ρ₂ α N ∧
      w + logarithmicGraphStep ∈ almostFlatLogRegion ρ₁ ρ₂ α N := by
    intro w hw
    have hN_cast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
    refine ⟨⟨hw.1, hw.2.1, hw.2.2.1, lt_trans hw.2.2.2 (by nlinarith [Real.pi_pos, hN_cast])⟩,
      ⟨by simpa [logarithmicGraphStep] using hw.1,
       by simpa [logarithmicGraphStep] using hw.2.1,
       by simp [logarithmicGraphStep]; linarith [hw.2.2.1, Real.pi_pos],
       by simp [logarithmicGraphStep]; nlinarith [hw.2.2.2, Real.pi_pos, hN_cast]⟩⟩
  have hne_zero : ∀ w ∈ R, sublinearSepSeparation u w ≠ 0 := by
    intro w hw h0
    have hu_eq : u (w + logarithmicGraphStep) = u w := sub_eq_zero.mp h0
    have hexp_eq : Complex.exp (w + logarithmicGraphStep) = Complex.exp w := by
      rw [Complex.exp_add, logarithmicGraphStep, Complex.exp_two_pi_mul_I, mul_one]
    have hlg_eq : logarithmicGraph u (w + logarithmicGraphStep) = logarithmicGraph u w := by
      ext idx; fin_cases idx <;> simp [logarithmicGraph, hexp_eq, hu_eq]
    have hmem := hsub_in w hw
    have hT_eq : T (X (Ψ (w + logarithmicGraphStep))) = T (X (Ψ w)) := by
      rw [mg.graph _ hmem.2, mg.graph _ hmem.1, hlg_eq]
    have hΨ_eq : Ψ (w + logarithmicGraphStep) = Ψ w := hX_inj (T.injective hT_eq)
    have hw_eq := hΨ_inj hmem.2 hmem.1 hΨ_eq
    have hstep0 : logarithmicGraphStep = 0 := by
      have : w + logarithmicGraphStep = w + 0 := by simpa using hw_eq
      exact add_left_cancel this
    have him0 := congrArg Complex.im hstep0
    simp [logarithmicGraphStep] at him0
  have hR_convex : Convex ℝ R := by
    have heq : R = {z : ℂ | Real.log ρ₁ < z.re} ∩ ({z : ℂ | z.re < Real.log ρ₂} ∩
        ({z : ℂ | α < z.im} ∩ {z : ℂ | z.im < α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)})) := by
      ext z; rfl
    rw [heq]
    exact (convex_halfSpace_re_gt _).inter ((convex_halfSpace_re_lt _).inter
      ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)))
  have hcont : ContinuousOn (sublinearSepSeparation u) R := by
    intro w hw
    have h1 : ContinuousAt (fun z : ℂ => u (z + logarithmicGraphStep)) w :=
      (mg.smooth _ (hsub_in w hw).2).continuousAt.comp
        (f := fun z : ℂ => z + logarithmicGraphStep) (continuousAt_id.add continuousAt_const)
    have h2 := (mg.smooth _ (hsub_in w hw).1).continuousAt
    exact (h1.sub h2).continuousWithinAt
  have hR_nonempty : R.Nonempty := by
    refine ⟨((Real.log ρ₁ + Real.log ρ₂) / 2 : ℝ) + ((α + Real.pi) : ℂ) * I, ?_⟩
    have hlog_lt : Real.log ρ₁ < Real.log ρ₂ := Real.log_lt_log hρ₁ hρ₁₂
    have hN1 : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N - 1)
    refine ⟨by simp; linarith, by simp; linarith,
      by simp; linarith [Real.pi_pos], by simp; nlinarith [Real.pi_pos, hN1]⟩
  obtain ⟨w_ref, hw_ref⟩ := hR_nonempty
  rcases lt_or_gt_of_ne (hne_zero w_ref hw_ref) with hneg | hpos
  · refine ⟨T.trans flipZEquiv, -u, almostFlatMultigraph_flip_z mg, fun w => abs_neg (u w), ?_⟩
    intro w hw
    have hneg_w : sublinearSepSeparation u w < 0 := by
      by_contra hge
      push Not at hge
      have hpos_w : 0 < sublinearSepSeparation u w := lt_of_le_of_ne hge (hne_zero w hw).symm
      have h0mem : (0 : ℝ) ∈ Icc (sublinearSepSeparation u w_ref) (sublinearSepSeparation u w) :=
        ⟨hneg.le, hpos_w.le⟩
      obtain ⟨z, hzR, hz0⟩ := hR_convex.isPreconnected.intermediate_value hw_ref hw hcont h0mem
      exact hne_zero z hzR hz0
    show 0 < (-u) (w + logarithmicGraphStep) - (-u) w
    change 0 < -u (w + logarithmicGraphStep) - -u w
    change u (w + logarithmicGraphStep) - u w < 0 at hneg_w
    linarith
  · refine ⟨T, u, mg, fun _ => rfl, ?_⟩
    intro w hw
    by_contra hle
    push Not at hle
    have hneg_w : sublinearSepSeparation u w < 0 := lt_of_le_of_ne hle (hne_zero w hw)
    have h0mem : (0 : ℝ) ∈ Icc (sublinearSepSeparation u w) (sublinearSepSeparation u w_ref) :=
      ⟨hneg_w.le, hpos.le⟩
    obtain ⟨z, hzR, hz0⟩ := hR_convex.isPreconnected.intermediate_value hw hw_ref hcont h0mem
    exact hne_zero z hzR hz0

/-! ### Part 2: Smooth Local Branch-Log Sheet and Exact `ε`-Lipschitz Bound -/

/-- Branch-cut-free smooth complex logarithm centered at angle `θ_z` aligned with `z ≠ 0`:
`localBranchLog θ_z w := Complex.log (w * exp (-i θ_z)) + i θ_z`. -/
def localBranchLog (θ_z : ℝ) (w : ℂ) : ℂ :=
  Complex.log (w * Complex.exp (-((θ_z : ℂ) * I))) + (θ_z : ℂ) * I

private lemma localBranchLog_props {z : ℂ} (hz : z ≠ 0) {r θ_z : ℝ}
    (hr : 2 * r ≤ ‖z‖)
    (hθ : Complex.exp ((θ_z : ℂ) * I) = z / (‖z‖ : ℂ))
    {w : ℂ} (hw : w ∈ ball z r) :
    0 < (w * Complex.exp (-((θ_z : ℂ) * I))).re ∧
    w ≠ 0 ∧
    ‖z‖ / 2 < ‖w‖ ∧
    ‖w‖ < 3 * ‖z‖ / 2 ∧
    Complex.exp (localBranchLog θ_z w) = w ∧
    (localBranchLog θ_z w).re = Real.log ‖w‖ ∧
    |(localBranchLog θ_z w).im - θ_z| < Real.pi / 2 ∧
    ContDiffAt ℝ ∞ (localBranchLog θ_z) w ∧
    HasFDerivAt (localBranchLog θ_z) ((w⁻¹ : ℂ) • ContinuousLinearMap.id ℝ ℂ) w := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hdist : ‖w - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hnorm_exp : ‖Complex.exp (-((θ_z : ℂ) * I))‖ = 1 := by
    rw [show -((θ_z : ℂ) * I) = ((-θ_z : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (-θ_z)
  have hz_rot : z * Complex.exp (-((θ_z : ℂ) * I)) = (‖z‖ : ℂ) := by
    rw [Complex.exp_neg, hθ, inv_div, mul_div_cancel₀ _ hz]
  set ζ : ℂ := w * Complex.exp (-((θ_z : ℂ) * I))
  have hζ_dist : ‖ζ - (‖z‖ : ℂ)‖ < r := by
    rw [← hz_rot, ← sub_mul, norm_mul, hnorm_exp, mul_one]
    exact hdist
  have hζ_re : 0 < ζ.re := by
    have hre_diff : |ζ.re - ‖z‖| ≤ ‖ζ - (‖z‖ : ℂ)‖ := by
      simpa using Complex.abs_re_le_norm (ζ - (‖z‖ : ℂ))
    have h1 := (abs_le.mp hre_diff).1
    linarith
  have hw_lo : ‖z‖ / 2 < ‖w‖ := by
    have htri := norm_sub_norm_le z w
    rw [norm_sub_rev] at htri
    linarith
  have hw_hi : ‖w‖ < 3 * ‖z‖ / 2 := by
    have htri := norm_add_le (w - z) z
    simp only [sub_add_cancel] at htri
    linarith
  have hw_ne : w ≠ 0 := norm_pos_iff.mp (by linarith)
  have hζ_ne : ζ ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hζ_re; linarith
  have hexp_eq : Complex.exp (localBranchLog θ_z w) = w := by
    dsimp [localBranchLog]
    rw [Complex.exp_add, Complex.exp_log hζ_ne, mul_assoc, ← Complex.exp_add]
    simp
  have hre_eq : (localBranchLog θ_z w).re = Real.log ‖w‖ := by
    simp only [localBranchLog, add_re, Complex.log_re, mul_re, ofReal_re, ofReal_im,
      I_re, I_im, mul_zero, mul_one, sub_self, add_zero, norm_mul, hnorm_exp, mul_one]
  have him_lt : |(localBranchLog θ_z w).im - θ_z| < Real.pi / 2 := by
    have him : (localBranchLog θ_z w).im - θ_z = ζ.arg := by
      simp [localBranchLog, ζ, Complex.log_im]
    rw [him, abs_lt]
    have hcos_pos : 0 < Real.cos ζ.arg := by
      rw [Complex.cos_arg hζ_ne]
      exact div_pos hζ_re (norm_pos_iff.mpr hζ_ne)
    constructor
    · by_contra hle; push Not at hle
      have h1 : Real.cos (-ζ.arg) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Complex.neg_pi_lt_arg ζ, Real.pi_pos])
      rw [Real.cos_neg] at h1; linarith
    · by_contra hle; push Not at hle
      have h1 : Real.cos ζ.arg ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hle ((Complex.arg_le_pi ζ).trans (by linarith [Real.pi_pos]))
      linarith
  have hζ_slit : ζ ∈ Complex.slitPlane := Or.inl hζ_re
  have hmul_cd : ContDiffAt ℝ ∞ (fun u : ℂ => u * Complex.exp (-((θ_z : ℂ) * I))) w :=
    contDiffAt_id.mul contDiffAt_const
  have hlog_cd : ContDiffAt ℝ ∞ Complex.log ζ := by
    have hdiff : DifferentiableOn ℂ Complex.log Complex.slitPlane :=
      fun z hz => (Complex.hasDerivAt_log hz).differentiableAt.differentiableWithinAt
    exact ((hdiff.analyticOnNhd Complex.isOpen_slitPlane ζ hζ_slit).restrictScalars (𝕜 := ℝ)).contDiffAt
  have hcd : ContDiffAt ℝ ∞ (localBranchLog θ_z) w :=
    (hlog_cd.comp w hmul_cd).add contDiffAt_const
  have hderiv : HasDerivAt (localBranchLog θ_z) w⁻¹ w := by
    have h1 : HasDerivAt (fun u : ℂ => u * Complex.exp (-((θ_z : ℂ) * I)))
        (Complex.exp (-((θ_z : ℂ) * I))) w := by
      simpa using (hasDerivAt_id w).mul_const (Complex.exp (-((θ_z : ℂ) * I)))
    have h2 := (Complex.hasDerivAt_log hζ_slit).comp w h1
    have h3 : ζ⁻¹ * Complex.exp (-((θ_z : ℂ) * I)) = w⁻¹ := by
      dsimp [ζ]
      rw [mul_inv, mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _), mul_one]
    rw [h3] at h2
    exact h2.add_const _
  have hfd : HasFDerivAt (localBranchLog θ_z) ((w⁻¹ : ℂ) • ContinuousLinearMap.id ℝ ℂ) w := by
    have h1 := hderiv.hasFDerivAt.restrictScalars ℝ
    convert h1 using 1
    ext v
    simp [mul_comm]
  exact ⟨hζ_re, hw_ne, hw_lo, hw_hi, hexp_eq, hre_eq, him_lt, hcd, hfd⟩

/-- Exact `ε`-Lipschitz bound for a branch-log sheet `g = u ∘ localBranchLog θ_z` on a convex ball
`ball z r` (`2 * r ≤ ‖z‖`) inside an `AlmostFlatMultigraph`. -/
theorem almostFlatMultigraph_local_branch_lipschitz {P : Type*} [TopologicalSpace P]
    {X : P → Fin 3 → ℝ} {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ : ℂ → P} {u : ℂ → ℝ} {ρ₁ ρ₂ α ε : ℝ} {N : ℕ}
    (hε0 : 0 ≤ ε)
    (mg : AlmostFlatMultigraph X κ T Ψ u ρ₁ ρ₂ α N ε)
    {z : ℂ} (hz : z ≠ 0) {r θ_z : ℝ} (hr : 2 * r ≤ ‖z‖)
    (hθ : Complex.exp ((θ_z : ℂ) * I) = z / (‖z‖ : ℂ))
    (hmem : ∀ w ∈ ball z r, localBranchLog θ_z w ∈ almostFlatLogRegion ρ₁ ρ₂ α N) :
    (∀ w ∈ ball z r, ContDiffAt ℝ ∞ (u ∘ localBranchLog θ_z) w) ∧
    (∀ w ∈ ball z r, ‖fderiv ℝ (u ∘ localBranchLog θ_z) w‖ ≤ ε) ∧
    (∀ w₁ ∈ ball z r, ∀ w₂ ∈ ball z r,
      |(u ∘ localBranchLog θ_z) w₁ - (u ∘ localBranchLog θ_z) w₂| ≤ ε * dist w₁ w₂) := by
  have hcd : ∀ w ∈ ball z r, ContDiffAt ℝ ∞ (u ∘ localBranchLog θ_z) w := fun w hw =>
    (mg.smooth _ (hmem w hw)).comp w (localBranchLog_props hz hr hθ hw).2.2.2.2.2.2.2.1
  have hnorm : ∀ w ∈ ball z r, ‖fderiv ℝ (u ∘ localBranchLog θ_z) w‖ ≤ ε := by
    intro w hw
    obtain ⟨_, hw_ne, _, _, _, hre, _, _, hfd_log⟩ := localBranchLog_props hz hr hθ hw
    have hu_d := (mg.smooth _ (hmem w hw)).differentiableAt (by simp)
    have hfd_comp := hu_d.hasFDerivAt.comp w hfd_log
    rw [hfd_comp.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ hε0 (fun v => ?_)
    have hgrad := mg.gradient _ (hmem w hw)
    have hval : (fderiv ℝ u (localBranchLog θ_z w)) (((w⁻¹ : ℂ) • ContinuousLinearMap.id ℝ ℂ) v) =
        (w⁻¹ * v).re * fderiv ℝ u (localBranchLog θ_z w) 1 +
        (w⁻¹ * v).im * fderiv ℝ u (localBranchLog θ_z w) I := by
      have hdecomp : w⁻¹ * v = ((w⁻¹ * v).re : ℝ) • (1 : ℂ) + ((w⁻¹ * v).im : ℝ) • I := by
        apply Complex.ext <;> simp [Complex.real_smul]
      change (fderiv ℝ u (localBranchLog θ_z w)) (w⁻¹ * v) = _
      conv_lhs => rw [hdecomp]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [ContinuousLinearMap.comp_apply, hval, Real.norm_eq_abs]
    have hcs : ((w⁻¹ * v).re * fderiv ℝ u (localBranchLog θ_z w) 1 +
        (w⁻¹ * v).im * fderiv ℝ u (localBranchLog θ_z w) I) ^ 2 ≤
        ((w⁻¹ * v).re ^ 2 + (w⁻¹ * v).im ^ 2) *
          (fderiv ℝ u (localBranchLog θ_z w) 1 ^ 2 + fderiv ℝ u (localBranchLog θ_z w) I ^ 2) := by
      nlinarith [sq_nonneg ((w⁻¹ * v).re * fderiv ℝ u (localBranchLog θ_z w) I -
        (w⁻¹ * v).im * fderiv ℝ u (localBranchLog θ_z w) 1)]
    have hnorm_wv : (w⁻¹ * v).re ^ 2 + (w⁻¹ * v).im ^ 2 = ‖w‖⁻¹ ^ 2 * ‖v‖ ^ 2 := by
      have h1 : (w⁻¹ * v).re ^ 2 + (w⁻¹ * v).im ^ 2 = ‖w⁻¹ * v‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [h1, norm_mul, norm_inv, mul_pow]
    have hexp_2re : Real.exp (2 * (localBranchLog θ_z w).re) = ‖w‖ ^ 2 := by
      rw [hre, mul_comm, Real.exp_mul, Real.exp_log (norm_pos_iff.mpr hw_ne)]
      norm_cast
    have hsq_le : ((w⁻¹ * v).re * fderiv ℝ u (localBranchLog θ_z w) 1 +
        (w⁻¹ * v).im * fderiv ℝ u (localBranchLog θ_z w) I) ^ 2 ≤ (ε * ‖v‖) ^ 2 := by
      calc _ ≤ (‖w‖⁻¹ ^ 2 * ‖v‖ ^ 2) * (ε ^ 2 * ‖w‖ ^ 2) := by
              rw [hnorm_wv] at hcs
              rw [← hexp_2re]
              exact hcs.trans (mul_le_mul_of_nonneg_left hgrad (by positivity))
        _ = (ε * ‖v‖) ^ 2 := by
              have hw_p : ‖w‖ ≠ 0 := (norm_pos_iff.mpr hw_ne).ne'
              field_simp [hw_p]
    exact abs_le_of_sq_le_sq hsq_le (by positivity)
  have hlip : ∀ w₁ ∈ ball z r, ∀ w₂ ∈ ball z r,
      |(u ∘ localBranchLog θ_z) w₁ - (u ∘ localBranchLog θ_z) w₂| ≤ ε * dist w₁ w₂ := by
    intro w₁ hw₁ w₂ hw₂
    have hdiff : DifferentiableOn ℝ (u ∘ localBranchLog θ_z) (ball z r) :=
      fun w hw => ((hcd w hw).differentiableAt (by simp)).differentiableWithinAt
    have hmv := (convex_ball z r).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => (hcd w hw).differentiableAt (by simp)) hnorm hw₂ hw₁
    simpa [Real.norm_eq_abs, dist_eq_norm] using hmv
  exact ⟨hcd, hnorm, hlip⟩

/-! ### Part 3: Ultrafilter Uniform Convergence from Pointwise Convergence + Equicontinuity -/

/-- Pointwise ultrafilter convergence of uniformly `L`-Lipschitz functions on a ball implies
uniform convergence on every compact subset `K`. -/
private lemma ultrafilter_uniform_on_compact_of_lipschitz
    {l : Ultrafilter ℕ} {U K : Set ℂ} (hK_sub : K ⊆ U) (hK_comp : IsCompact K)
    {L : ℝ} (hL : 0 ≤ L)
    {f : ℕ → ℂ → ℝ} {g : ℂ → ℝ}
    (hf_lip : ∀ᶠ n in (l : Filter ℕ), ∀ w₁ ∈ U, ∀ w₂ ∈ U, |f n w₁ - f n w₂| ≤ L * dist w₁ w₂)
    (hg_lip : ∀ w₁ ∈ U, ∀ w₂ ∈ U, |g w₁ - g w₂| ≤ L * dist w₁ w₂)
    (hpt : ∀ w ∈ K, Tendsto (fun n => f n w) (l : Filter ℕ) (𝓝 (g w))) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in (l : Filter ℕ), ∀ w ∈ K, |f n w - g w| < δ := by
  intro δ hδ
  let ρ : ℝ := δ / (3 * (L + 1))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨F, hFK, hcov⟩ := hK_comp.elim_nhds_subcover (fun x : ℂ => ball x ρ)
    (fun x _ => ball_mem_nhds x hρ)
  -- Actually use `IsCompact.elim_nhds_subcover` via `Finset` directly:
  have hF_ev : ∀ᶠ n in (l : Filter ℕ), ∀ x ∈ F, |f n x - g x| < δ / 3 := by
    rw [Filter.eventually_all_finset]
    intro x hx
    have hlim := hpt x (hFK x hx)
    have hball := Metric.tendsto_nhds.mp hlim (δ / 3) (by positivity)
    exact hball.mono fun n hn => by simpa [Real.dist_eq] using hn
  filter_upwards [hf_lip, hF_ev] with n hlip_n hpt_n w hw
  have hw_mem := hcov hw
  simp only [Set.mem_iUnion, exists_prop] at hw_mem
  obtain ⟨x, hxF, hwx⟩ := hw_mem
  have hwx_dist : dist w x < ρ := Metric.mem_ball.mp hwx
  have h1 : |f n w - f n x| ≤ L * dist w x := hlip_n w (hK_sub hw) x (hK_sub (hFK x hxF))
  have h2 : |g x - g w| ≤ L * dist x w := hg_lip x (hK_sub (hFK x hxF)) w (hK_sub hw)
  rw [dist_comm] at h2
  have h3 : |f n x - g x| < δ / 3 := hpt_n x hxF
  have hLρ : L * dist w x < δ / 3 := by
    have hle : L * dist w x ≤ L * ρ := mul_le_mul_of_nonneg_left hwx_dist.le hL
    have hlt : L * ρ < (L + 1) * ρ := by nlinarith [hρ]
    have heq : (L + 1) * ρ = δ / 3 := by dsimp [ρ]; field_simp [(by linarith : L + 1 ≠ 0)]
    linarith
  have htri : |f n w - g w| ≤ |f n w - f n x| + |f n x - g x| + |g x - g w| := by
    have hA := abs_sub_le (f n w) (f n x) (g w)
    have hB := abs_sub_le (f n x) (g x) (g w)
    linarith
  linarith

/-! ### Part 4: Anchor Linear Height Bound on `AlmostFlatMultigraph` -/

/-- Simple radial + angular MVT bound: if `AlmostFlatMultigraph` has gradient `≤ ε` and an
anchor `w₀` with `exp w₀.re < η` and `|u w₀| < η`, then for every `w` in the middle sheet
`α + 2π m ≤ w.im ≤ α + 2π (m + 2)` with `exp w.re ≥ η`, `|u w| ≤ η + ε * (exp w.re + 2π N * exp w.re)`. -/
private lemma almostFlatMultigraph_anchored_height_bound {P : Type*} [TopologicalSpace P]
    {X : P → Fin 3 → ℝ} {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ : ℂ → P} {u : ℂ → ℝ} {ρ₁ ρ₂ α ε η : ℝ} {N : ℕ}
    (hε0 : 0 ≤ ε) (_hρ₁ : 0 < ρ₁)
    (mg : AlmostFlatMultigraph X κ T Ψ u ρ₁ ρ₂ α N ε)
    {w₀ w : ℂ}
    (hw₀ : w₀ ∈ almostFlatLogRegion ρ₁ ρ₂ α N)
    (hw : w ∈ almostFlatLogRegion ρ₁ ρ₂ α N)
    (_hη_r : Real.exp w₀.re < η) (hη_u : |u w₀| < η)
    (hre_le : w₀.re ≤ w.re) :
    |u w| ≤ η + ε * (Real.exp w.re + (2 * Real.pi * (N : ℝ)) * Real.exp w.re) := by
  -- Integrate vertically from `w₀` to `w₀.re + i w.im`, then horizontally to `w`.
  let w_mid : ℂ := ⟨w₀.re, w.im⟩
  have hseg_v : ∀ t ∈ Icc (0 : ℝ) 1,
      w₀ + ((t * (w.im - w₀.im) : ℝ) : ℂ) * I ∈ almostFlatLogRegion ρ₁ ρ₂ α N := by
    intro t ht
    have him : (w₀ + ((t * (w.im - w₀.im) : ℝ) : ℂ) * I).im =
        (1 - t) * w₀.im + t * w.im := by simp; ring
    have hre : (w₀ + ((t * (w.im - w₀.im) : ℝ) : ℂ) * I).re = w₀.re := by simp
    refine ⟨by rw [hre]; exact hw₀.1, by rw [hre]; exact hw₀.2.1, ?_, ?_⟩
    · rw [him]
      have h1 : α < min w₀.im w.im := lt_min hw₀.2.2.1 hw.2.2.1
      have h2 : min w₀.im w.im ≤ (1 - t) * w₀.im + t * w.im := by
        have ha := mul_le_mul_of_nonneg_left (min_le_left w₀.im w.im) (sub_nonneg.mpr ht.2)
        have hb := mul_le_mul_of_nonneg_left (min_le_right w₀.im w.im) ht.1
        linarith
      linarith
    · rw [him]
      have h1 : max w₀.im w.im < α + 2 * Real.pi * (N : ℝ) := max_lt hw₀.2.2.2 hw.2.2.2
      have h2 : (1 - t) * w₀.im + t * w.im ≤ max w₀.im w.im := by
        have ha := mul_le_mul_of_nonneg_left (le_max_left w₀.im w.im) (sub_nonneg.mpr ht.2)
        have hb := mul_le_mul_of_nonneg_left (le_max_right w₀.im w.im) ht.1
        linarith
      linarith
  have hseg_h : ∀ t ∈ Icc (0 : ℝ) 1,
      w_mid + ((t * (w.re - w₀.re) : ℝ) : ℂ) ∈ almostFlatLogRegion ρ₁ ρ₂ α N := by
    intro t ht
    have hre : (w_mid + ((t * (w.re - w₀.re) : ℝ) : ℂ)).re = (1 - t) * w₀.re + t * w.re := by
      simp [w_mid]; ring
    have him : (w_mid + ((t * (w.re - w₀.re) : ℝ) : ℂ)).im = w.im := by simp [w_mid]
    refine ⟨?_, ?_, by rw [him]; exact hw.2.2.1, by rw [him]; exact hw.2.2.2⟩
    · rw [hre]
      have h1 : Real.log ρ₁ < min w₀.re w.re := lt_min hw₀.1 hw.1
      have h2 : min w₀.re w.re ≤ (1 - t) * w₀.re + t * w.re := by
        have ha := mul_le_mul_of_nonneg_left (min_le_left w₀.re w.re) (sub_nonneg.mpr ht.2)
        have hb := mul_le_mul_of_nonneg_left (min_le_right w₀.re w.re) ht.1
        linarith
      linarith
    · rw [hre]
      have h1 : max w₀.re w.re < Real.log ρ₂ := max_lt hw₀.2.1 hw.2.1
      have h2 : (1 - t) * w₀.re + t * w.re ≤ max w₀.re w.re := by
        have ha := mul_le_mul_of_nonneg_left (le_max_left w₀.re w.re) (sub_nonneg.mpr ht.2)
        have hb := mul_le_mul_of_nonneg_left (le_max_right w₀.re w.re) ht.1
        linarith
      linarith
  -- Vertical leg bound: `|u w_mid - u w₀| ≤ ε * |w.im - w₀.im| * exp w₀.re`
  have hv_bd : |u w_mid - u w₀| ≤ ε * (2 * Real.pi * (N : ℝ)) * Real.exp w.re := by
    let φ : ℝ → ℝ := fun t => u (w₀ + ((t * (w.im - w₀.im) : ℝ) : ℂ) * I)
    have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt φ ((w.im - w₀.im) * fderiv ℝ u (w₀ + ((t * (w.im - w₀.im) : ℝ) : ℂ) * I) I) t := by
      intro t ht
      have hu_d := (mg.smooth _ (hseg_v t ht)).differentiableAt (by simp)
      have hline : HasDerivAt (fun s : ℝ => w₀ + ((s * (w.im - w₀.im) : ℝ) : ℂ) * I)
          (((w.im - w₀.im : ℝ) : ℂ) * I) t := by
        have h1 : HasDerivAt (fun s : ℝ => s * (w.im - w₀.im)) (w.im - w₀.im) t := by
          simpa using (hasDerivAt_id t).mul_const (w.im - w₀.im)
        have h2 := h1.ofReal_comp.mul_const I
        exact h2.const_add w₀
      have hcomp := hu_d.hasFDerivAt.comp_hasDerivAt t hline
      have hsmul : (fderiv ℝ u (w₀ + ((t * (w.im - w₀.im) : ℝ) : ℂ) * I))
          (((w.im - w₀.im : ℝ) : ℂ) * I) =
          (w.im - w₀.im) * fderiv ℝ u (w₀ + ((t * (w.im - w₀.im) : ℝ) : ℂ) * I) I := by
        rw [show ((w.im - w₀.im : ℝ) : ℂ) * I = (w.im - w₀.im) • I by simp [Complex.real_smul],
          map_smul, smul_eq_mul]
      rw [hsmul] at hcomp
      exact hcomp
    have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖deriv φ t‖ ≤ ε * (2 * Real.pi * (N : ℝ)) * Real.exp w.re := by
      intro t ht
      rw [(hφ_deriv t ht).deriv, Real.norm_eq_abs, abs_mul]
      have hgrad := mg.gradient _ (hseg_v t ht)
      have hre_t : (w₀ + ((t * (w.im - w₀.im) : ℝ) : ℂ) * I).re = w₀.re := by simp
      rw [hre_t] at hgrad
      have hdu : |fderiv ℝ u (w₀ + ((t * (w.im - w₀.im) : ℝ) : ℂ) * I) I| ≤ ε * Real.exp w₀.re := by
        apply abs_le_of_sq_le_sq _ (by positivity)
        have h1 : Real.exp (2 * w₀.re) = Real.exp w₀.re ^ 2 := by
          rw [two_mul, Real.exp_add, sq]
        rw [mul_pow, ← h1]
        nlinarith [hgrad, sq_nonneg (fderiv ℝ u (w₀ + ((t * (w.im - w₀.im) : ℝ) : ℂ) * I) 1)]
      have him_diff : |w.im - w₀.im| ≤ 2 * Real.pi * (N : ℝ) := by
        rw [abs_le]; constructor <;> linarith [hw₀.2.2.1, hw₀.2.2.2, hw.2.2.1, hw.2.2.2]
      have hexp_le : Real.exp w₀.re ≤ Real.exp w.re := Real.exp_le_exp.mpr hre_le
      calc |w.im - w₀.im| * |fderiv ℝ u (w₀ + ((t * (w.im - w₀.im) : ℝ) : ℂ) * I) I|
          ≤ (2 * Real.pi * (N : ℝ)) * (ε * Real.exp w₀.re) :=
            mul_le_mul him_diff hdu (abs_nonneg _) (by positivity)
        _ ≤ (2 * Real.pi * (N : ℝ)) * (ε * Real.exp w.re) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hε0) (by positivity)
        _ = ε * (2 * Real.pi * (N : ℝ)) * Real.exp w.re := by ring
    have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hφ_deriv t ht).differentiableAt) hbound
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hφ1 : φ 1 = u w_mid := by
      dsimp [φ, w_mid]; congr 1; apply Complex.ext <;> simp
    have hφ0 : φ 0 = u w₀ := by
      dsimp [φ]; congr 1; apply Complex.ext <;> simp
    simpa [hφ1, hφ0, Real.norm_eq_abs] using hmv
  -- Horizontal leg bound: `|u w - u w_mid| ≤ ε * exp w.re` (via `|d/dt (u (w_mid + t))| ≤ ε * exp t`)
  have hh_bd : |u w - u w_mid| ≤ ε * Real.exp w.re := by
    let ψ : ℝ → ℝ := fun s => u ⟨s, w.im⟩
    have hψ_deriv : ∀ s ∈ Icc w₀.re w.re,
        HasDerivAt ψ (fderiv ℝ u ⟨s, w.im⟩ 1) s := by
      intro s hs
      have hmem_s : (⟨s, w.im⟩ : ℂ) ∈ almostFlatLogRegion ρ₁ ρ₂ α N :=
        ⟨lt_of_lt_of_le hw₀.1 hs.1, lt_of_le_of_lt hs.2 hw.2.1, hw.2.2.1, hw.2.2.2⟩
      have hu_d := (mg.smooth _ hmem_s).differentiableAt (by simp)
      have hpt_eq : (s : ℂ) + (w.im : ℂ) * I = ⟨s, w.im⟩ := by apply Complex.ext <;> simp
      rw [← hpt_eq] at hu_d
      have hline : HasDerivAt (fun x : ℝ => (x : ℂ) + (w.im : ℂ) * I) 1 s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).add_const ((w.im : ℂ) * I)
      have hcomp := hu_d.hasFDerivAt.comp_hasDerivAt s hline
      have hfn : (fun x : ℝ => u ((x : ℂ) + (w.im : ℂ) * I)) = ψ := by
        funext x; dsimp [ψ]; congr 1; apply Complex.ext <;> simp
      change HasDerivAt (fun x : ℝ => u ((x : ℂ) + (w.im : ℂ) * I)) _ s at hcomp
      rw [hfn, hpt_eq] at hcomp
      exact hcomp
    have hbound : ∀ s ∈ Icc w₀.re w.re,
        |deriv ψ s| ≤ ε * Real.exp s := by
      intro s hs
      rw [(hψ_deriv s hs).deriv]
      have hmem_s : (⟨s, w.im⟩ : ℂ) ∈ almostFlatLogRegion ρ₁ ρ₂ α N :=
        ⟨lt_of_lt_of_le hw₀.1 hs.1, lt_of_le_of_lt hs.2 hw.2.1, hw.2.2.1, hw.2.2.2⟩
      have hgrad := mg.gradient _ hmem_s
      apply abs_le_of_sq_le_sq _ (by positivity)
      have h1 : Real.exp (2 * (⟨s, w.im⟩ : ℂ).re) = Real.exp s ^ 2 := by
        simp [two_mul, Real.exp_add, sq]
      rw [mul_pow, ← h1]
      nlinarith [hgrad, sq_nonneg (fderiv ℝ u ⟨s, w.im⟩ I)]
    -- Compare `ψ s - ε * exp s` (decreasing) and `ψ s + ε * exp s` (increasing)!
    have hhi : ψ w.re - ε * Real.exp w.re ≤ ψ w₀.re - ε * Real.exp w₀.re := by
      have hanti : AntitoneOn (fun s => ψ s - ε * Real.exp s) (Icc w₀.re w.re) :=
        antitoneOn_of_deriv_nonpos (convex_Icc w₀.re w.re)
          (fun s hs => ((hψ_deriv s hs).continuousAt.sub
            (continuousAt_const.mul Real.continuous_exp.continuousAt)).continuousWithinAt)
          (fun s hs => ((hψ_deriv s (Ioo_subset_Icc_self (by simpa [interior_Icc] using hs))).sub
            ((Real.hasDerivAt_exp s).const_mul ε)).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            have hs' : s ∈ Ioo w₀.re w.re := by simpa [interior_Icc] using hs
            have hd := ((hψ_deriv s (Ioo_subset_Icc_self hs')).sub
              ((Real.hasDerivAt_exp s).const_mul ε)).deriv
            change deriv (fun y => ψ y - ε * Real.exp y) s = _ at hd
            rw [hd]
            have hb := (abs_le.mp (hbound s (Ioo_subset_Icc_self hs'))).2
            rw [(hψ_deriv s (Ioo_subset_Icc_self hs')).deriv] at hb
            linarith)
      exact hanti (left_mem_Icc.mpr hre_le) (right_mem_Icc.mpr hre_le) hre_le
    have hlo : ψ w₀.re + ε * Real.exp w₀.re ≤ ψ w.re + ε * Real.exp w.re := by
      have hmono : MonotoneOn (fun s => ψ s + ε * Real.exp s) (Icc w₀.re w.re) :=
        monotoneOn_of_deriv_nonneg (convex_Icc w₀.re w.re)
          (fun s hs => ((hψ_deriv s hs).continuousAt.add
            (continuousAt_const.mul Real.continuous_exp.continuousAt)).continuousWithinAt)
          (fun s hs => ((hψ_deriv s (Ioo_subset_Icc_self (by simpa [interior_Icc] using hs))).add
            ((Real.hasDerivAt_exp s).const_mul ε)).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            have hs' : s ∈ Ioo w₀.re w.re := by simpa [interior_Icc] using hs
            have hd := ((hψ_deriv s (Ioo_subset_Icc_self hs')).add
              ((Real.hasDerivAt_exp s).const_mul ε)).deriv
            change deriv (fun y => ψ y + ε * Real.exp y) s = _ at hd
            rw [hd]
            have hb := (abs_le.mp (hbound s (Ioo_subset_Icc_self hs'))).1
            rw [(hψ_deriv s (Ioo_subset_Icc_self hs')).deriv] at hb
            linarith)
      exact hmono (left_mem_Icc.mpr hre_le) (right_mem_Icc.mpr hre_le) hre_le
    have hψ_w : ψ w.re = u w := rfl
    have hψ_mid : ψ w₀.re = u w_mid := rfl
    rw [hψ_w, hψ_mid] at hhi hlo
    rw [abs_le]
    have hnn : 0 ≤ ε * Real.exp w₀.re := by positivity
    constructor <;> linarith
  have htri : |u w| ≤ |u w - u w_mid| + |u w_mid - u w₀| + |u w₀| := by
    have h1 := abs_sub_le (u w) (u w_mid) 0
    have h2 := abs_sub_le (u w_mid) (u w₀) 0
    simp only [sub_zero] at h1 h2
    linarith
  linarith

/-! ### Part 5: Main Theorem — Punctured Limit Graph in `L \ S` at Every `x₀ ∈ S \ {0}` -/

private lemma orth_equiv_inv_opNorm_le (A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (hA : ∀ u v, A u ⬝ᵥ A v = u ⬝ᵥ v) :
    ‖A.symm.toContinuousLinearMap‖ ≤ 3 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun v => ?_)
  have hdot : A.symm v ⬝ᵥ A.symm v = v ⬝ᵥ v := by
    have := hA (A.symm v) (A.symm v)
    rw [A.apply_symm_apply] at this
    exact this.symm
  have hv_sq : v ⬝ᵥ v ≤ 3 * ‖v‖ ^ 2 := by
    simp only [dotProduct, Fin.sum_univ_three]
    have h0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0
    have h1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 1
    have h2 : |v 2| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 2
    nlinarith [sq_abs (v 0), sq_abs (v 1), sq_abs (v 2),
      pow_le_pow_left₀ (abs_nonneg _) h0 2, pow_le_pow_left₀ (abs_nonneg _) h1 2,
      pow_le_pow_left₀ (abs_nonneg _) h2 2]
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hi : (A.symm v i) ^ 2 ≤ A.symm v ⬝ᵥ A.symm v := by
    calc (A.symm v i) ^ 2 ≤ ∑ j : Fin 3, (A.symm v j) ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg (A.symm v j)) (Finset.mem_univ i)
      _ = A.symm v ⬝ᵥ A.symm v := by simp [dotProduct, sq]
  rw [Real.norm_eq_abs]
  apply abs_le_of_sq_le_sq _ (by positivity)
  change (A.symm v i) ^ 2 ≤ (3 * ‖v‖) ^ 2
  nlinarith [hi, hdot, hv_sq, sq_nonneg ‖v‖]

private lemma orth_equiv_inv_tendsto {l : Filter ℕ}
    {T_n : ℕ → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {T_lim : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    (hT_orth_all : ∀ n u v, T_n n u ⬝ᵥ T_n n v = u ⬝ᵥ v)
    (hT_lim_orth : ∀ u v, T_lim u ⬝ᵥ T_lim v = u ⬝ᵥ v)
    (hT_sub_norm : Tendsto (fun n => ‖(T_n n).toContinuousLinearMap - T_lim.toContinuousLinearMap‖)
      l (𝓝 0)) :
    Tendsto (fun n => ‖(T_n n).symm.toContinuousLinearMap - T_lim.symm.toContinuousLinearMap‖)
      l (𝓝 0) := by
  have hbd : ∀ n, ‖(T_n n).symm.toContinuousLinearMap - T_lim.symm.toContinuousLinearMap‖ ≤
      9 * ‖(T_n n).toContinuousLinearMap - T_lim.toContinuousLinearMap‖ := by
    intro n
    have hfac : (T_n n).symm.toContinuousLinearMap - T_lim.symm.toContinuousLinearMap =
        (T_n n).symm.toContinuousLinearMap.comp
          ((T_lim.toContinuousLinearMap - (T_n n).toContinuousLinearMap).comp
            T_lim.symm.toContinuousLinearMap) := by
      ext v
      simp
    rw [hfac]
    calc ‖(T_n n).symm.toContinuousLinearMap.comp
            ((T_lim.toContinuousLinearMap - (T_n n).toContinuousLinearMap).comp
              T_lim.symm.toContinuousLinearMap)‖
        ≤ ‖(T_n n).symm.toContinuousLinearMap‖ *
            ‖(T_lim.toContinuousLinearMap - (T_n n).toContinuousLinearMap).comp
              T_lim.symm.toContinuousLinearMap‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖(T_n n).symm.toContinuousLinearMap‖ *
            (‖T_lim.toContinuousLinearMap - (T_n n).toContinuousLinearMap‖ *
              ‖T_lim.symm.toContinuousLinearMap‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ 3 * (‖(T_n n).toContinuousLinearMap - T_lim.toContinuousLinearMap‖ * 3) := by
          rw [norm_sub_rev]
          have h1 := orth_equiv_inv_opNorm_le (T_n n) (hT_orth_all n)
          have h2 := orth_equiv_inv_opNorm_le T_lim hT_lim_orth
          exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) (by positivity) (by norm_num)
      _ = 9 * ‖(T_n n).toContinuousLinearMap - T_lim.toContinuousLinearMap‖ := by ring
  exact squeeze_zero (fun n => norm_nonneg _) hbd (by simpa using hT_sub_norm.const_mul 9)

set_option maxHeartbeats 1600000 in
/-- **Track A2-3b Strengthened Main Theorem**: exports not only the punctured limit graph
`u_lim` in `L \ S` around `x₀ ∈ S \ {0}`, but also the approximating orthogonal frames `T_n → T_lim`,
anchors `a n • X (p_n n) → x₀`, and local smooth strictly ordered two-sheet graphs
`(Φ₁ n, Φ₂ n, h₁ n, h₂ n)` converging uniformly to `u_lim` on `closedBall z (‖z‖ / 3)`. -/
theorem paper_uniform_punctured_singular_graph_with_sheets
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (s : PaperSurface)
    (a : ℕ → ℝ) (positive : ∀ n, 0 < a n) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3}
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ p : s.carrier,
      a n • coordinateToEuclidean (s.position p) ∉ V)
    : ∃ c : ℝ, 0<c ∧ ∀ {x₀ : E3}, x₀∈S → x₀≠0 →
    ∃ (r₀ : ℝ) (T_lim : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (u_lim : ℂ → ℝ)
      (T_n : ℕ → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (p_n : ℕ → s.carrier),
      0 < r₀ ∧ c*‖x₀‖≤r₀ ∧ r₀ ≤ ‖x₀‖ / 32 ∧
      (∀ u v, T_lim u ⬝ᵥ T_lim v = u ⬝ᵥ v) ∧
      (∀ n u v, T_n n u ⬝ᵥ T_n n v = u ⬝ᵥ v) ∧
      Tendsto (fun n => (T_n n).toContinuousLinearMap) (l : Filter ℕ) (𝓝 T_lim.toContinuousLinearMap) ∧
      Tendsto (fun n => a n • coordinateToEuclidean (s.position (p_n n))) (l : Filter ℕ) (𝓝 x₀) ∧
      (∀ w ∈ ball (0 : ℂ) r₀ \ {0}, |u_lim w| ≤ 4 * ‖w‖) ∧
      (∀ z ∈ ball (0 : ℂ) r₀ \ {0},
        (∀ w₁ ∈ ball z (‖z‖ / 3), ∀ w₂ ∈ ball z (‖z‖ / 3),
          |u_lim w₁ - u_lim w₂| ≤ (1 / 100 : ℝ) * dist w₁ w₂) ∧
        x₀ + coordinateToEuclidean (T_lim.symm ![z.re, z.im, u_lim z]) ∈ L \ S ∧
        ∃ (Φ₁ Φ₂ : ℕ → ℂ → s.carrier) (h₁ h₂ : ℕ → ℂ → ℝ),
          (∀ᶠ n in atTop,
            ContinuousOn (Φ₁ n) (ball z (‖z‖ / 3)) ∧
            ContinuousOn (Φ₂ n) (ball z (‖z‖ / 3)) ∧
            ∀ w ∈ ball z (‖z‖ / 3),
              ContDiffAt ℝ ∞ (h₁ n) w ∧ ContDiffAt ℝ ∞ (h₂ n) w ∧
              h₁ n w < h₂ n w ∧
              T_n n (a n • s.position (Φ₁ n w) - a n • s.position (p_n n)) = ![w.re, w.im, h₁ n w] ∧
              T_n n (a n • s.position (Φ₂ n w) - a n • s.position (p_n n)) = ![w.re, w.im, h₂ n w]) ∧
          (∀ δ : ℝ, 0 < δ → ∀ᶠ n in (l : Filter ℕ), ∀ w ∈ closedBall z (‖z‖ / 3),
            |h₁ n w - u_lim w| < δ ∧ |h₂ n w - u_lim w| < δ)) := by
  classical
  -- Step 1: Fix universal `ε_OS, B` from Track A1 + `N_sep, M_rad` from sublinear separation.
  obtain ⟨ε_OS, B, hε_OS_pos, hε_OS_le1, hB_pos, hcurv_two⟩ :=
    dilated_surface_curvature_bound_of_two_ordered_graphs cm s
  obtain ⟨N_sep, M_rad, hN_ge24, hM_rad_ge8, hsqrt_sep⟩ := almostFlatMultigraph_sublinear_sqrt_sep
  have hM_rad_pos : 0 < M_rad := by linarith
  let N_tot : ℕ := N_sep + 4
  let ε : ℝ := min (1 / 10000) (min (ε_OS / 512) (1 / (8 * (2 * Real.pi * (N_tot : ℝ) + 1))))
  have hε_pos : 0 < ε := by
    have : (0 : ℝ) < 2 * Real.pi * (N_tot : ℝ) + 1 := by positivity
    dsimp [ε]; positivity
  have hε_le_10000 : ε ≤ 1 / 10000 := min_le_left _ _
  have hε_le_100 : ε ≤ 1 / 100 := hε_le_10000.trans (by norm_num)
  have hε_le_half : ε ≤ 1 / 2 := hε_le_10000.trans (by norm_num)
  have hε_le_OS : ε ≤ ε_OS / 512 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_N : ε * (1 + 2 * Real.pi * (N_tot : ℝ)) ≤ 1 / 8 := by
    have h1 : ε ≤ 1 / (8 * (2 * Real.pi * (N_tot : ℝ) + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hpos : (0 : ℝ) < 2 * Real.pi * (N_tot : ℝ) + 1 := by positivity
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (2 * Real.pi * (N_tot : ℝ) + 1))).mp h1
    linarith
  -- Step 2: Obtain anchored `N_tot`-valued multigraphs at `x₀` and diagonalize `η_k = 1 / (k + 1)`.
  obtain ⟨κ,κp,anchored⟩ := paper_uniform_anchored_singular_multigraph_radius s a positive shrinks hε_pos (by omega : 0<N_tot)
  let c := min (κ/(4*M_rad)) (1/32:ℝ)
  have cp : 0<c := lt_min (by positivity) (by norm_num)
  refine ⟨c,cp,?_⟩
  intro x₀ hx₀_S hx₀_ne
  obtain ⟨L_mg,hL_mg_pos,outer,hmg_all⟩ := anchored hx₀_ne (blowup x₀ hx₀_S)
  let P_diag (k n : ℕ) : Prop :=
    ∃ (p : s.carrier) (ρ₁ ρ₂ : ℝ)
      (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
      (Ψ : ℂ → s.carrier) (u : ℂ → ℝ) (α : ℝ),
      dist (a n • coordinateToEuclidean (s.position p)) x₀ < 1 / ((k : ℝ) + 1) ∧
      0 < ρ₁ ∧ ρ₁ < 1 / ((k : ℝ) + 1) ∧ ρ₁ < ρ₂ ∧ L_mg ≤ ρ₂ ∧
      AlmostFlatMultigraph (fun q => a n • s.position q - a n • s.position p)
        (surfaceCurvatureScale (fun q => a n • s.position q)) T Ψ u ρ₁ ρ₂ α N_tot ε ∧
      (∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α (N_tot - 1), 0 < sublinearSepSeparation u w) ∧
      ∃ w₀ ∈ almostFlatLogRegion ρ₁ ρ₂ α N_tot,
        Real.exp w₀.re < 1 / ((k : ℝ) + 1) ∧ |u w₀| < 1 / ((k : ℝ) + 1)
  have hP_ev : ∀ k : ℕ, ∀ᶠ n in atTop, P_diag k n := by
    intro k
    filter_upwards [hmg_all (1 / ((k : ℝ) + 1)) (by positivity)] with n hn
    obtain ⟨p, ρ₁, ρ₂, T, Ψ, u, α, hdist, hρ₁, hρ₁η, hρ₁₂, hLρ₂, hmg, hΨ_inj, w₀, hw₀, hw₀r, hw₀u⟩ := hn
    have hX_inj : Function.Injective (fun q => a n • s.position q - a n • s.position p) := by
      intro q₁ q₂ hq
      have h1 : a n • s.position q₁ = a n • s.position q₂ := sub_left_inj.mp hq
      have h2 : s.position q₁ = s.position q₂ := smul_right_injective _ (positive n).ne' h1
      exact s.closedEmbedding.injective h2
    obtain ⟨T', u', hmg', habs, hsep⟩ :=
      almostFlatMultigraph_positive_sep_or_flip hX_inj hΨ_inj (by omega) hρ₁ hρ₁₂ hmg
    exact ⟨p, ρ₁, ρ₂, T', Ψ, u', α, hdist, hρ₁, hρ₁η, hρ₁₂, hLρ₂, hmg', hsep,
      w₀, hw₀, hw₀r, by rw [habs]; exact hw₀u⟩
  obtain ⟨K, hK_top, hdiag⟩ := blowdown_diagonalize_atTop hP_ev
  have hη_zero : Tendsto (fun n => 1 / ((K n : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ((K n : ℝ) + 1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hK_top).atTop_add tendsto_const_nhds
    simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp h1
  have hseq_ex :
      ∃ (p_n : ℕ → s.carrier) (ρ₁_n ρ₂_n : ℕ → ℝ)
        (T_n : ℕ → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
        (Ψ_n : ℕ → ℂ → s.carrier) (u_n : ℕ → ℂ → ℝ) (α_n : ℕ → ℝ),
        (∀ᶠ n in atTop,
          dist (a n • coordinateToEuclidean (s.position (p_n n))) x₀ < 1 / ((K n : ℝ) + 1) ∧
          0 < ρ₁_n n ∧ ρ₁_n n < 1 / ((K n : ℝ) + 1) ∧ ρ₁_n n < ρ₂_n n ∧ L_mg ≤ ρ₂_n n ∧
          AlmostFlatMultigraph (fun q => a n • s.position q - a n • s.position (p_n n))
            (surfaceCurvatureScale (fun q => a n • s.position q))
            (T_n n) (Ψ_n n) (u_n n) (ρ₁_n n) (ρ₂_n n) (α_n n) N_tot ε ∧
          (∀ w ∈ almostFlatLogRegion (ρ₁_n n) (ρ₂_n n) (α_n n) (N_tot - 1),
            0 < sublinearSepSeparation (u_n n) w) ∧
          ∃ w₀ ∈ almostFlatLogRegion (ρ₁_n n) (ρ₂_n n) (α_n n) N_tot,
            Real.exp w₀.re < 1 / ((K n : ℝ) + 1) ∧ |u_n n w₀| < 1 / ((K n : ℝ) + 1)) ∧
        (∀ n, ∀ u v, T_n n u ⬝ᵥ T_n n v = u ⬝ᵥ v) := by
    obtain ⟨n_ex, hn_ex⟩ := hdiag.exists
    obtain ⟨p_d, ρ₁_d, ρ₂_d, T_d, Ψ_d, u_d, α_d, _, _, _, _, _, hmg_d, _, _, _, _, _⟩ := hn_ex
    let pick (n : ℕ) :=
      if h : P_diag (K n) n then
        (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
         h.choose_spec.choose_spec.choose_spec.choose,
         h.choose_spec.choose_spec.choose_spec.choose_spec.choose,
         h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose,
         h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose)
      else (p_d, ρ₁_d, ρ₂_d, T_d, Ψ_d, u_d, α_d)
    refine ⟨fun n => (pick n).1, fun n => (pick n).2.1, fun n => (pick n).2.2.1,
      fun n => (pick n).2.2.2.1, fun n => (pick n).2.2.2.2.1,
      fun n => (pick n).2.2.2.2.2.1, fun n => (pick n).2.2.2.2.2.2, ?_, ?_⟩
    · filter_upwards [hdiag] with n hn
      simpa only [pick, hn, ↓reduceDIte] using
        hn.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    · intro n u v
      by_cases hn : P_diag (K n) n
      · have h := hn.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
        simpa only [pick, hn, ↓reduceDIte] using h.orthogonal u v
      · simpa only [pick, hn, ↓reduceDIte] using hmg_d.orthogonal u v
  obtain ⟨p_n, ρ₁_n, ρ₂_n, T_n, Ψ_n, u_n, α_n, hspec, hT_orth_all⟩ := hseq_ex
  have hp_lim_all : Tendsto (fun n => a n • coordinateToEuclidean (s.position (p_n n))) (l : Filter ℕ) (𝓝 x₀) := by
    rw [Metric.tendsto_nhds]
    intro γ hγ
    filter_upwards [hfiner hspec, hfiner ((tendsto_order.mp hη_zero).2 γ hγ)] with n hn hη
    exact hn.1.trans hη
  -- Step 3: Ultrafilter limit of orthogonal frames `T_n → T_lim` along `l`.
  obtain ⟨T_lim, hT_lim_orth, _, hT_norm_lim⟩ :=
    blowdown_orthogonal_frame_ultrafilter_limit T_n hT_orth_all l
  have hT_sub_norm : Tendsto (fun n => ‖(T_n n).toContinuousLinearMap - T_lim.toContinuousLinearMap‖)
      (l : Filter ℕ) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp
      (by simpa [sub_self] using hT_norm_lim.sub (tendsto_const_nhds (x := T_lim.toContinuousLinearMap)))
  have hT_inv_lim : Tendsto (fun n => ‖(T_n n).symm.toContinuousLinearMap - T_lim.symm.toContinuousLinearMap‖)
      (l : Filter ℕ) (𝓝 0) :=
    orth_equiv_inv_tendsto hT_orth_all hT_lim_orth hT_sub_norm
  -- Step 4: Choose `r₀ := min (L_mg / 32) (‖x₀‖ / 32) > 0` so `ball z (‖z‖ / 2) ⊂ ball 0 (2 * r₀) \ {0}`
  -- for every `z ∈ ball 0 r₀ \ {0}`!
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
  let r₀ : ℝ := min (L_mg / (4 * M_rad)) (‖x₀‖ / 32)
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
  have scaleLower : c*‖x₀‖≤r₀ := by
    apply le_min
    · calc
        c*‖x₀‖ ≤ (κ/(4*M_rad))*‖x₀‖ := mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
        _ = (κ*‖x₀‖)/(4*M_rad) := by ring
        _ ≤ L_mg/(4*M_rad) := div_le_div_of_nonneg_right outer (by positivity)
    · calc
        c*‖x₀‖ ≤ (1/32:ℝ)*‖x₀‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
        _ = ‖x₀‖/32 := by ring
  have hr₀_L : 4 * M_rad * r₀ ≤ L_mg := by
    have h1 : r₀ ≤ L_mg / (4 * M_rad) := min_le_left _ _
    have h2 : r₀ * (4 * M_rad) ≤ L_mg := (le_div_iff₀ (by positivity)).mp h1
    linarith
  have hr₀_32 : 32 * r₀ ≤ L_mg := by nlinarith [hr₀_L, hM_rad_ge8, hr₀_pos]
  have hr₀_x₀ : r₀ ≤ ‖x₀‖ / 32 := min_le_right _ _
  -- Canonical integer winding shift `k_sheet n w` placing `w.arg + 2π k` in `[baseAngle n, baseAngle n + 2π)`,
  -- where `baseAngle n = α_n n + 2π * (N_sep / 2 + 2)` (with `N_tot = N_sep + 4`!).
  let baseAngle (n : ℕ) : ℝ := α_n n + 2 * Real.pi * ((N_sep / 2 + 2 : ℕ) : ℝ)
  let k_sheet (n : ℕ) (w : ℂ) : ℤ :=
    Int.ceil ((baseAngle n - w.arg) / (2 * Real.pi))
  let θ_sheet (n : ℕ) (w : ℂ) : ℝ := w.arg + 2 * Real.pi * (k_sheet n w : ℝ)
  have hθ_sheet_bounds (n : ℕ) (w : ℂ) :
      baseAngle n ≤ θ_sheet n w ∧ θ_sheet n w < baseAngle n + 2 * Real.pi := by
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hlo := Int.le_ceil ((baseAngle n - w.arg) / (2 * Real.pi))
    have hhi := Int.ceil_lt_add_one ((baseAngle n - w.arg) / (2 * Real.pi))
    have hlo' := (div_le_iff₀ h2pi).mp hlo
    have hhi' := (lt_div_iff₀ h2pi).mp (by linarith : (k_sheet n w : ℝ) - 1 < (baseAngle n - w.arg) / (2 * Real.pi))
    dsimp [θ_sheet]; constructor <;> linarith
  have hθ_sheet_exp (n : ℕ) {w : ℂ} (hw : w ≠ 0) :
      Complex.exp ((θ_sheet n w : ℂ) * I) = w / (‖w‖ : ℂ) := by
    dsimp [θ_sheet]
    rw [show ((w.arg + 2 * Real.pi * (k_sheet n w : ℝ) : ℝ) : ℂ) * I =
        (w.arg : ℂ) * I + (k_sheet n w : ℂ) * (2 * Real.pi * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have h1 := Complex.norm_mul_exp_arg_mul_I w
    have hwn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hw).ne'
    exact eq_div_of_mul_eq hwn (by rw [mul_comm]; exact h1)
  -- Helper: restrict an `(N_sep + 4)`-multigraph to a shifted `N_sep`-multigraph at `α + 2π j` (`j ≤ 4`)!
  have hrestrict_mg : ∀ (n j : ℕ), j ≤ 4 →
      AlmostFlatMultigraph (fun q => a n • s.position q - a n • s.position (p_n n))
        (surfaceCurvatureScale (fun q => a n • s.position q))
        (T_n n) (Ψ_n n) (u_n n) (ρ₁_n n) (ρ₂_n n) (α_n n) N_tot ε →
      AlmostFlatMultigraph (fun q => a n • s.position q - a n • s.position (p_n n))
        (surfaceCurvatureScale (fun q => a n • s.position q))
        (T_n n) (Ψ_n n) (u_n n) (ρ₁_n n) (ρ₂_n n) (α_n n + 2 * Real.pi * (j : ℝ)) N_sep ε := by
    intro n j hj hmg
    have hsub : almostFlatLogRegion (ρ₁_n n) (ρ₂_n n) (α_n n + 2 * Real.pi * (j : ℝ)) N_sep ⊆
        almostFlatLogRegion (ρ₁_n n) (ρ₂_n n) (α_n n) N_tot := by
      intro w hw
      have hle : (j : ℝ) + (N_sep : ℝ) ≤ (N_tot : ℝ) := by exact_mod_cast (by dsimp [N_tot]; omega : j + N_sep ≤ N_tot)
      refine ⟨hw.1, hw.2.1, lt_of_le_of_lt (by nlinarith [Real.pi_pos]) hw.2.2.1,
        lt_of_lt_of_le hw.2.2.2 (by nlinarith [Real.pi_pos, hle])⟩
    exact ⟨hmg.orthogonal, hmg.continuous.mono hsub, fun w hw => hmg.graph w (hsub hw),
      fun w hw => hmg.smooth w (hsub hw), fun w hw => hmg.minimal w (hsub hw),
      fun w hw => hmg.gradient w (hsub hw), fun w hw => hmg.curvature w (hsub hw)⟩
  -- Helper: consecutive-sheet separation vanishes uniformly on `[δ, 2 r₀] × [baseAngle n - 2π, baseAngle n + 4π]`!
  have hsep_wide : ∀ δ : ℝ, 0 < δ → ∀ γ : ℝ, 0 < γ →
      ∀ᶠ n in atTop, ∀ (r : ℝ) (θ : ℝ),
        δ ≤ r → r ≤ 2 * r₀ →
        baseAngle n - 2 * Real.pi ≤ θ → θ ≤ baseAngle n + 4 * Real.pi →
        sublinearSepSeparation (u_n n) ((Real.log r : ℂ) + (θ : ℂ) * I) < γ := by
    intro δ hδ γ hγ
    let η_cut : ℝ := min (δ / (2 * M_rad)) (min (γ ^ 2 / (256 * M_rad * r₀ + 1)) (1 / (4 * M_rad)))
    have hη_cut_pos : 0 < η_cut := by dsimp [η_cut]; positivity
    have hsmall_η := (tendsto_order.mp hη_zero).2 η_cut hη_cut_pos
    filter_upwards [hspec, hsmall_η] with n hn hη_lt r θ hr_lo hr_hi hθ_lo hθ_hi
    obtain ⟨_, hρ₁_pos, hρ₁_lt, _, hL_le, hmg, hsep_pos, w₀, hw₀, hw₀r, hw₀u⟩ := hn
    set η := 1 / ((K n : ℝ) + 1)
    have hη_pos : 0 < η := by dsimp [η]; positivity
    have hR_val : M_rad * η ≤ r := by
      have h1 : η < δ / (2 * M_rad) := hη_lt.trans_le (min_le_left _ _)
      have h2 : η * (2 * M_rad) < δ := (lt_div_iff₀ (by positivity)).mp h1
      linarith
    have hMρ₁_le : M_rad * ρ₁_n n ≤ M_rad * η := mul_le_mul_of_nonneg_left hρ₁_lt.le hM_rad_pos.le
    have hMr_le : M_rad * r ≤ ρ₂_n n := by
      have h1 : M_rad * r ≤ M_rad * (2 * r₀) := mul_le_mul_of_nonneg_left hr_hi hM_rad_pos.le
      have h2 : M_rad * (2 * r₀) ≤ 4 * M_rad * r₀ := by nlinarith [hM_rad_pos, hr₀_pos]
      linarith
    -- Choose `j ∈ {1, 2, 3}` so `θ ∈ [α_n + 2π(j + N_sep/2), α_n + 2π(j + N_sep/2 + 1)]`:
    have hchoose_j : ∃ j : ℕ, j ≤ 3 ∧
        (α_n n + 2 * Real.pi * (j : ℝ)) + 2 * Real.pi * ((N_sep / 2 : ℕ) : ℝ) ≤ θ ∧
        θ ≤ (α_n n + 2 * Real.pi * (j : ℝ)) + 2 * Real.pi * ((N_sep / 2 : ℕ) : ℝ) + 2 * Real.pi := by
      have hbase_eq : baseAngle n = α_n n + 2 * Real.pi * ((N_sep / 2 : ℕ) : ℝ) + 4 * Real.pi := by
        dsimp [baseAngle]; push_cast; ring
      rw [hbase_eq] at hθ_lo hθ_hi
      by_cases h1 : θ ≤ α_n n + 2 * Real.pi * ((N_sep / 2 : ℕ) : ℝ) + 4 * Real.pi
      · refine ⟨1, by omega, by push_cast; linarith, by push_cast; linarith⟩
      · by_cases h2 : θ ≤ α_n n + 2 * Real.pi * ((N_sep / 2 : ℕ) : ℝ) + 6 * Real.pi
        · refine ⟨2, by omega, by push_cast; linarith, by push_cast; linarith⟩
        · refine ⟨3, by omega, by push_cast; linarith, by push_cast; linarith⟩
    obtain ⟨j, hj3, hθj_lo, hθj_hi⟩ := hchoose_j
    let α' : ℝ := α_n n + 2 * Real.pi * (j : ℝ)
    have hmg' := hrestrict_mg n j (by omega) hmg
    have hsep_pos' : ∀ w ∈ almostFlatLogRegion (ρ₁_n n) (ρ₂_n n) α' (N_sep - 1),
        0 < sublinearSepSeparation (u_n n) w := by
      intro w hw
      have hle : (j : ℝ) + ((N_sep - 1 : ℕ) : ℝ) ≤ ((N_tot - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by dsimp [N_tot]; omega : j + (N_sep - 1) ≤ N_tot - 1)
      have hpi_j : 0 ≤ 2 * Real.pi * (j : ℝ) := by positivity
      have hpi_le : 2 * Real.pi * ((j : ℝ) + ((N_sep - 1 : ℕ) : ℝ)) ≤ 2 * Real.pi * ((N_tot - 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      exact hsep_pos w ⟨hw.1, hw.2.1, lt_of_le_of_lt (by dsimp [α']; linarith) hw.2.2.1,
        lt_of_lt_of_le hw.2.2.2 (by dsimp [α']; linarith)⟩
    have hsub := hsqrt_sep hρ₁_pos hε_pos hε_le_half hmg' hsep_pos' (M_rad * η) r hMρ₁_le hR_val hMr_le
      θ ⟨hθj_lo, hθj_hi⟩
    set z_base : ℂ := (Real.log (M_rad * η) : ℂ) + ((α' + 2 * Real.pi * ((N_sep / 2 : ℕ) : ℝ)) : ℂ) * I
    have hρ₁_lt_Mη : ρ₁_n n < M_rad * η :=
      lt_of_lt_of_le hρ₁_lt (by have := mul_le_mul_of_nonneg_right hM_rad_ge8 hη_pos.le; linarith)
    have hMη_lt_ρ₂ : M_rad * η < ρ₂_n n := by
      have h1 : M_rad * r ≤ ρ₂_n n := hMr_le
      have hr_pos : 0 < r := lt_of_lt_of_le hδ hr_lo
      have h2 : r < M_rad * r := by have := mul_le_mul_of_nonneg_right hM_rad_ge8 hr_pos.le; linarith
      linarith
    have hz_base_in : z_base ∈ almostFlatLogRegion (ρ₁_n n) (ρ₂_n n) (α_n n) N_tot := by
      have hlt : (j : ℝ) + ((N_sep / 2 : ℕ) : ℝ) < (N_tot : ℝ) := by
        exact_mod_cast (by dsimp [N_tot]; omega : j + N_sep / 2 < N_tot)
      have hpi_hi : 2 * Real.pi * ((j : ℝ) + ((N_sep / 2 : ℕ) : ℝ)) < 2 * Real.pi * (N_tot : ℝ) :=
        mul_lt_mul_of_pos_left hlt (by positivity)
      have hpi_lo : (0 : ℝ) < 2 * Real.pi * ((N_sep / 2 : ℕ) : ℝ) := by
        have h1 : (1 : ℝ) ≤ ((N_sep / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N_sep / 2)
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        linarith [Real.pi_pos]
      have hpi_j : (0 : ℝ) ≤ 2 * Real.pi * (j : ℝ) := by positivity
      refine ⟨by simp [z_base]; exact Real.log_lt_log hρ₁_pos hρ₁_lt_Mη,
        by simp [z_base]; exact Real.log_lt_log (by positivity) hMη_lt_ρ₂,
        by simp [z_base, α']; linarith,
        by simp [z_base, α']; linarith⟩
    have hz_next_in : z_base + logarithmicGraphStep ∈ almostFlatLogRegion (ρ₁_n n) (ρ₂_n n) (α_n n) N_tot := by
      have hlt : (j : ℝ) + ((N_sep / 2 : ℕ) : ℝ) + 1 < (N_tot : ℝ) := by
        exact_mod_cast (by dsimp [N_tot]; omega : j + N_sep / 2 + 1 < N_tot)
      have hpi_hi : 2 * Real.pi * ((j : ℝ) + ((N_sep / 2 : ℕ) : ℝ) + 1) < 2 * Real.pi * (N_tot : ℝ) :=
        mul_lt_mul_of_pos_left hlt (by positivity)
      have hpi_j : (0 : ℝ) ≤ 2 * Real.pi * (j : ℝ) := by positivity
      have hpi_n : (0 : ℝ) ≤ 2 * Real.pi * ((N_sep / 2 : ℕ) : ℝ) := by positivity
      refine ⟨by simp [z_base, logarithmicGraphStep]; exact Real.log_lt_log hρ₁_pos hρ₁_lt_Mη,
        by simp [z_base, logarithmicGraphStep]; exact Real.log_lt_log (by positivity) hMη_lt_ρ₂,
        by simp [z_base, α', logarithmicGraphStep]; linarith [Real.pi_pos],
        by simp [z_base, α', logarithmicGraphStep]; linarith⟩
    have hw₀_re_le : w₀.re ≤ z_base.re := by
      have hre_z : z_base.re = Real.log (M_rad * η) := by simp [z_base]
      rw [hre_z]
      have h1 := Real.log_lt_log (Real.exp_pos w₀.re)
        (hw₀r.trans (by have := mul_le_mul_of_nonneg_right hM_rad_ge8 hη_pos.le; linarith : η < M_rad * η))
      rw [Real.log_exp] at h1
      exact h1.le
    have hu_b1 := almostFlatMultigraph_anchored_height_bound hε_pos.le hρ₁_pos hmg hw₀ hz_base_in hw₀r hw₀u hw₀_re_le
    have hu_b2 := almostFlatMultigraph_anchored_height_bound hε_pos.le hρ₁_pos hmg hw₀ hz_next_in hw₀r hw₀u
      (by simpa [logarithmicGraphStep] using hw₀_re_le)
    have hexp_zb : Real.exp z_base.re = M_rad * η := by
      simp [z_base, Real.exp_log (by positivity : (0 : ℝ) < M_rad * η)]
    have hexp_zn : Real.exp (z_base + logarithmicGraphStep).re = M_rad * η := by
      simp [z_base, logarithmicGraphStep, Real.exp_log (by positivity : (0 : ℝ) < M_rad * η)]
    rw [hexp_zb] at hu_b1; rw [hexp_zn] at hu_b2
    have hsep_base : sublinearSepSeparation (u_n n) z_base ≤ M_rad * η := by
      have htri : sublinearSepSeparation (u_n n) z_base ≤ |u_n n (z_base + logarithmicGraphStep)| + |u_n n z_base| := by
        unfold sublinearSepSeparation; linarith [le_abs_self (u_n n (z_base + logarithmicGraphStep)), neg_le_abs (u_n n z_base)]
      have hterm : ε * (M_rad * η + 2 * Real.pi * (N_tot : ℝ) * (M_rad * η)) ≤ M_rad * η / 8 := by
        have hfac : ε * (M_rad * η + 2 * Real.pi * (N_tot : ℝ) * (M_rad * η)) =
            M_rad * η * (ε * (1 + 2 * Real.pi * (N_tot : ℝ))) := by ring
        rw [hfac]
        have := mul_le_mul_of_nonneg_left hε_le_N (mul_pos hM_rad_pos hη_pos).le
        linarith
      have h8η : 8 * η ≤ M_rad * η := mul_le_mul_of_nonneg_right hM_rad_ge8 hη_pos.le
      linarith
    have hprod_lt : 4 * Real.sqrt (r / (M_rad * η)) * (M_rad * η) < γ := by
      have hr_pos : 0 < r := lt_of_lt_of_le hδ hr_lo
      have hsq_eq : (4 * Real.sqrt (r / (M_rad * η)) * (M_rad * η)) ^ 2 = 16 * M_rad * r * η := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hr_pos.le (by positivity))]
        field_simp [hM_rad_pos.ne', hη_pos.ne']; ring
      have hη_sq : η < γ ^ 2 / (256 * M_rad * r₀ + 1) :=
        hη_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have h16 : 16 * M_rad * r * η < γ ^ 2 := by
        have h1 : η * (256 * M_rad * r₀ + 1) < γ ^ 2 := (lt_div_iff₀ (by positivity)).mp hη_sq
        have h2 : 16 * M_rad * r ≤ 32 * M_rad * r₀ := by
          have := mul_le_mul_of_nonneg_left hr_hi (by positivity : (0 : ℝ) ≤ 16 * M_rad); linarith
        have h3 : 16 * M_rad * r * η ≤ (256 * M_rad * r₀ + 1) * η :=
          mul_le_mul_of_nonneg_right (by linarith [mul_pos hM_rad_pos hr₀_pos]) hη_pos.le
        linarith
      have hlt_sq : (4 * Real.sqrt (r / (M_rad * η)) * (M_rad * η)) ^ 2 < γ ^ 2 := by linarith
      have hnn : 0 ≤ 4 * Real.sqrt (r / (M_rad * η)) * (M_rad * η) := by positivity
      by_contra hge; push Not at hge
      have := mul_le_mul hge hge hγ.le hnn
      linarith [sq (4 * Real.sqrt (r / (M_rad * η)) * (M_rad * η)), sq γ]
    calc sublinearSepSeparation (u_n n) ((Real.log r : ℂ) + (θ : ℂ) * I)
        ≤ 4 * Real.sqrt (r / (M_rad * η)) * sublinearSepSeparation (u_n n) z_base := hsub
      _ ≤ 4 * Real.sqrt (r / (M_rad * η)) * (M_rad * η) :=
          mul_le_mul_of_nonneg_left hsep_base (by positivity)
      _ < γ := hprod_lt
  -- Define canonical middle-sheet function `g_n w` and limit `u_lim w` on the LARGER disk `ball 0 (2 * r₀) \ {0}`!
  let g_n (n : ℕ) (w : ℂ) : ℝ := u_n n ((Real.log ‖w‖ : ℂ) + (θ_sheet n w : ℂ) * I)
  have hg_bdd : ∀ w ∈ ball (0 : ℂ) (2 * r₀) \ {0}, ∀ᶠ n in atTop, |g_n n w| ≤ 4 * ‖w‖ := by
    intro w hw
    have hw_ne : w ≠ 0 := hw.2
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hw_lt : ‖w‖ < 2 * r₀ := by simpa using hw.1
    have hsmall := (tendsto_order.mp hη_zero).2 ‖w‖ hw_pos
    filter_upwards [hspec, hsmall] with n hn hη_lt
    obtain ⟨_, hρ₁_pos, hρ₁_lt, _, hL_le, hmg, _, w₀, hw₀, hw₀r, hw₀u⟩ := hn
    set zw : ℂ := (Real.log ‖w‖ : ℂ) + (θ_sheet n w : ℂ) * I
    have hzw_in : zw ∈ almostFlatLogRegion (ρ₁_n n) (ρ₂_n n) (α_n n) N_tot := by
      have hθb := hθ_sheet_bounds n w
      have hpi_lo : (0 : ℝ) < 2 * Real.pi * ((N_sep / 2 + 2 : ℕ) : ℝ) := by positivity
      have hpi_hi : 2 * Real.pi * (((N_sep / 2 + 2 : ℕ) : ℝ) + 1) ≤ 2 * Real.pi * (N_tot : ℝ) :=
        mul_le_mul_of_nonneg_left
          (by exact_mod_cast (by dsimp [N_tot]; omega : N_sep / 2 + 2 + 1 ≤ N_tot)) (by positivity)
      refine ⟨by simp [zw]; exact Real.log_lt_log hρ₁_pos (hρ₁_lt.trans hη_lt),
        by simp [zw]; exact Real.log_lt_log hw_pos (by linarith [hw_lt, hr₀_32, hL_le]),
        by simp [zw]; dsimp [baseAngle] at hθb; linarith,
        by simp [zw]; dsimp [baseAngle] at hθb; linarith⟩
    have hw₀_le : w₀.re ≤ zw.re := by
      have hre_zw : zw.re = Real.log ‖w‖ := by simp [zw]
      rw [hre_zw]
      have h1 := Real.log_lt_log (Real.exp_pos w₀.re) (hw₀r.trans hη_lt)
      rw [Real.log_exp] at h1
      exact h1.le
    have hbd := almostFlatMultigraph_anchored_height_bound hε_pos.le hρ₁_pos hmg hw₀ hzw_in hw₀r hw₀u hw₀_le
    have hexp_zw : Real.exp zw.re = ‖w‖ := by simp [zw, Real.exp_log hw_pos]
    rw [hexp_zw] at hbd
    have hterm : ε * (‖w‖ + 2 * Real.pi * (N_tot : ℝ) * ‖w‖) ≤ ‖w‖ := by
      have hfac : ε * (‖w‖ + 2 * Real.pi * (N_tot : ℝ) * ‖w‖) =
          ‖w‖ * (ε * (1 + 2 * Real.pi * (N_tot : ℝ))) := by ring
      rw [hfac]
      have := mul_le_mul_of_nonneg_left hε_le_N hw_pos.le
      linarith
    linarith
  have hg_conv : ∀ w ∈ ball (0 : ℂ) (2 * r₀) \ {0}, ∃ y : ℝ, Tendsto (fun n => g_n n w) (l : Filter ℕ) (𝓝 y) := by
    intro w hw
    have hev : ∀ᶠ n in (l : Filter ℕ), g_n n w ∈ Icc (-(4 * ‖w‖)) (4 * ‖w‖) :=
      Filter.Eventually.mono (hfiner (hg_bdd w hw)) fun n hn => abs_le.mp hn
    obtain ⟨y, _, hy⟩ := isCompact_Icc.ultrafilter_le_nhds (l.map (fun n => g_n n w))
      (Filter.le_principal_iff.mpr hev)
    exact ⟨y, hy⟩
  let u_lim (w : ℂ) : ℝ := limUnder (l : Filter ℕ) (fun n => g_n n w)
  have hu_lim_tendsto : ∀ w ∈ ball (0 : ℂ) (2 * r₀) \ {0},
      Tendsto (fun n => g_n n w) (l : Filter ℕ) (𝓝 (u_lim w)) := by
    intro w hw
    obtain ⟨y, hy⟩ := hg_conv w hw
    exact tendsto_nhds_limUnder ⟨y, hy⟩
  have hu_lim_bdd : ∀ w ∈ ball (0 : ℂ) r₀ \ {0}, |u_lim w| ≤ 4 * ‖w‖ := by
    intro w hw
    have hw2 : w ∈ ball (0 : ℂ) (2 * r₀) \ {0} := ⟨ball_subset_ball (by linarith) hw.1, hw.2⟩
    exact le_of_tendsto (hu_lim_tendsto w hw2).abs (hfiner (hg_bdd w hw2))
  -- Step 5: Around any `z ∈ ball 0 r₀ \ {0}`, construct the two smooth ordered local branch graphs
  -- `h₁ n < h₂ n` on `ball z R_u` (`R_u = 5 * ‖z‖ / 12`), prove uniform convergence to `u_lim` on
  -- `closedBall z (‖z‖ / 3)`, deduce Lipschitzness of `u_lim`, and invoke `hcurv_two` to prove `y(z) ∈ L \ S`!
  have hlocal_sheet : ∀ z ∈ ball (0 : ℂ) r₀ \ {0},
      (∀ w₁ ∈ ball z (‖z‖ / 3), ∀ w₂ ∈ ball z (‖z‖ / 3),
        |u_lim w₁ - u_lim w₂| ≤ ε * dist w₁ w₂) ∧
      x₀ + coordinateToEuclidean (T_lim.symm ![z.re, z.im, u_lim z]) ∈ L \ S ∧
      ∃ (Φ₁ Φ₂ : ℕ → ℂ → s.carrier) (h₁ h₂ : ℕ → ℂ → ℝ),
        (∀ᶠ n in atTop,
          ContinuousOn (Φ₁ n) (ball z (‖z‖ / 3)) ∧
          ContinuousOn (Φ₂ n) (ball z (‖z‖ / 3)) ∧
          ∀ w ∈ ball z (‖z‖ / 3),
            ContDiffAt ℝ ∞ (h₁ n) w ∧ ContDiffAt ℝ ∞ (h₂ n) w ∧
            h₁ n w < h₂ n w ∧
            T_n n (a n • s.position (Φ₁ n w) - a n • s.position (p_n n)) = ![w.re, w.im, h₁ n w] ∧
            T_n n (a n • s.position (Φ₂ n w) - a n • s.position (p_n n)) = ![w.re, w.im, h₂ n w]) ∧
        (∀ δ : ℝ, 0 < δ → ∀ᶠ n in (l : Filter ℕ), ∀ w ∈ closedBall z (‖z‖ / 3),
          |h₁ n w - u_lim w| < δ ∧ |h₂ n w - u_lim w| < δ) := by
    intro z hz
    have hz_ne : z ≠ 0 := hz.2
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    have hz_lt : ‖z‖ < r₀ := by simpa using hz.1
    let R_u : ℝ := 5 * ‖z‖ / 12
    have hRu_2 : 2 * R_u ≤ ‖z‖ := by dsimp [R_u]; linarith
    have hRu_in_2r0 : ∀ w ∈ ball z R_u, w ∈ ball (0 : ℂ) (2 * r₀) \ {0} := by
      intro w hw
      obtain ⟨_, hw_ne, _, hw_hi, _, _, _, _, _⟩ :=
        localBranchLog_props hz_ne hRu_2 (hθ_sheet_exp 0 hz_ne) hw
      exact ⟨by rw [mem_ball_zero_iff]; linarith [hw_hi, hz_lt], hw_ne⟩
    let h₁ (n : ℕ) (w : ℂ) : ℝ := u_n n (localBranchLog (θ_sheet n z) w)
    let h₂ (n : ℕ) (w : ℂ) : ℝ := u_n n (localBranchLog (θ_sheet n z + 2 * Real.pi) w)
    let Φ₁ (n : ℕ) (w : ℂ) : s.carrier := Ψ_n n (localBranchLog (θ_sheet n z) w)
    let Φ₂ (n : ℕ) (w : ℂ) : s.carrier := Ψ_n n (localBranchLog (θ_sheet n z + 2 * Real.pi) w)
    have hlog_shift (n : ℕ) (w : ℂ) :
        localBranchLog (θ_sheet n z + 2 * Real.pi) w =
        localBranchLog (θ_sheet n z) w + logarithmicGraphStep := by
      dsimp [localBranchLog, logarithmicGraphStep]
      have hexp : Complex.exp (-(((θ_sheet n z + 2 * Real.pi : ℝ) : ℂ) * I)) =
          Complex.exp (-((θ_sheet n z : ℂ) * I)) := by
        rw [show -(((θ_sheet n z + 2 * Real.pi : ℝ) : ℂ) * I) =
            -((θ_sheet n z : ℂ) * I) + (-1 : ℤ) * (2 * Real.pi * I) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hexp]; push_cast; ring
    have hbr_in : ∀ᶠ n in atTop,
        ∀ w ∈ ball z R_u,
          localBranchLog (θ_sheet n z) w ∈ almostFlatLogRegion (ρ₁_n n) (ρ₂_n n) (α_n n) (N_tot - 1) ∧
          localBranchLog (θ_sheet n z + 2 * Real.pi) w ∈ almostFlatLogRegion (ρ₁_n n) (ρ₂_n n) (α_n n) N_tot := by
      have hsmall := (tendsto_order.mp hη_zero).2 (‖z‖ / 2) (by positivity)
      filter_upwards [hspec, hsmall] with n hn hη_lt w hw
      obtain ⟨_, hρ₁_pos, hρ₁_lt, _, hL_le, _, _, _⟩ := hn
      obtain ⟨_, _, hw_lo, hw_hi, _, hre, him_lt, _, _⟩ :=
        localBranchLog_props hz_ne hRu_2 (hθ_sheet_exp n hz_ne) hw
      have hθb := hθ_sheet_bounds n z
      have hN_hi : ((N_sep / 2 + 2 : ℕ) : ℝ) + 3 ≤ ((N_tot - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by dsimp [N_tot]; omega : N_sep / 2 + 2 + 3 ≤ N_tot - 1)
      have hN_hi' : ((N_sep / 2 + 2 : ℕ) : ℝ) + 4 ≤ (N_tot : ℝ) := by
        exact_mod_cast (by dsimp [N_tot]; omega : N_sep / 2 + 2 + 4 ≤ N_tot)
      have hN_lo : (1 : ℝ) ≤ ((N_sep / 2 + 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ N_sep / 2 + 2)
      have hpi_lo : 2 * Real.pi ≤ 2 * Real.pi * ((N_sep / 2 + 2 : ℕ) : ℝ) := by
        simpa using mul_le_mul_of_nonneg_left hN_lo (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      have hpi_hi : 2 * Real.pi * (((N_sep / 2 + 2 : ℕ) : ℝ) + 3) ≤ 2 * Real.pi * ((N_tot - 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hN_hi (by positivity)
      have hpi_hi' : 2 * Real.pi * (((N_sep / 2 + 2 : ℕ) : ℝ) + 4) ≤ 2 * Real.pi * (N_tot : ℝ) :=
        mul_le_mul_of_nonneg_left hN_hi' (by positivity)
      have him_abs := abs_lt.mp him_lt
      have hre_lo : Real.log (ρ₁_n n) < (localBranchLog (θ_sheet n z) w).re := by
        rw [hre]; exact Real.log_lt_log hρ₁_pos (by linarith)
      have hre_hi : (localBranchLog (θ_sheet n z) w).re < Real.log (ρ₂_n n) := by
        rw [hre]; exact Real.log_lt_log (by linarith) (by linarith [hw_hi, hz_lt, hr₀_32, hL_le])
      refine ⟨⟨hre_lo, hre_hi, ?_, ?_⟩, ?_⟩
      · dsimp [baseAngle] at hθb; linarith [hθb.1, him_abs.1, Real.pi_pos, hpi_lo]
      · dsimp [baseAngle] at hθb; linarith [hθb.2, him_abs.2, Real.pi_pos, hpi_hi]
      · rw [hlog_shift]
        refine ⟨by simpa [logarithmicGraphStep] using hre_lo,
          by simpa [logarithmicGraphStep] using hre_hi, ?_, ?_⟩
        · simp [logarithmicGraphStep]
          dsimp [baseAngle] at hθb; linarith [hθb.1, him_abs.1, Real.pi_pos, hpi_lo]
        · simp [logarithmicGraphStep]
          dsimp [baseAngle] at hθb; linarith [hθb.2, him_abs.2, Real.pi_pos, hpi_hi']
    have hdiff_h1_g : ∀ γ : ℝ, 0 < γ →
        ∀ᶠ n in atTop, ∀ w ∈ ball z R_u,
          |h₁ n w - g_n n w| < γ ∧ 0 < h₂ n w - h₁ n w ∧ h₂ n w - h₁ n w < γ := by
      intro γ hγ
      filter_upwards [hspec, hbr_in, hsep_wide (‖z‖ / 2) (by positivity) γ hγ] with n hn hbr hsw w hw
      obtain ⟨_, _, _, _, _, hmg, hsep_pos, _⟩ := hn
      obtain ⟨_, hw_ne, hw_lo, hw_hi, hexp_br, hre_br, him_br, _, _⟩ :=
        localBranchLog_props hz_ne hRu_2 (hθ_sheet_exp n hz_ne) hw
      have hθz := hθ_sheet_bounds n z
      have hθw := hθ_sheet_bounds n w
      set w_br := localBranchLog (θ_sheet n z) w
      set w_can : ℂ := (Real.log ‖w‖ : ℂ) + (θ_sheet n w : ℂ) * I
      have hexp_can : Complex.exp w_can = w := by
        dsimp [w_can]
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hw_ne),
          hθ_sheet_exp n hw_ne, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hw_ne).ne')]
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hexp_br.trans hexp_can.symm)
      have him_eq : w_br.im = θ_sheet n w + (m : ℝ) * (2 * Real.pi) := by
        have h1 := congrArg Complex.im hm; simpa [w_can] using h1
      have hm_bounds : m = -1 ∨ m = 0 ∨ m = 1 := by
        have hlt2 : (m : ℝ) < 2 := by
          have := (abs_lt.mp him_br).2
          have h2pi : (m : ℝ) * (2 * Real.pi) < 2 * (2 * Real.pi) := by linarith [hθz.2, hθw.1, Real.pi_pos]
          exact lt_of_mul_lt_mul_right h2pi (by positivity)
        have hgt_neg2 : (-2 : ℝ) < (m : ℝ) := by
          have := (abs_lt.mp him_br).1
          have h2pi : (-2 : ℝ) * (2 * Real.pi) < (m : ℝ) * (2 * Real.pi) := by linarith [hθz.1, hθw.2, Real.pi_pos]
          exact lt_of_mul_lt_mul_right h2pi (by positivity)
        have hm1 : m < 2 := by exact_mod_cast hlt2
        have hm2 : -2 < m := by exact_mod_cast hgt_neg2
        omega
      have hbr_eq : w_br = (Real.log ‖w‖ : ℂ) + (w_br.im : ℂ) * I := by
        apply Complex.ext <;> simp [w_br, hre_br]
      have hw_hi_r : ‖w‖ ≤ 2 * r₀ := by linarith [hw_hi, hz_lt]
      have hbr_im_lo : baseAngle n - 2 * Real.pi ≤ w_br.im := by
        have := (abs_lt.mp him_br).1; linarith [hθz.1, Real.pi_pos]
      have hbr_im_hi : w_br.im ≤ baseAngle n + 4 * Real.pi := by
        have := (abs_lt.mp him_br).2; linarith [hθz.2, Real.pi_pos]
      have hsep_br_pos : 0 < h₂ n w - h₁ n w := by
        dsimp [h₁, h₂]; rw [hlog_shift]; exact hsep_pos _ (hbr w hw).1
      have hsep_br_lt : h₂ n w - h₁ n w < γ := by
        dsimp [h₁, h₂]; rw [hlog_shift]
        change sublinearSepSeparation (u_n n) w_br < γ
        rw [hbr_eq]; exact hsw ‖w‖ w_br.im hw_lo.le hw_hi_r hbr_im_lo hbr_im_hi
      have hdiff_lt : |h₁ n w - g_n n w| < γ := by
        rcases hm_bounds with rfl | rfl | rfl
        · have hwc : w_can = w_br + logarithmicGraphStep := by
            apply Complex.ext
            · simp [w_can, w_br, hre_br, logarithmicGraphStep]
            · simp only [Int.cast_neg, Int.cast_one] at him_eq
              simp [w_can, logarithmicGraphStep]; linarith [him_eq]
          change |u_n n w_br - u_n n w_can| < γ
          rw [hwc, abs_sub_comm]
          have hpos_s : 0 < sublinearSepSeparation (u_n n) w_br := hsep_pos _ (hbr w hw).1
          rw [show u_n n (w_br + logarithmicGraphStep) - u_n n w_br = sublinearSepSeparation (u_n n) w_br from rfl,
            abs_of_pos hpos_s, hbr_eq]
          exact hsw ‖w‖ w_br.im hw_lo.le hw_hi_r hbr_im_lo hbr_im_hi
        · have hwc : w_br = w_can := by
            apply Complex.ext
            · simp [w_can, w_br, hre_br]
            · simp only [Int.cast_zero] at him_eq
              simp [w_can]; linarith [him_eq]
          change |u_n n w_br - u_n n w_can| < γ
          rw [hwc, sub_self, abs_zero]; exact hγ
        · have hwc : w_br = w_can + logarithmicGraphStep := by
            apply Complex.ext
            · simp [w_can, w_br, hre_br, logarithmicGraphStep]
            · simp only [Int.cast_one] at him_eq
              simp [w_can, logarithmicGraphStep]; linarith [him_eq]
          change |u_n n w_br - u_n n w_can| < γ
          rw [hwc]
          have hcan_in : w_can ∈ almostFlatLogRegion (ρ₁_n n) (ρ₂_n n) (α_n n) (N_tot - 1) := by
            have h1 : w_br ∈ almostFlatLogRegion (ρ₁_n n) (ρ₂_n n) (α_n n) (N_tot - 1) := (hbr w hw).1
            rw [hwc] at h1
            refine ⟨by simpa [logarithmicGraphStep] using h1.1,
              by simpa [logarithmicGraphStep] using h1.2.1, ?_, ?_⟩
            · simp only [w_can, add_im, ofReal_im, mul_im, I_re, I_im, mul_zero, mul_one,
                ofReal_re, zero_add, add_zero]
              dsimp [baseAngle] at hθw
              have hpi_lo : (0 : ℝ) < 2 * Real.pi * ((N_sep / 2 + 2 : ℕ) : ℝ) := by positivity
              linarith [hθw.1]
            · simp only [w_can, add_im, ofReal_im, mul_im, I_re, I_im, mul_zero, mul_one,
                ofReal_re, zero_add, add_zero]
              dsimp [baseAngle] at hθw
              have hN3 : ((N_sep / 2 + 2 : ℕ) : ℝ) + 1 ≤ ((N_tot - 1 : ℕ) : ℝ) := by
                exact_mod_cast (by dsimp [N_tot]; omega : N_sep / 2 + 2 + 1 ≤ N_tot - 1)
              have hpi3 : 2 * Real.pi * (((N_sep / 2 + 2 : ℕ) : ℝ) + 1) ≤ 2 * Real.pi * ((N_tot - 1 : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left hN3 (by positivity)
              linarith [hθw.2]
          have hpos_s : 0 < sublinearSepSeparation (u_n n) w_can := hsep_pos _ hcan_in
          rw [show u_n n (w_can + logarithmicGraphStep) - u_n n w_can = sublinearSepSeparation (u_n n) w_can from rfl,
            abs_of_pos hpos_s]
          exact hsw ‖w‖ (θ_sheet n w) hw_lo.le hw_hi_r (by linarith [hθw.1, Real.pi_pos])
            (by linarith [hθw.2, Real.pi_pos])
      exact ⟨hdiff_lt, hsep_br_pos, hsep_br_lt⟩
    -- Smoothness and `ε`-Lipschitz bound for `h₁ n` and `h₂ n` on `ball z R_u` eventually!
    have hh_lip : ∀ᶠ n in atTop,
        (∀ w ∈ ball z R_u, ContDiffAt ℝ ∞ (h₁ n) w ∧ ContDiffAt ℝ ∞ (h₂ n) w) ∧
        (∀ w₁ ∈ ball z R_u, ∀ w₂ ∈ ball z R_u, |h₁ n w₁ - h₁ n w₂| ≤ ε * dist w₁ w₂) ∧
        (∀ w₁ ∈ ball z R_u, ∀ w₂ ∈ ball z R_u, |h₂ n w₁ - h₂ n w₂| ≤ ε * dist w₁ w₂) := by
      filter_upwards [hspec, hbr_in] with n hn hbr
      have hmg := hn.2.2.2.2.2.1
      have hθ1 := hθ_sheet_exp n hz_ne
      have hθ2 : Complex.exp (((θ_sheet n z + 2 * Real.pi : ℝ) : ℂ) * I) = z / (‖z‖ : ℂ) := by
        rw [show ((θ_sheet n z + 2 * Real.pi : ℝ) : ℂ) * I =
            (θ_sheet n z : ℂ) * I + 2 * Real.pi * I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]; exact hθ1
      have h1_in : ∀ w ∈ ball z R_u, localBranchLog (θ_sheet n z) w ∈ almostFlatLogRegion (ρ₁_n n) (ρ₂_n n) (α_n n) N_tot := by
        intro w hw
        have h := (hbr w hw).1
        have hle : ((N_tot - 1 : ℕ) : ℝ) ≤ (N_tot : ℝ) := by exact_mod_cast Nat.sub_le N_tot 1
        have hpi := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        exact ⟨h.1, h.2.1, h.2.2.1, lt_of_lt_of_le h.2.2.2 (by linarith)⟩
      have hb1 := almostFlatMultigraph_local_branch_lipschitz hε_pos.le hmg hz_ne hRu_2 hθ1 h1_in
      have hb2 := almostFlatMultigraph_local_branch_lipschitz hε_pos.le hmg hz_ne hRu_2 hθ2 (fun w hw => (hbr w hw).2)
      exact ⟨fun w hw => ⟨hb1.1 w hw, hb2.1 w hw⟩, hb1.2.2, hb2.2.2⟩
    -- Pointwise convergence `h₁ n w → u_lim w` and `h₂ n w → u_lim w` along `l` on `ball z R_u`!
    have hh1_pt : ∀ w ∈ ball z R_u, Tendsto (fun n => h₁ n w) (l : Filter ℕ) (𝓝 (u_lim w)) := by
      intro w hw
      rw [Metric.tendsto_nhds]
      intro γ hγ
      have hg := Metric.tendsto_nhds.mp (hu_lim_tendsto w (hRu_in_2r0 w hw)) (γ / 2) (by positivity)
      have hd := hfiner (hdiff_h1_g (γ / 2) (by positivity))
      filter_upwards [hg, hd] with n hgn hdn
      rw [Real.dist_eq] at hgn ⊢
      have htri := abs_sub_le (h₁ n w) (g_n n w) (u_lim w)
      linarith [(hdn w hw).1]
    have hh2_pt : ∀ w ∈ ball z R_u, Tendsto (fun n => h₂ n w) (l : Filter ℕ) (𝓝 (u_lim w)) := by
      intro w hw
      rw [Metric.tendsto_nhds]
      intro γ hγ
      have hg := Metric.tendsto_nhds.mp (hh1_pt w hw) (γ / 2) (by positivity)
      have hd := hfiner (hdiff_h1_g (γ / 2) (by positivity))
      filter_upwards [hg, hd] with n hgn hdn
      rw [Real.dist_eq] at hgn ⊢
      have htri := abs_sub_le (h₂ n w) (h₁ n w) (u_lim w)
      have habs : |h₂ n w - h₁ n w| < γ / 2 := by rw [abs_of_pos (hdn w hw).2.1]; exact (hdn w hw).2.2
      linarith
    -- Deduce `u_lim` is `ε`-Lipschitz on `ball z R_u`!
    have hu_lip : ∀ w₁ ∈ ball z R_u, ∀ w₂ ∈ ball z R_u, |u_lim w₁ - u_lim w₂| ≤ ε * dist w₁ w₂ := by
      intro w₁ hw₁ w₂ hw₂
      have hlim := ((hh1_pt w₁ hw₁).sub (hh1_pt w₂ hw₂)).abs
      exact le_of_tendsto hlim (Filter.Eventually.mono (hfiner hh_lip) fun n hn => hn.2.1 w₁ hw₁ w₂ hw₂)
    -- Uniform convergence of `h₁ n` and `h₂ n` to `u_lim` on compact `K_z := closedBall z (‖z‖ / 3) ⊆ ball z R_u`!
    let K_z : Set ℂ := closedBall z (‖z‖ / 3)
    have hKz_sub : K_z ⊆ ball z R_u := closedBall_subset_ball (by dsimp [R_u]; linarith)
    have hh1_unif := ultrafilter_uniform_on_compact_of_lipschitz hKz_sub
      (isCompact_closedBall z (‖z‖ / 3)) hε_pos.le
      (Filter.Eventually.mono (hfiner hh_lip) fun n hn => hn.2.1) hu_lip (fun w hw => hh1_pt w (hKz_sub hw))
    have hh2_unif := ultrafilter_uniform_on_compact_of_lipschitz hKz_sub
      (isCompact_closedBall z (‖z‖ / 3)) hε_pos.le
      (Filter.Eventually.mono (hfiner hh_lip) fun n hn => hn.2.2) hu_lip (fun w hw => hh2_pt w (hKz_sub hw))
    -- Now prove `y := x₀ + coordinateToEuclidean (T_lim.symm ![z.re, z.im, u_lim z]) ∈ L \ S`!
    let y : E3 := x₀ + coordinateToEuclidean (T_lim.symm ![z.re, z.im, u_lim z])
    -- First, `y ∈ L`: `a n • coordinateToEuclidean (s.position (Φ₁ n z)) → y` along `l`!
    have hpos_z_lim : Tendsto (fun n => a n • coordinateToEuclidean (s.position (Φ₁ n z))) (l : Filter ℕ) (𝓝 y) := by
      have hp_lim : Tendsto (fun n => a n • coordinateToEuclidean (s.position (p_n n))) (l : Filter ℕ) (𝓝 x₀) := by
        rw [Metric.tendsto_nhds]
        intro γ hγ
        filter_upwards [hfiner hspec, hfiner ((tendsto_order.mp hη_zero).2 γ hγ)] with n hn hη
        exact hn.1.trans hη
      have hvec_lim : Tendsto (fun n => ![z.re, z.im, h₁ n z]) (l : Filter ℕ) (𝓝 ![z.re, z.im, u_lim z]) := by
        rw [tendsto_pi_nhds]; intro idx; fin_cases idx
        · exact tendsto_const_nhds
        · exact tendsto_const_nhds
        · exact hh1_pt z (mem_ball_self (by dsimp [R_u]; positivity))
      have hTinv_vec : Tendsto (fun n => (T_n n).symm ![z.re, z.im, h₁ n z]) (l : Filter ℕ)
          (𝓝 (T_lim.symm ![z.re, z.im, u_lim z])) := by
        have h1 : Tendsto (fun n => T_lim.symm ![z.re, z.im, h₁ n z]) (l : Filter ℕ)
            (𝓝 (T_lim.symm ![z.re, z.im, u_lim z])) := T_lim.symm.continuous.continuousAt.tendsto.comp hvec_lim
        have h2 : Tendsto (fun n => ((T_n n).symm.toContinuousLinearMap - T_lim.symm.toContinuousLinearMap)
            ![z.re, z.im, h₁ n z]) (l : Filter ℕ) (𝓝 0) := by
          have hbdd_v : ∀ᶠ n in (l : Filter ℕ), ‖(![z.re, z.im, h₁ n z] : Fin 3 → ℝ)‖ ≤ ‖z‖ + |u_lim z| + 1 := by
            have hh1 := Metric.tendsto_nhds.mp (hh1_pt z (mem_ball_self (by dsimp [R_u]; positivity))) 1 zero_lt_one
            filter_upwards [hh1] with n hn
            rw [pi_norm_le_iff_of_nonneg (by positivity)]
            intro i; fin_cases i
            · change ‖z.re‖ ≤ ‖z‖ + |u_lim z| + 1
              rw [Real.norm_eq_abs]; linarith [Complex.abs_re_le_norm z, abs_nonneg (u_lim z)]
            · change ‖z.im‖ ≤ ‖z‖ + |u_lim z| + 1
              rw [Real.norm_eq_abs]; linarith [Complex.abs_im_le_norm z, abs_nonneg (u_lim z)]
            · change ‖h₁ n z‖ ≤ ‖z‖ + |u_lim z| + 1
              rw [Real.norm_eq_abs]; rw [Real.dist_eq] at hn
              linarith [abs_sub_abs_le_abs_sub (h₁ n z) (u_lim z), norm_nonneg z]
          have hnorm_zero : Tendsto (fun n => ‖((T_n n).symm.toContinuousLinearMap - T_lim.symm.toContinuousLinearMap)
              ![z.re, z.im, h₁ n z]‖) (l : Filter ℕ) (𝓝 0) := by
            refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
              (by simpa using hT_inv_lim.mul_const (‖z‖ + |u_lim z| + 1))
            filter_upwards [hbdd_v] with n hn
            calc ‖((T_n n).symm.toContinuousLinearMap - T_lim.symm.toContinuousLinearMap) ![z.re, z.im, h₁ n z]‖
                ≤ ‖(T_n n).symm.toContinuousLinearMap - T_lim.symm.toContinuousLinearMap‖ *
                    ‖(![z.re, z.im, h₁ n z] : Fin 3 → ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ ‖(T_n n).symm.toContinuousLinearMap - T_lim.symm.toContinuousLinearMap‖ * (‖z‖ + |u_lim z| + 1) :=
                  mul_le_mul_of_nonneg_left hn (norm_nonneg _)
          exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero
        have hsum := h2.add h1
        simpa [sub_add_cancel] using hsum
      have htot := hp_lim.add (coordinateToEuclidean.continuous.continuousAt.tendsto.comp hTinv_vec)
      refine htot.congr' ?_
      filter_upwards [hfiner hspec, hfiner hbr_in] with n hn hbr
      have hmg := hn.2.2.2.2.2.1
      have hz_mem : z ∈ ball z R_u := mem_ball_self (by dsimp [R_u]; positivity)
      have hbr_in_tot : localBranchLog (θ_sheet n z) z ∈ almostFlatLogRegion (ρ₁_n n) (ρ₂_n n) (α_n n) N_tot := by
        have h := (hbr z hz_mem).1
        have hle : ((N_tot - 1 : ℕ) : ℝ) ≤ (N_tot : ℝ) := by exact_mod_cast Nat.sub_le N_tot 1
        have hpi := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        exact ⟨h.1, h.2.1, h.2.2.1, lt_of_lt_of_le h.2.2.2 (by linarith)⟩
      have hgr := hmg.graph _ hbr_in_tot
      have hexp_z := (localBranchLog_props hz_ne hRu_2 (hθ_sheet_exp n hz_ne) hz_mem).2.2.2.2.1
      have hlg_eq : logarithmicGraph (u_n n) (localBranchLog (θ_sheet n z) z) = ![z.re, z.im, h₁ n z] := by
        ext i; fin_cases i <;> simp [logarithmicGraph, hexp_z, h₁]
      rw [hlg_eq] at hgr
      have hdiff : a n • s.position (Φ₁ n z) - a n • s.position (p_n n) = (T_n n).symm ![z.re, z.im, h₁ n z] := by
        have := congrArg (T_n n).symm hgr
        simpa [Φ₁] using this
      have heq_pos : a n • s.position (Φ₁ n z) = a n • s.position (p_n n) + (T_n n).symm ![z.re, z.im, h₁ n z] :=
        eq_add_of_sub_eq' hdiff
      change a n • coordinateToEuclidean (s.position (p_n n)) +
          coordinateToEuclidean ((T_n n).symm ![z.re, z.im, h₁ n z]) =
          a n • coordinateToEuclidean (s.position (Φ₁ n z))
      rw [← map_smul, ← map_add, ← heq_pos, map_smul]
    have hy_L : y ∈ L := by
      by_contra hnotL
      obtain ⟨V, hV, hout⟩ := outside y hnotL
      have hmem := hpos_z_lim.eventually hV
      have hev : ∀ᶠ n in (l : Filter ℕ), False := by
        filter_upwards [hmem, hfiner hout] with n h1 h2
        exact h2 (Φ₁ n z) h1
      exact hev.exists.choose_spec
    -- Second, `y ∉ S`: apply `hcurv_two` with `r₁ := ‖z‖ / 48`!
    have hy_not_S : y ∉ S := by
      intro hy_S
      let r₁ : ℝ := ‖z‖ / 48
      have hr₁_pos : 0 < r₁ := by dsimp [r₁]; positivity
      -- Bound `‖y‖ ≥ ‖x₀‖ / 2` so `a n * B + 12 * r₁ ≤ ‖y‖` eventually!
      have hy_norm_ge : ‖x₀‖ / 2 ≤ ‖y‖ := by
        have hTinv_norm : ‖coordinateToEuclidean (T_lim.symm ![z.re, z.im, u_lim z])‖ ≤ 5 * ‖z‖ := by
          have hsq : ‖coordinateToEuclidean (T_lim.symm ![z.re, z.im, u_lim z])‖ ^ 2 = ‖z‖ ^ 2 + (u_lim z) ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
            have hdot : T_lim.symm ![z.re, z.im, u_lim z] ⬝ᵥ T_lim.symm ![z.re, z.im, u_lim z] =
                ![z.re, z.im, u_lim z] ⬝ᵥ ![z.re, z.im, u_lim z] := by
              have := hT_lim_orth (T_lim.symm ![z.re, z.im, u_lim z]) (T_lim.symm ![z.re, z.im, u_lim z])
              rw [T_lim.apply_symm_apply] at this
              exact this.symm
            change T_lim.symm ![z.re, z.im, u_lim z] ⬝ᵥ T_lim.symm ![z.re, z.im, u_lim z] = _
            rw [hdot, Complex.sq_norm, Complex.normSq_apply]
            simp [dotProduct, Fin.sum_univ_three]; ring
          have hu_bd := hu_lim_bdd z hz
          have hu_sq : (u_lim z) ^ 2 ≤ (4 * ‖z‖) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu_bd 2
          apply le_of_sq_le_sq _ (by positivity)
          have h16 : (4 * ‖z‖) ^ 2 = 16 * ‖z‖ ^ 2 := by ring
          have h25 : (5 * ‖z‖) ^ 2 = 25 * ‖z‖ ^ 2 := by ring
          have hnn : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
          linarith [hsq, hu_sq, h16, h25, hnn]
        have htri := norm_sub_norm_le x₀ (-coordinateToEuclidean (T_lim.symm ![z.re, z.im, u_lim z]))
        rw [sub_neg_eq_add, norm_neg] at htri
        change ‖x₀‖ - ‖coordinateToEuclidean (T_lim.symm ![z.re, z.im, u_lim z])‖ ≤ ‖y‖ at htri
        linarith [htri, hTinv_norm, hz_lt, hr₀_x₀]
      have hfar_ev : ∀ᶠ n in atTop, a n * B + 12 * r₁ ≤ ‖y‖ := by
        have hlim : Tendsto (fun n => a n * B) atTop (𝓝 0) := by simpa using shrinks.mul_const B
        have hlt := (tendsto_order.mp hlim).2 (‖x₀‖ / 4) (by positivity)
        filter_upwards [hlt] with n hn
        dsimp [r₁]; linarith [hy_norm_ge, hz_lt, hr₀_x₀]
      -- Compute the shifted center offset `w_off n` and vertical offset `c_z n` from `c_n := T_n (a n • s.position (p_n n))`!
      let c_n (n : ℕ) : Fin 3 → ℝ := T_n n (a n • s.position (p_n n))
      let w_off (n : ℕ) : ℂ := spatialGraphProjection 0 1 (c_n n)
      -- As `n → ∞` along `l`, `T_n n (WithLp.ofLp y) - c_n n → ![z.re, z.im, u_lim z]`!
      have hrel_lim : Tendsto (fun n => T_n n (WithLp.ofLp y) - c_n n) (l : Filter ℕ)
          (𝓝 ![z.re, z.im, u_lim z]) := by
        have hy_diff : WithLp.ofLp y - WithLp.ofLp x₀ = T_lim.symm ![z.re, z.im, u_lim z] := by
          ext i; simp [y, coordinateToEuclidean]
        have harg_lim : Tendsto (fun n => WithLp.ofLp y - a n • s.position (p_n n)) (l : Filter ℕ)
            (𝓝 (T_lim.symm ![z.re, z.im, u_lim z])) := by
          have hp_lim : Tendsto (fun n => a n • s.position (p_n n)) (l : Filter ℕ) (𝓝 (WithLp.ofLp x₀)) := by
            have h1 : Tendsto (fun n => a n • coordinateToEuclidean (s.position (p_n n))) (l : Filter ℕ) (𝓝 x₀) := by
              rw [Metric.tendsto_nhds]; intro γ hγ
              filter_upwards [hfiner hspec, hfiner ((tendsto_order.mp hη_zero).2 γ hγ)] with n hn hη
              exact hn.1.trans hη
            exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous.continuousAt.tendsto.comp h1
          have hsub := (tendsto_const_nhds (x := WithLp.ofLp y)).sub hp_lim
          rwa [hy_diff] at hsub
        have hT_apply : Tendsto (fun n => T_n n (WithLp.ofLp y - a n • s.position (p_n n))) (l : Filter ℕ)
            (𝓝 (T_lim (T_lim.symm ![z.re, z.im, u_lim z]))) := by
          have h1 := T_lim.continuous.continuousAt.tendsto.comp harg_lim
          have h2 : Tendsto (fun n => ((T_n n).toContinuousLinearMap - T_lim.toContinuousLinearMap)
              (WithLp.ofLp y - a n • s.position (p_n n))) (l : Filter ℕ) (𝓝 0) := by
            have hbdd : ∀ᶠ n in (l : Filter ℕ),
                ‖WithLp.ofLp y - a n • s.position (p_n n)‖ ≤ ‖T_lim.symm ![z.re, z.im, u_lim z]‖ + 1 := by
              filter_upwards [Metric.tendsto_nhds.mp harg_lim 1 zero_lt_one] with n hn
              rw [dist_eq_norm] at hn
              have := norm_sub_norm_le (WithLp.ofLp y - a n • s.position (p_n n)) (T_lim.symm ![z.re, z.im, u_lim z])
              linarith
            have hn0 : Tendsto (fun n => ‖((T_n n).toContinuousLinearMap - T_lim.toContinuousLinearMap)
                (WithLp.ofLp y - a n • s.position (p_n n))‖) (l : Filter ℕ) (𝓝 0) := by
              refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
                (by simpa using hT_sub_norm.mul_const (‖T_lim.symm ![z.re, z.im, u_lim z]‖ + 1))
              filter_upwards [hbdd] with n hn
              exact (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_left hn (norm_nonneg ((T_n n).toContinuousLinearMap - T_lim.toContinuousLinearMap)))
            exact tendsto_zero_iff_norm_tendsto_zero.mpr hn0
          simpa [sub_add_cancel] using h2.add h1
        rw [T_lim.apply_symm_apply] at hT_apply
        exact hT_apply.congr (fun n => by dsimp [c_n]; rw [map_sub])
      have hπ_rel : Tendsto (fun n => spatialGraphProjection 0 1 (T_n n (WithLp.ofLp y)) - w_off n)
          (l : Filter ℕ) (𝓝 z) := by
        have h1 := (spatialGraphProjection 0 1).continuous.continuousAt.tendsto.comp hrel_lim
        have hval : spatialGraphProjection 0 1 ![z.re, z.im, u_lim z] = z := by
          apply Complex.ext <;> simp [spatialGraphProjection]
        rw [hval] at h1
        exact h1.congr (fun n => by apply Complex.ext <;> simp [w_off, spatialGraphProjection])
      have hzc_rel : Tendsto (fun n => (T_n n (WithLp.ofLp y)) 2 - c_n n 2) (l : Filter ℕ) (𝓝 (u_lim z)) := by
        have h1 := (continuous_apply 2).continuousAt.tendsto.comp hrel_lim
        exact h1.congr (fun _ => rfl)
      -- Combine uniform convergence, `hπ_rel`, `hzc_rel`, `hfar_ev`, and `blowup y hy_S`!
      have hπ_near := Metric.tendsto_nhds.mp hπ_rel (‖z‖ / 24) (by positivity)
      have hzc_near := Metric.tendsto_nhds.mp hzc_rel (ε_OS * r₁ / 32) (by positivity)
      have hh1_near := hh1_unif (ε_OS * r₁ / 32) (by positivity)
      have hh2_near := hh2_unif (ε_OS * r₁ / 32) (by positivity)
      have hblow := hfiner (blowup y hy_S (ball y (ε_OS * r₁ / 4))
        (isOpen_ball.mem_nhds (mem_ball_self (by positivity))) (1 / r₁))
      have hev_all : ∀ᶠ n in (l : Filter ℕ), False := by
        filter_upwards [hfiner hspec, hfiner hbr_in, hfiner hh_lip, hfiner hfar_ev,
          hπ_near, hzc_near, hh1_near, hh2_near, hblow] with
          n hn hbr hlip hfar hπn hzcn hh1n hh2n ⟨q_bad, hq_ball, hq_curv⟩
        obtain ⟨_, _, _, _, _, hmg, hsep_pos, _⟩ := hn
        let π_n := fun v : Fin 3 → ℝ => spatialGraphProjection 0 1 (T_n n v)
        let Φ₁' (w' : ℂ) : s.carrier := Φ₁ n (w' - w_off n)
        let Φ₂' (w' : ℂ) : s.carrier := Φ₂ n (w' - w_off n)
        let g₁' (w' : ℂ) : ℝ := h₁ n (w' - w_off n) + c_n n 2
        let g₂' (w' : ℂ) : ℝ := h₂ n (w' - w_off n) + c_n n 2
        have hshift_in : ∀ w' ∈ ball (π_n (WithLp.ofLp y)) (12 * r₁), w' - w_off n ∈ K_z := by
          intro w' hw'
          rw [mem_closedBall]
          have hd1 : dist (w' - w_off n) (π_n (WithLp.ofLp y) - w_off n) < 12 * r₁ := by
            simpa [dist_eq_norm, mem_ball] using hw'
          have htri := dist_triangle (w' - w_off n) (π_n (WithLp.ofLp y) - w_off n) z
          dsimp [r₁] at hd1; linarith
        have hΦ₁'_cont : ContinuousOn Φ₁' (ball (π_n (WithLp.ofLp y)) (12 * r₁)) := by
          intro w' hw'
          have hw_ball : w' - w_off n ∈ ball z R_u := hKz_sub (hshift_in w' hw')
          have hlog_c : ContinuousAt (localBranchLog (θ_sheet n z)) (w' - w_off n) :=
            (localBranchLog_props hz_ne hRu_2 (hθ_sheet_exp n hz_ne) hw_ball).2.2.2.2.2.2.2.1.continuousAt
          have hsub_c : ContinuousAt (fun u : ℂ => u - w_off n) w' := continuousAt_id.sub continuousAt_const
          have hbr_tot : localBranchLog (θ_sheet n z) (w' - w_off n) ∈
              almostFlatLogRegion (ρ₁_n n) (ρ₂_n n) (α_n n) N_tot := by
            have h := (hbr _ hw_ball).1
            have hle : ((N_tot - 1 : ℕ) : ℝ) ≤ (N_tot : ℝ) := by exact_mod_cast Nat.sub_le N_tot 1
            have hpi := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
            exact ⟨h.1, h.2.1, h.2.2.1, lt_of_lt_of_le h.2.2.2 (by linarith)⟩
          have hopen : IsOpen (almostFlatLogRegion (ρ₁_n n) (ρ₂_n n) (α_n n) N_tot) := by
            have heq : almostFlatLogRegion (ρ₁_n n) (ρ₂_n n) (α_n n) N_tot =
                ({b : ℂ | Real.log (ρ₁_n n) < b.re} ∩ {b : ℂ | b.re < Real.log (ρ₂_n n)}) ∩
                ({b : ℂ | α_n n < b.im} ∩ {b : ℂ | b.im < α_n n + 2 * Real.pi * (N_tot : ℝ)}) := by
              ext b; simp [almostFlatLogRegion, and_assoc]
            rw [heq]
            exact ((isOpen_lt continuous_const Complex.continuous_re).inter
              (isOpen_lt Complex.continuous_re continuous_const)).inter
              ((isOpen_lt continuous_const Complex.continuous_im).inter
              (isOpen_lt Complex.continuous_im continuous_const))
          have hΨ_c : ContinuousAt (Ψ_n n) (localBranchLog (θ_sheet n z) (w' - w_off n)) :=
            hmg.continuous.continuousAt (hopen.mem_nhds hbr_tot)
          exact ((hΨ_c.comp hlog_c).comp (f := fun u : ℂ => u - w_off n) hsub_c).continuousWithinAt
        have hΦ₂'_cont : ContinuousOn Φ₂' (ball (π_n (WithLp.ofLp y)) (12 * r₁)) := by
          intro w' hw'
          have hw_ball : w' - w_off n ∈ ball z R_u := hKz_sub (hshift_in w' hw')
          have hθ2 : Complex.exp (((θ_sheet n z + 2 * Real.pi : ℝ) : ℂ) * I) = z / (‖z‖ : ℂ) := by
            rw [show ((θ_sheet n z + 2 * Real.pi : ℝ) : ℂ) * I =
                (θ_sheet n z : ℂ) * I + 2 * Real.pi * I by push_cast; ring,
              Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]; exact hθ_sheet_exp n hz_ne
          have hlog_c : ContinuousAt (localBranchLog (θ_sheet n z + 2 * Real.pi)) (w' - w_off n) :=
            (localBranchLog_props hz_ne hRu_2 hθ2 hw_ball).2.2.2.2.2.2.2.1.continuousAt
          have hsub_c : ContinuousAt (fun u : ℂ => u - w_off n) w' := continuousAt_id.sub continuousAt_const
          have hopen : IsOpen (almostFlatLogRegion (ρ₁_n n) (ρ₂_n n) (α_n n) N_tot) := by
            have heq : almostFlatLogRegion (ρ₁_n n) (ρ₂_n n) (α_n n) N_tot =
                ({b : ℂ | Real.log (ρ₁_n n) < b.re} ∩ {b : ℂ | b.re < Real.log (ρ₂_n n)}) ∩
                ({b : ℂ | α_n n < b.im} ∩ {b : ℂ | b.im < α_n n + 2 * Real.pi * (N_tot : ℝ)}) := by
              ext b; simp [almostFlatLogRegion, and_assoc]
            rw [heq]
            exact ((isOpen_lt continuous_const Complex.continuous_re).inter
              (isOpen_lt Complex.continuous_re continuous_const)).inter
              ((isOpen_lt continuous_const Complex.continuous_im).inter
              (isOpen_lt Complex.continuous_im continuous_const))
          have hΨ_c : ContinuousAt (Ψ_n n) (localBranchLog (θ_sheet n z + 2 * Real.pi) (w' - w_off n)) :=
            hmg.continuous.continuousAt (hopen.mem_nhds (hbr _ hw_ball).2)
          exact ((hΨ_c.comp hlog_c).comp (f := fun u : ℂ => u - w_off n) hsub_c).continuousWithinAt
        have hcurv_le := hcurv_two (a n) r₁ (positive n) hr₁_pos y hfar (T_n n) (hT_orth_all n)
          Φ₁' Φ₂' g₁' g₂' hΦ₁'_cont hΦ₂'_cont
          (fun w' hw' => ((hlip.1 _ (hKz_sub (hshift_in w' hw'))).1.comp w'
            (contDiffAt_id.sub contDiffAt_const)).add contDiffAt_const)
          (fun w' hw' => ((hlip.1 _ (hKz_sub (hshift_in w' hw'))).2.comp w'
            (contDiffAt_id.sub contDiffAt_const)).add contDiffAt_const)
          (fun w' hw' => by
            dsimp [g₁', g₂', h₁, h₂]
            rw [hlog_shift]
            have hpos := hsep_pos _ (hbr _ (hKz_sub (hshift_in w' hw'))).1
            change 0 < u_n n (localBranchLog (θ_sheet n z) (w' - w_off n) + logarithmicGraphStep) -
              u_n n (localBranchLog (θ_sheet n z) (w' - w_off n)) at hpos
            linarith)
          (fun w' hw' => by
            have hw_K := hshift_in w' hw'
            have hdu : |u_lim (w' - w_off n) - u_lim z| ≤ ε * (‖z‖ / 3) := by
              have h1 := hu_lip _ (hKz_sub hw_K) z (mem_ball_self (by dsimp [R_u]; positivity))
              have h2 : dist (w' - w_off n) z ≤ ‖z‖ / 3 := mem_closedBall.mp hw_K
              exact h1.trans (mul_le_mul_of_nonneg_left h2 hε_pos.le)
            have hdu_bd : ε * (‖z‖ / 3) ≤ ε_OS * r₁ / 32 := by
              have h1 := mul_le_mul_of_nonneg_right hε_le_OS (by positivity : 0 ≤ ‖z‖ / 3)
              dsimp [r₁]; linarith [h1, hz_pos]
            rw [Real.dist_eq] at hzcn
            have hzcn' : |u_lim z - ((T_n n (WithLp.ofLp y)) 2 - c_n n 2)| < ε_OS * r₁ / 32 := by
              rw [abs_sub_comm]; exact hzcn
            have hεr : 0 < ε_OS * r₁ := mul_pos hε_OS_pos hr₁_pos
            constructor
            · have htri1 := abs_sub_le (h₁ n (w' - w_off n)) (u_lim (w' - w_off n)) (u_lim z)
              have htri2 := abs_sub_le (h₁ n (w' - w_off n)) (u_lim z) ((T_n n (WithLp.ofLp y)) 2 - c_n n 2)
              have heq : g₁' w' - (T_n n (WithLp.ofLp y)) 2 =
                  h₁ n (w' - w_off n) - ((T_n n (WithLp.ofLp y)) 2 - c_n n 2) := by dsimp [g₁']; ring
              rw [heq]; linarith [hh1n _ hw_K, hdu, hdu_bd, hzcn', htri1, htri2, hεr]
            · have htri1 := abs_sub_le (h₂ n (w' - w_off n)) (u_lim (w' - w_off n)) (u_lim z)
              have htri2 := abs_sub_le (h₂ n (w' - w_off n)) (u_lim z) ((T_n n (WithLp.ofLp y)) 2 - c_n n 2)
              have heq : g₂' w' - (T_n n (WithLp.ofLp y)) 2 =
                  h₂ n (w' - w_off n) - ((T_n n (WithLp.ofLp y)) 2 - c_n n 2) := by dsimp [g₂']; ring
              rw [heq]; linarith [hh2n _ hw_K, hdu, hdu_bd, hzcn', htri1, htri2, hεr])
          (fun w' hw' => by
            have hw_ball := hKz_sub (hshift_in w' hw')
            have hexp1 := (localBranchLog_props hz_ne hRu_2 (hθ_sheet_exp n hz_ne) hw_ball).2.2.2.2.1
            have hθ2 : Complex.exp (((θ_sheet n z + 2 * Real.pi : ℝ) : ℂ) * I) = z / (‖z‖ : ℂ) := by
              rw [show ((θ_sheet n z + 2 * Real.pi : ℝ) : ℂ) * I =
                  (θ_sheet n z : ℂ) * I + 2 * Real.pi * I by push_cast; ring,
                Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]; exact hθ_sheet_exp n hz_ne
            have hexp2 := (localBranchLog_props hz_ne hRu_2 hθ2 hw_ball).2.2.2.2.1
            have hbr_tot1 : localBranchLog (θ_sheet n z) (w' - w_off n) ∈
                almostFlatLogRegion (ρ₁_n n) (ρ₂_n n) (α_n n) N_tot := by
              have h := (hbr _ hw_ball).1
              have hle : ((N_tot - 1 : ℕ) : ℝ) ≤ (N_tot : ℝ) := by exact_mod_cast Nat.sub_le N_tot 1
              have hpi := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
              exact ⟨h.1, h.2.1, h.2.2.1, lt_of_lt_of_le h.2.2.2 (by linarith)⟩
            have hgr1 := hmg.graph _ hbr_tot1
            have hgr2 := hmg.graph _ (hbr _ hw_ball).2
            rw [map_sub] at hgr1 hgr2
            constructor
            · have h1 := eq_add_of_sub_eq' hgr1
              change T_n n (a n • s.position (Φ₁' w')) = ![w'.re, w'.im, g₁' w']
              rw [h1]; dsimp only [logarithmicGraph]; rw [hexp1]
              ext i; fin_cases i <;>
                (simp [c_n, w_off, spatialGraphProjection, g₁', h₁]; try ring)
            · have h2 := eq_add_of_sub_eq' hgr2
              change T_n n (a n • s.position (Φ₂' w')) = ![w'.re, w'.im, g₂' w']
              rw [h2]; dsimp only [logarithmicGraph]; rw [hexp2]
              ext i; fin_cases i <;>
                (simp [c_n, w_off, spatialGraphProjection, g₂', h₂]; try ring))
          q_bad (mem_ball.mp hq_ball)
        linarith
      exact hev_all.exists.choose_spec
    have hsheets_ev : ∀ᶠ n in atTop,
        ContinuousOn (Φ₁ n) (ball z (‖z‖ / 3)) ∧
        ContinuousOn (Φ₂ n) (ball z (‖z‖ / 3)) ∧
        ∀ w ∈ ball z (‖z‖ / 3),
          ContDiffAt ℝ ∞ (h₁ n) w ∧ ContDiffAt ℝ ∞ (h₂ n) w ∧
          h₁ n w < h₂ n w ∧
          T_n n (a n • s.position (Φ₁ n w) - a n • s.position (p_n n)) = ![w.re, w.im, h₁ n w] ∧
          T_n n (a n • s.position (Φ₂ n w) - a n • s.position (p_n n)) = ![w.re, w.im, h₂ n w] := by
      filter_upwards [hspec, hbr_in, hh_lip] with n hn hbr hlip
      obtain ⟨_, _, _, _, _, hmg, hsep_pos, _⟩ := hn
      have hopen : IsOpen (almostFlatLogRegion (ρ₁_n n) (ρ₂_n n) (α_n n) N_tot) := by
        have heq : almostFlatLogRegion (ρ₁_n n) (ρ₂_n n) (α_n n) N_tot =
            ({b : ℂ | Real.log (ρ₁_n n) < b.re} ∩ {b : ℂ | b.re < Real.log (ρ₂_n n)}) ∩
            ({b : ℂ | α_n n < b.im} ∩ {b : ℂ | b.im < α_n n + 2 * Real.pi * (N_tot : ℝ)}) := by
          ext b; simp [almostFlatLogRegion, and_assoc]
        rw [heq]
        exact ((isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt Complex.continuous_re continuous_const)).inter
          ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const))
      have hsub_Ru : ball z (‖z‖ / 3) ⊆ ball z R_u := ball_subset_ball (by dsimp [R_u]; linarith)
      have hθ2 : Complex.exp (((θ_sheet n z + 2 * Real.pi : ℝ) : ℂ) * I) = z / (‖z‖ : ℂ) := by
        rw [show ((θ_sheet n z + 2 * Real.pi : ℝ) : ℂ) * I =
            (θ_sheet n z : ℂ) * I + 2 * Real.pi * I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]; exact hθ_sheet_exp n hz_ne
      have hbr_tot1 : ∀ w ∈ ball z R_u,
          localBranchLog (θ_sheet n z) w ∈ almostFlatLogRegion (ρ₁_n n) (ρ₂_n n) (α_n n) N_tot := by
        intro w hw
        have h := (hbr w hw).1
        have hle : ((N_tot - 1 : ℕ) : ℝ) ≤ (N_tot : ℝ) := by exact_mod_cast Nat.sub_le N_tot 1
        have hpi := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        exact ⟨h.1, h.2.1, h.2.2.1, lt_of_lt_of_le h.2.2.2 (by linarith)⟩
      refine ⟨?_, ?_, ?_⟩
      · intro w hw
        have hw' := hsub_Ru hw
        have hlog_c := (localBranchLog_props hz_ne hRu_2 (hθ_sheet_exp n hz_ne) hw').2.2.2.2.2.2.2.1.continuousAt
        have hΨ_c := hmg.continuous.continuousAt (hopen.mem_nhds (hbr_tot1 w hw'))
        exact (hΨ_c.comp hlog_c).continuousWithinAt
      · intro w hw
        have hw' := hsub_Ru hw
        have hlog_c := (localBranchLog_props hz_ne hRu_2 hθ2 hw').2.2.2.2.2.2.2.1.continuousAt
        have hΨ_c := hmg.continuous.continuousAt (hopen.mem_nhds (hbr w hw').2)
        exact (hΨ_c.comp hlog_c).continuousWithinAt
      · intro w hw
        have hw' := hsub_Ru hw
        have hexp1 := (localBranchLog_props hz_ne hRu_2 (hθ_sheet_exp n hz_ne) hw').2.2.2.2.1
        have hexp2 := (localBranchLog_props hz_ne hRu_2 hθ2 hw').2.2.2.2.1
        have hpos : 0 < h₂ n w - h₁ n w := by
          dsimp [h₁, h₂]; rw [hlog_shift]; exact hsep_pos _ (hbr w hw').1
        have hgr1 := hmg.graph _ (hbr_tot1 w hw')
        have hgr2 := hmg.graph _ (hbr w hw').2
        refine ⟨(hlip.1 w hw').1, (hlip.1 w hw').2, by linarith, ?_, ?_⟩
        · rw [show Φ₁ n w = Ψ_n n (localBranchLog (θ_sheet n z) w) from rfl, hgr1]
          ext i; fin_cases i <;> simp [logarithmicGraph, hexp1, h₁]
        · rw [show Φ₂ n w = Ψ_n n (localBranchLog (θ_sheet n z + 2 * Real.pi) w) from rfl, hgr2]
          ext i; fin_cases i <;> simp [logarithmicGraph, hexp2, h₂]
    refine ⟨fun w₁ hw₁ w₂ hw₂ => hu_lip w₁ (ball_subset_ball (by dsimp [R_u]; linarith) hw₁)
      w₂ (ball_subset_ball (by dsimp [R_u]; linarith) hw₂), ⟨hy_L, hy_not_S⟩,
      Φ₁, Φ₂, h₁, h₂, hsheets_ev, ?_⟩
    intro δ hδ
    filter_upwards [hh1_unif δ hδ, hh2_unif δ hδ] with n h1 h2 w hw
    exact ⟨h1 w hw, h2 w hw⟩
  refine ⟨r₀, T_lim, u_lim, T_n, p_n, hr₀_pos, scaleLower, hr₀_x₀, hT_lim_orth, hT_orth_all,
    hT_norm_lim, hp_lim_all, hu_lim_bdd, ?_⟩
  intro z hz
  obtain ⟨hlip, hy, hsheets⟩ := hlocal_sheet z hz
  exact ⟨fun w₁ hw₁ w₂ hw₂ => (hlip w₁ hw₁ w₂ hw₂).trans (mul_le_mul_of_nonneg_right hε_le_100 dist_nonneg),
    hy, hsheets⟩

/-- Limit graph and ordered approximating sheets at one singular point. -/
theorem paper_singular_blowdown_punctured_limit_graph_with_sheets
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (s : PaperSurface)
    (a : ℕ → ℝ) (positive : ∀ n, 0 < a n) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3}
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ p : s.carrier,
      a n • coordinateToEuclidean (s.position p) ∉ V)
    {x₀ : E3} (hx₀_S : x₀ ∈ S) (hx₀_ne : x₀ ≠ 0) :
    ∃ (r₀ : ℝ) (T_lim : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (u_lim : ℂ → ℝ)
      (T_n : ℕ → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (p_n : ℕ → s.carrier),
      0 < r₀ ∧ r₀ ≤ ‖x₀‖ / 32 ∧
      (∀ u v, T_lim u ⬝ᵥ T_lim v = u ⬝ᵥ v) ∧
      (∀ n u v, T_n n u ⬝ᵥ T_n n v = u ⬝ᵥ v) ∧
      Tendsto (fun n => (T_n n).toContinuousLinearMap) (l : Filter ℕ) (𝓝 T_lim.toContinuousLinearMap) ∧
      Tendsto (fun n => a n • coordinateToEuclidean (s.position (p_n n))) (l : Filter ℕ) (𝓝 x₀) ∧
      (∀ w ∈ ball (0 : ℂ) r₀ \ {0}, |u_lim w| ≤ 4 * ‖w‖) ∧
      (∀ z ∈ ball (0 : ℂ) r₀ \ {0},
        (∀ w₁ ∈ ball z (‖z‖ / 3), ∀ w₂ ∈ ball z (‖z‖ / 3),
          |u_lim w₁ - u_lim w₂| ≤ (1 / 100 : ℝ) * dist w₁ w₂) ∧
        x₀ + coordinateToEuclidean (T_lim.symm ![z.re, z.im, u_lim z]) ∈ L \ S ∧
        ∃ (Φ₁ Φ₂ : ℕ → ℂ → s.carrier) (h₁ h₂ : ℕ → ℂ → ℝ),
          (∀ᶠ n in atTop,
            ContinuousOn (Φ₁ n) (ball z (‖z‖ / 3)) ∧
            ContinuousOn (Φ₂ n) (ball z (‖z‖ / 3)) ∧
            ∀ w ∈ ball z (‖z‖ / 3),
              ContDiffAt ℝ ∞ (h₁ n) w ∧ ContDiffAt ℝ ∞ (h₂ n) w ∧
              h₁ n w < h₂ n w ∧
              T_n n (a n • s.position (Φ₁ n w) - a n • s.position (p_n n)) = ![w.re, w.im, h₁ n w] ∧
              T_n n (a n • s.position (Φ₂ n w) - a n • s.position (p_n n)) = ![w.re, w.im, h₂ n w]) ∧
          (∀ δ : ℝ, 0 < δ → ∀ᶠ n in (l : Filter ℕ), ∀ w ∈ closedBall z (‖z‖ / 3),
            |h₁ n w - u_lim w| < δ ∧ |h₂ n w - u_lim w| < δ)) := by
  obtain ⟨c,_,allPoints⟩ := paper_uniform_punctured_singular_graph_with_sheets cm s a positive shrinks hfiner blowup outside
  obtain ⟨r,T,u,Tn,pn,rp,_,rest⟩ := allPoints hx₀_S hx₀_ne
  exact ⟨r,T,u,Tn,pn,rp,rest⟩

/-- **Track A2-3b Main Theorem**: given `OneSidedEmbeddedMinimalDiskEstimate` (CM IV Theorem 0.2),
at EVERY nonzero blowdown singular point `x₀ ∈ S \ {0}` of a `PaperSurface`, there exist:
- a radius `r₀ > 0` (`r₀ ≤ ‖x₀‖ / 32`),
- an orthogonal frame `T_lim : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)`,
- a `1/100`-Lipschitz function `u_lim : ℂ → ℝ` with `|u_lim w| ≤ 4 * ‖w‖` on `ball 0 r₀ \ {0}`,
such that EVERY punctured-disk point
`y(w) := x₀ + coordinateToEuclidean (T_lim.symm ![w.re, w.im, u_lim w])`
(`w ∈ ball 0 r₀ \ {0}`) lies in the **regular** blowdown set `L \ S`! -/
theorem paper_singular_blowdown_punctured_limit_graph
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (s : PaperSurface)
    (a : ℕ → ℝ) (positive : ∀ n, 0 < a n) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3}
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ p : s.carrier,
      a n • coordinateToEuclidean (s.position p) ∉ V)
    {x₀ : E3} (hx₀_S : x₀ ∈ S) (hx₀_ne : x₀ ≠ 0) :
    ∃ (r₀ : ℝ) (T_lim : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (u_lim : ℂ → ℝ),
      0 < r₀ ∧ r₀ ≤ ‖x₀‖ / 32 ∧
      (∀ u v, T_lim u ⬝ᵥ T_lim v = u ⬝ᵥ v) ∧
      (∀ w ∈ ball (0 : ℂ) r₀ \ {0}, |u_lim w| ≤ 4 * ‖w‖) ∧
      (∀ z ∈ ball (0 : ℂ) r₀ \ {0},
        ∀ w₁ ∈ ball z (‖z‖ / 3), ∀ w₂ ∈ ball z (‖z‖ / 3),
          |u_lim w₁ - u_lim w₂| ≤ (1 / 100 : ℝ) * dist w₁ w₂) ∧
      (∀ w ∈ ball (0 : ℂ) r₀ \ {0},
        x₀ + coordinateToEuclidean (T_lim.symm ![w.re, w.im, u_lim w]) ∈ L \ S) := by
  obtain ⟨r₀, T_lim, u_lim, _, _, hr₀, hr₀x, hT, _, _, _, hbdd, hloc⟩ :=
    paper_singular_blowdown_punctured_limit_graph_with_sheets cm s a positive shrinks hfiner
      blowup outside hx₀_S hx₀_ne
  exact ⟨r₀, T_lim, u_lim, hr₀, hr₀x, hT, hbdd,
    fun z hz => (hloc z hz).1, fun w hw => (hloc w hw).2.1⟩

end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.paper_uniform_punctured_singular_graph_with_sheets
