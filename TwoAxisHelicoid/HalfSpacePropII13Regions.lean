import TwoAxisHelicoid.HalfSpaceOtherHalfComplete
import TwoAxisHelicoid.PaperOneSidedSlabBarrier
import TwoAxisHelicoid.ThinSlabPropII13Regions

/-!
# Half-Space CM IV Proposition II.1.3 Regions Bundle (`halfSpace_propII13_regions`)

Replaces the two-sided slab hypothesis `|Y q 2| ≤ β₀ * r` in `ThinSlabPropII13Normal`,
`ThinSlabPropII13OtherHalfSheet`, `ThinSlabPropII13DoubleSpiral`, and `ThinSlabPropII13Regions`
with the pure one-sided half-space hypothesis `∀ q ∈ closure V, 0 ≤ Y q 2` plus the
single-point base height bound `Y y 2 ≤ halfSpacePropII13Beta C₂ * R_loc`.

Because every vertical disk in `B_{2r}(0)` automatically satisfies `d : ThinSlabVerticalDisk M Y V r 2`,
this module reuses ALL prebuilt `.olean` downstream machinery directly:
* `thinSlab_propII13_double_spiral_of_sheet`
* `thinSlab_propII13_disk_base`
* `thinSlab_propII13_disk_split`
* `thinSlab_intrinsic_ball_in_U_low` / `U_high`
* `thinSlab_frontier_U_low_sub` / `U_high_sub`
* `thinSlab_below_graph_ambient`
* `thinSlab_bottom_seam_in_SigmaMinus`
producing the exact `ThinSlabRegionsBundle d g` needed for half-space nesting and stacking!
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Universal Half-Space Prop II.1.3 Constants -/

/-- Universal tilt tolerance satisfying both `otherHalfLemmaBTiltMax` and
`2 * ρstar * tilt ≤ otherHalfLemmaBHMax ρstar / 8`. -/
def halfSpacePropII13TiltMax : ℝ :=
  min otherHalfLemmaBTiltMax (otherHalfLemmaBHMax 1 / 16)

theorem halfSpacePropII13TiltMax_pos : 0 < halfSpacePropII13TiltMax :=
  lt_min (by unfold otherHalfLemmaBTiltMax; norm_num)
    (div_pos (otherHalfLemmaBHMax_pos zero_lt_one) (by norm_num))

/-- Universal slope tolerance `ε₀` for half-space CM IV Proposition II.1.3. -/
def halfSpacePropII13Eps0 (d₂ : ℝ) : ℝ :=
  min (thinSlabPropII13Eps0 d₂) (halfSpacePropII13TiltMax / (40 * Real.pi))

theorem halfSpacePropII13Eps0_pos {d₂ : ℝ} (hd₂ : 0 < d₂) : 0 < halfSpacePropII13Eps0 d₂ := by
  unfold halfSpacePropII13Eps0
  exact lt_min (thinSlabPropII13Eps0_pos hd₂)
    (div_pos halfSpacePropII13TiltMax_pos (by positivity))

/-- Universal scale separation constant `C₀` for half-space CM IV Proposition II.1.3. -/
def halfSpacePropII13C0 : ℝ :=
  max thinSlabPropII13C0
    (max (256 * otherHalfCs / otherHalfLemmaBHMax 1)
      (max (256 / otherHalfLemmaBHMax 1) (64 / halfSpacePropII13TiltMax)))

theorem halfSpacePropII13C0_ge_thinSlab : thinSlabPropII13C0 ≤ halfSpacePropII13C0 :=
  le_max_left _ _

theorem halfSpacePropII13C0_ge_100 : 100 ≤ halfSpacePropII13C0 :=
  thinSlabPropII13C0_ge_100.trans halfSpacePropII13C0_ge_thinSlab

/-- Universal base-height ratio `β_II13(C₂)` for half-space CM IV Proposition II.1.3. -/
def halfSpacePropII13Beta (C₂ : ℝ) : ℝ :=
  min (thinSlabPropII13Beta C₂)
    (min (otherHalfLemmaBHMax 1 / (64 * C₂)) (halfSpacePropII13TiltMax / (40 * C₂)))

theorem halfSpacePropII13Beta_pos {C₂ : ℝ} (hC₂ : 0 < C₂) : 0 < halfSpacePropII13Beta C₂ := by
  unfold halfSpacePropII13Beta
  exact lt_min (thinSlabPropII13Beta_pos hC₂)
    (lt_min (div_pos (otherHalfLemmaBHMax_pos zero_lt_one) (by positivity))
      (div_pos halfSpacePropII13TiltMax_pos (by positivity)))

private theorem otherHalfLemmaBHMax_scale (ρstar : ℝ) :
    otherHalfLemmaBHMax ρstar = otherHalfLemmaBHMax 1 * ρstar := by
  unfold otherHalfLemmaBHMax otherHalfLemmaBRg otherHalfLemmaBRs
  ring

private theorem exp_one_eighth_lt_eight_sevenths' : Real.exp (1 / 8 : ℝ) < 8 / 7 := by
  have h8 : Real.exp (1 / 8 : ℝ) ^ 8 < (8 / 7 : ℝ) ^ 8 := by
    rw [← Real.exp_nat_mul]
    have hmul : ((8 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 := by norm_num
    rw [hmul]
    have he := Real.exp_one_lt_d9
    linarith only [he, show (2.7182818286 : ℝ) < (8 / 7 : ℝ) ^ 8 by norm_num]
  by_contra hge; push Not at hge
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8 / 7) hge 8
  linarith only [h8, hpow]

/-! ## 2. Half-Space Sign Normalization, Height Bounds, and Tilted Half-Space Data -/

theorem halfSpace_pairGraph_sign_norm_and_bounds
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    (hHS : ∀ q ∈ closure V, 0 ≤ Y q 2)
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hR_pos : 0 < R_loc) (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000)
    (hε_epsS : ε ≤ otherHalfEpsS / 100)
    (hε_tilt : ε ≤ halfSpacePropII13TiltMax / (40 * Real.pi))
    (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100)
    (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * halfSpacePropII13C0 * s < R_loc)
    (hy_h : Y y 2 ≤ halfSpacePropII13Beta C₂ * R_loc)
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃) :
    ∃ (L_norm : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (u_norm : ℂ → ℝ) (flipped : Bool),
      (∀ a b, L_norm a ⬝ᵥ L_norm b = a ⬝ᵥ b) ∧
      ((flipped = false ∧ L_norm = g.T ∧ u_norm = g.u) ∨
       (flipped = true ∧ L_norm = g.T.trans utsMgHeightFlip ∧ u_norm = fun w => -g.u w)) ∧
      AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) L_norm
        g.Ψ u_norm (s / 4) (R_loc / (2 * C₂)) g.α N ε ∧
      (∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
        w + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N →
        u_norm (w + logarithmicGraphStep) < u_norm w) ∧
      (∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
        |u_norm ((Real.log s : ℂ) + (θ : ℂ) * I)| ≤ (175 / 100 : ℝ) * s) ∧
      (∀ ρ ∈ Icc (3 * s / 4) (3 * s), ∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
        |u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I)| ≤ (176 / 100 : ℝ) * s) ∧
      (∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
        (21 / 32 : ℝ) * s ≤ Real.exp w.re → |u_norm w| ≤ 3 * Real.exp w.re) ∧
      (∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
        4 * s ≤ Real.exp w.re → |u_norm w| ≤ Real.exp w.re) ∧
      (∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
        ∀ ρ₁ ∈ Ioo (s / 4) (R_loc / (2 * C₂)), ∀ ρ₂ ∈ Ioo (s / 4) (R_loc / (2 * C₂)),
          |u_norm ((Real.log ρ₁ : ℂ) + (θ : ℂ) * I) - u_norm ((Real.log ρ₂ : ℂ) + (θ : ℂ) * I)| ≤
            ε * |ρ₁ - ρ₂|) ∧
      OtherHalfTwoValuedGraph (4 * s)
        (((g.α + Real.pi / 2) + (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) - Real.pi / 2)) / 2 - Real.pi)
        (fun x => u_norm ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)) ∧
      (∃ (V_s c_s : 𝔼),
        ‖V_s‖ = 1 ∧
        ‖verticalUnit - V_s‖ ≤ halfSpacePropII13TiltMax ∧
        |⟪V_s, c_s⟫| = Y y 2 ∧
        ((∀ q ∈ V, 0 ≤ ⟪V_s, coordinateToEuclidean (L_norm (Y q - Y y)) - c_s⟫) ∨
         (∀ q ∈ V, ⟪V_s, coordinateToEuclidean (L_norm (Y q - Y y)) - c_s⟫ ≤ 0))) := by
  classical
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * halfSpacePropII13C0 * s :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left halfSpacePropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  let r_in_ext : ℝ := (21 / 32 : ℝ) * s
  let φ_a : ℝ := g.α + Real.pi / 2
  let φ_b : ℝ := g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) - Real.pi / 2
  -- Step 1: Constant-sign sheet separation and sign normalization `(L_norm, u_norm)`.
  let R_ov : Set ℂ := almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α (N - 1)
  have hstep_re : ∀ w : ℂ, (w + logarithmicGraphStep).re = w.re := fun w => by
    simp [logarithmicGraphStep]
  have hstep_im : ∀ w : ℂ, (w + logarithmicGraphStep).im = w.im + 2 * Real.pi := fun w => by
    simp [logarithmicGraphStep]
  have hR_ov_sub : ∀ w ∈ R_ov,
      w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N ∧
      w + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
    intro w hw
    have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
    refine ⟨⟨hw.1, hw.2.1, hw.2.2.1, by nlinarith only [hw.2.2.2, hN1, Real.pi_pos]⟩, ?_⟩
    refine ⟨by rw [hstep_re]; exact hw.1,
            by rw [hstep_re]; exact hw.2.1,
            by rw [hstep_im]; linarith only [hw.2.2.1, Real.pi_pos],
            by rw [hstep_im]; nlinarith only [hw.2.2.2, hN1, Real.pi_pos]⟩
  have hsep_ne : ∀ w ∈ R_ov, sublinearSepSeparation g.u w ≠ 0 := by
    intro w hw h0
    have hmem := hR_ov_sub w hw
    have hu_eq : g.u (w + logarithmicGraphStep) = g.u w := sub_eq_zero.mp h0
    have hT_eq : g.T (Y (g.Ψ (w + logarithmicGraphStep)) - Y y) = g.T (Y (g.Ψ w) - Y y) := by
      rw [g.mg.graph _ hmem.2, g.mg.graph _ hmem.1]
      ext j; fin_cases j
      · simp [logarithmicGraph, logarithmicGraphStep, Complex.exp_add, Complex.exp_two_pi_mul_I]
      · simp [logarithmicGraph, logarithmicGraphStep, Complex.exp_add, Complex.exp_two_pi_mul_I]
      · simp [logarithmicGraph, hu_eq]
    have hY_eq : Y (g.Ψ (w + logarithmicGraphStep)) = Y (g.Ψ w) :=
      sub_left_inj.mp (g.T.injective hT_eq)
    have hΨ_eq : g.Ψ (w + logarithmicGraphStep) = g.Ψ w := d.closedEmbedding.injective hY_eq
    have hw_eq : w + logarithmicGraphStep = w := g.injOn hmem.2 hmem.1 hΨ_eq
    have hstep0 : logarithmicGraphStep = 0 := add_left_cancel (a := w) (by simpa using hw_eq)
    have him := congrArg Complex.im hstep0
    simp [logarithmicGraphStep] at him
  have hR_ov_conv : Convex ℝ R_ov := by
    have hgt : ∀ {a b x y L : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → L < x → L < y → L < a * x + b * y := by
      intro a b x y L ha hb hab hx hy
      by_cases ha0 : a = 0
      · subst ha0; simp at hab; subst hab; simpa using hy
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h1 : a * L < a * x := mul_lt_mul_of_pos_left hx ha_pos
        have h2 : b * L ≤ b * y := mul_le_mul_of_nonneg_left hy.le hb
        have h3 : L = a * L + b * L := by linear_combination -L * hab
        linarith only [h1, h2, h3]
    have hlt : ∀ {a b x y U : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → x < U → y < U → a * x + b * y < U := by
      intro a b x y U ha hb hab hx hy
      have h := hgt ha hb hab (show -U < -x by linarith only [hx]) (show -U < -y by linarith only [hy])
      linarith only [h]
    intro x hx z hz a b ha hb hab
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]; exact hgt ha hb hab hx.1 hz.1
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]; exact hlt ha hb hab hx.2.1 hz.2.1
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]; exact hgt ha hb hab hx.2.2.1 hz.2.2.1
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]; exact hlt ha hb hab hx.2.2.2 hz.2.2.2
  have hsep_cont : ContinuousOn (sublinearSepSeparation g.u) R_ov := by
    intro w hw
    have hmem := hR_ov_sub w hw
    have h1 : ContinuousAt (fun z => g.u (z + logarithmicGraphStep)) w :=
      ContinuousAt.comp ((g.mg.smooth _ hmem.2).continuousAt) (continuousAt_id.add continuousAt_const)
    have h2 : ContinuousAt g.u w := (g.mg.smooth _ hmem.1).continuousAt
    exact (h1.sub h2).continuousWithinAt
  let w_ref : ℂ := (Real.log s : ℂ) + ((g.α + Real.pi : ℝ) : ℂ) * I
  have hw_ref : w_ref ∈ R_ov := by
    have hN1 : (23 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 23 ≤ N - 1 by omega)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [w_ref]
    · exact Real.log_lt_log (by positivity) (by linarith only [hs_pos])
    · exact Real.log_lt_log hs_pos (by linarith only [hs_out, hs_pos])
    · exact Real.pi_pos
    · nlinarith only [hN1, Real.pi_pos]
  have hsep_const_sign :
      (∀ w ∈ R_ov, sublinearSepSeparation g.u w < 0) ∨
      (∀ w ∈ R_ov, 0 < sublinearSepSeparation g.u w) := by
    have hconn := hR_ov_conv.isPreconnected.image _ hsep_cont
    rcases lt_or_gt_of_ne (hsep_ne w_ref hw_ref) with hneg | hpos
    · left; intro w hw
      by_contra hge; push Not at hge
      have h0 : (0 : ℝ) ∈ sublinearSepSeparation g.u '' R_ov :=
        hconn.Icc_subset ⟨w_ref, hw_ref, rfl⟩ ⟨w, hw, rfl⟩ ⟨hneg.le, hge⟩
      obtain ⟨z, hz, hz0⟩ := h0; exact hsep_ne z hz hz0
    · right; intro w hw
      by_contra hle; push Not at hle
      have h0 : (0 : ℝ) ∈ sublinearSepSeparation g.u '' R_ov :=
        hconn.Icc_subset ⟨w, hw, rfl⟩ ⟨w_ref, hw_ref, rfl⟩ ⟨hle, hpos.le⟩
      obtain ⟨z, hz, hz0⟩ := h0; exact hsep_ne z hz hz0
  let flipped : Bool := decide (0 < sublinearSepSeparation g.u w_ref)
  let L_norm : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    if flipped then g.T.trans utsMgHeightFlip else g.T
  let u_norm : ℂ → ℝ := if flipped then (fun w => -g.u w) else g.u
  have hchoice : (flipped = false ∧ L_norm = g.T ∧ u_norm = g.u) ∨
      (flipped = true ∧ L_norm = g.T.trans utsMgHeightFlip ∧ u_norm = fun w => -g.u w) := by
    cases hf : flipped
    · left; exact ⟨rfl, by simp [L_norm, hf], by simp [u_norm, hf]⟩
    · right; exact ⟨rfl, by simp [L_norm, hf], by simp [u_norm, hf]⟩
  have hmg_norm : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) L_norm
      g.Ψ u_norm (s / 4) (R_loc / (2 * C₂)) g.α N ε := by
    rcases hchoice with ⟨_, hL, hu⟩ | ⟨_, hL, hu⟩
    · rw [hL, hu]; exact g.mg
    · rw [hL, hu]; exact almostFlatMultigraph_flip_sign g.mg
  have hL_orth : ∀ a b, L_norm a ⬝ᵥ L_norm b = a ⬝ᵥ b := hmg_norm.orthogonal
  have hsep_norm : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
      w + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N →
      u_norm (w + logarithmicGraphStep) < u_norm w := by
    intro w hw hw_step
    have hw_ov : w ∈ R_ov := by
      have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
      refine ⟨hw.1, hw.2.1, hw.2.2.1, ?_⟩
      have him := hw_step.2.2.2
      rw [hstep_im] at him
      nlinarith only [him, hN1, Real.pi_pos]
    rcases hchoice with ⟨hff, _, hu_eq⟩ | ⟨hft, _, hu_eq⟩
    · have hnot : ¬ (0 < sublinearSepSeparation g.u w_ref) := by simpa [flipped] using hff
      rcases hsep_const_sign with hall_neg | hall_pos
      · rw [hu_eq]; exact sub_neg.mp (hall_neg w hw_ov)
      · exact (hnot (hall_pos w_ref hw_ref)).elim
    · have hpos : 0 < sublinearSepSeparation g.u w_ref := by simpa [flipped] using hft
      rcases hsep_const_sign with hall_neg | hall_pos
      · linarith only [hpos, hall_neg w_ref hw_ref]
      · rw [hu_eq]; dsimp; linarith only [sub_pos.mp (hall_pos w hw_ov)]
  -- Step 2: Polar Lipschitz bounds from `Paper.almostFlatMultigraph_radial_oscillation` & angular oscillation.
  have hrad_lip : ∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
      ∀ ρ₁ ∈ Ioo (s / 4) (R_loc / (2 * C₂)), ∀ ρ₂ ∈ Ioo (s / 4) (R_loc / (2 * C₂)),
        |u_norm ((Real.log ρ₁ : ℂ) + (θ : ℂ) * I) - u_norm ((Real.log ρ₂ : ℂ) + (θ : ℂ) * I)| ≤
          ε * |ρ₁ - ρ₂| := by
    intro θ hθ ρ₁ hρ₁ ρ₂ hρ₂
    have hρ₁_pos : 0 < ρ₁ := (by positivity : (0 : ℝ) < s / 4).trans hρ₁.1
    have hρ₂_pos : 0 < ρ₂ := (by positivity : (0 : ℝ) < s / 4).trans hρ₂.1
    wlog hle : ρ₁ ≤ ρ₂ generalizing ρ₁ ρ₂
    · rw [abs_sub_comm, abs_sub_comm ρ₁ ρ₂]
      exact this ρ₂ hρ₂ ρ₁ hρ₁ hρ₂_pos hρ₁_pos (le_of_not_ge hle)
    have hm1 : (⟨Real.log ρ₁, θ⟩ : ℂ) ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
      ⟨Real.log_lt_log (by positivity) hρ₁.1, Real.log_lt_log hρ₁_pos hρ₁.2, hθ.1, hθ.2⟩
    have hm2 : (⟨Real.log ρ₂, θ⟩ : ℂ) ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
      ⟨Real.log_lt_log (by positivity) hρ₂.1, Real.log_lt_log hρ₂_pos hρ₂.2, hθ.1, hθ.2⟩
    have hosc := Paper.almostFlatMultigraph_radial_oscillation hε_pos.le hmg_norm
      (Real.log_le_log hρ₁_pos hle) hm1 hm2
    rw [Real.exp_log hρ₁_pos, Real.exp_log hρ₂_pos] at hosc
    have heq1 : (Real.log ρ₁ : ℂ) + (θ : ℂ) * I = ⟨Real.log ρ₁, θ⟩ := by apply Complex.ext <;> simp
    have heq2 : (Real.log ρ₂ : ℂ) + (θ : ℂ) * I = ⟨Real.log ρ₂, θ⟩ := by apply Complex.ext <;> simp
    rw [heq1, heq2, abs_sub_comm, abs_sub_comm ρ₁ ρ₂, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hosc
  have hang_lip : ∀ ρ ∈ Ioo (s / 4) (R_loc / (2 * C₂)),
      ∀ θ₁ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
      ∀ θ₂ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
        |u_norm ((Real.log ρ : ℂ) + (θ₁ : ℂ) * I) - u_norm ((Real.log ρ : ℂ) + (θ₂ : ℂ) * I)| ≤
          ε * ρ * |θ₁ - θ₂| := by
    intro ρ hρ θ₁ hθ₁ θ₂ hθ₂
    have hρ_pos : 0 < ρ := (by positivity : (0 : ℝ) < s / 4).trans hρ.1
    wlog hle : θ₁ ≤ θ₂ generalizing θ₁ θ₂
    · rw [abs_sub_comm, abs_sub_comm θ₁ θ₂]
      exact this θ₂ hθ₂ θ₁ hθ₁ (le_of_not_ge hle)
    have hm1 : (⟨Real.log ρ, θ₁⟩ : ℂ) ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
      ⟨Real.log_lt_log (by positivity) hρ.1, Real.log_lt_log hρ_pos hρ.2, hθ₁.1, hθ₁.2⟩
    have hm2 : (⟨Real.log ρ, θ₂⟩ : ℂ) ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
      ⟨Real.log_lt_log (by positivity) hρ.1, Real.log_lt_log hρ_pos hρ.2, hθ₂.1, hθ₂.2⟩
    have hosc := Paper.almostFlatMultigraph_angular_oscillation hε_pos.le hmg_norm hle hm1 hm2
    rw [Real.exp_log hρ_pos] at hosc
    have heq1 : (Real.log ρ : ℂ) + (θ₁ : ℂ) * I = ⟨Real.log ρ, θ₁⟩ := by apply Complex.ext <;> simp
    have heq2 : (Real.log ρ : ℂ) + (θ₂ : ℂ) * I = ⟨Real.log ρ, θ₂⟩ := by apply Complex.ext <;> simp
    rw [heq1, heq2, abs_sub_comm, abs_sub_comm θ₁ θ₂, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hosc
  -- Step 3: Base height at `ρ = s` from `g.near_center`.
  obtain ⟨θ₀, hθ₀_lo, hθ₀_hi, hθ₀_edist⟩ := g.near_center
  have hθ₀_dist : dist (coordinateToEuclidean (Y y))
      (coordinateToEuclidean (Y (g.Ψ ((Real.log s : ℂ) + (θ₀ : ℂ) * I)))) ≤ 2 * s :=
    dist_le_of_thinSlabIntrinsicEDist_le d (by positivity) hθ₀_edist
  have hs_Ioo : s ∈ Ioo (s / 4) (R_loc / (2 * C₂)) :=
    ⟨by linarith only [hs_pos], by linarith only [hs_out, hs_pos]⟩
  have hw₀_mem : (Real.log s : ℂ) + (θ₀ : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
    ⟨by simp; exact Real.log_lt_log (by positivity) hs_Ioo.1,
     by simp; exact Real.log_lt_log hs_pos hs_Ioo.2,
     by simp; exact hθ₀_lo, by simp; exact hθ₀_hi⟩
  have hbase_θ₀ : |u_norm ((Real.log s : ℂ) + (θ₀ : ℂ) * I)| ≤ (174 / 100 : ℝ) * s := by
    have hnorm_le : ‖coordinateToEuclidean (L_norm (Y (g.Ψ ((Real.log s : ℂ) + (θ₀ : ℂ) * I)) - Y y))‖ ≤
        2 * s := by
      rw [orthogonal_coord_norm_eq hL_orth, map_sub, ← dist_eq_norm, dist_comm]
      exact hθ₀_dist
    rw [hmg_norm.graph _ hw₀_mem] at hnorm_le
    have hsq : ‖coordinateToEuclidean (logarithmicGraph u_norm ((Real.log s : ℂ) + (θ₀ : ℂ) * I))‖ ^ 2 ≤
        (2 * s) ^ 2 := sq_le_sq' (by linarith only [norm_nonneg (coordinateToEuclidean (logarithmicGraph u_norm ((Real.log s : ℂ) + (θ₀ : ℂ) * I))), hs_pos]) hnorm_le
    rw [← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
      star_trivial] at hsq
    simp only [dotProduct, Fin.sum_univ_three, logarithmicGraph, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hsq
    have hexp_sq : (Complex.exp ((Real.log s : ℂ) + (θ₀ : ℂ) * I)).re ^ 2 +
        (Complex.exp ((Real.log s : ℂ) + (θ₀ : ℂ) * I)).im ^ 2 = s ^ 2 := by
      have h1 : (Complex.exp ((Real.log s : ℂ) + (θ₀ : ℂ) * I)).re ^ 2 +
          (Complex.exp ((Real.log s : ℂ) + (θ₀ : ℂ) * I)).im ^ 2 =
          ‖Complex.exp ((Real.log s : ℂ) + (θ₀ : ℂ) * I)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [h1, Complex.norm_exp]; simp [Real.exp_log hs_pos]
    have hu_sq : u_norm ((Real.log s : ℂ) + (θ₀ : ℂ) * I) ^ 2 ≤ 3 * s ^ 2 := by
      nlinarith only [hsq, hexp_sq]
    apply abs_le_of_sq_le_sq _ (by positivity)
    nlinarith only [hu_sq, sq_nonneg s]
  have hheight_s : ∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
      |u_norm ((Real.log s : ℂ) + (θ : ℂ) * I)| ≤ (175 / 100 : ℝ) * s := by
    intro θ hθ
    have hdiff := hang_lip s hs_Ioo θ hθ θ₀ ⟨hθ₀_lo, hθ₀_hi⟩
    have hθ_dist : |θ - θ₀| ≤ 2 * Real.pi * (N : ℝ) :=
      abs_le.mpr ⟨by linarith only [hθ.1, hθ₀_hi], by linarith only [hθ.2, hθ₀_lo]⟩
    have hdiff_le : |u_norm ((Real.log s : ℂ) + (θ : ℂ) * I) -
        u_norm ((Real.log s : ℂ) + (θ₀ : ℂ) * I)| ≤ (1 / 100 : ℝ) * s := by
      calc _ ≤ ε * s * |θ - θ₀| := hdiff
        _ ≤ ε * s * (2 * Real.pi * (N : ℝ)) := mul_le_mul_of_nonneg_left hθ_dist (by positivity)
        _ = (2 * Real.pi * (N : ℝ) * ε) * s := by ring
        _ ≤ (1 / 100 : ℝ) * s := mul_le_mul_of_nonneg_right hNε hs_pos.le
    have htri := abs_add_le (u_norm ((Real.log s : ℂ) + (θ : ℂ) * I) -
      u_norm ((Real.log s : ℂ) + (θ₀ : ℂ) * I)) (u_norm ((Real.log s : ℂ) + (θ₀ : ℂ) * I))
    rw [sub_add_cancel] at htri
    linarith only [htri, hdiff_le, hbase_θ₀]
  have hheight_3s : ∀ ρ ∈ Icc (3 * s / 4) (3 * s), ∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
      |u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I)| ≤ (176 / 100 : ℝ) * s := by
    intro ρ hρ θ hθ
    have hρ_Ioo : ρ ∈ Ioo (s / 4) (R_loc / (2 * C₂)) :=
      ⟨by linarith only [hs_pos, hρ.1], by linarith only [hs_out, hs_pos, hρ.2]⟩
    have hdiff := hrad_lip θ hθ ρ hρ_Ioo s hs_Ioo
    have habs : |ρ - s| ≤ 2 * s := abs_le.mpr ⟨by linarith only [hρ.1, hs_pos], by linarith only [hρ.2]⟩
    have hprod : ε * |ρ - s| ≤ (1 / 1000 : ℝ) * (2 * s) :=
      mul_le_mul hε_milli habs (abs_nonneg _) (by norm_num)
    have htri := abs_add_le (u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I) -
      u_norm ((Real.log s : ℂ) + (θ : ℂ) * I)) (u_norm ((Real.log s : ℂ) + (θ : ℂ) * I))
    rw [sub_add_cancel] at htri
    have hs1 := hheight_s θ hθ
    linarith only [htri, hdiff, hprod, hs1, hs_pos]
  have hheight_3ρ : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
      r_in_ext ≤ Real.exp w.re → |u_norm w| ≤ 3 * Real.exp w.re := by
    intro w hw hρ_ge
    set ρ : ℝ := Real.exp w.re
    have hρ_Ioo : ρ ∈ Ioo (s / 4) (R_loc / (2 * C₂)) :=
      ⟨by rw [← Real.exp_log (by positivity : (0 : ℝ) < s / 4)]; exact Real.exp_lt_exp.mpr hw.1,
       by rw [← Real.exp_log (by positivity : (0 : ℝ) < R_loc / (2 * C₂))]; exact Real.exp_lt_exp.mpr hw.2.1⟩
    have hw_eq : (Real.log ρ : ℂ) + (w.im : ℂ) * I = w := by
      rw [Real.log_exp]; exact Complex.re_add_im w
    have hdiff := hrad_lip w.im ⟨hw.2.2.1, hw.2.2.2⟩ ρ hρ_Ioo s hs_Ioo
    rw [hw_eq] at hdiff
    have hs1 := hheight_s w.im ⟨hw.2.2.1, hw.2.2.2⟩
    have htri := abs_add_le (u_norm w - u_norm ((Real.log s : ℂ) + (w.im : ℂ) * I))
      (u_norm ((Real.log s : ℂ) + (w.im : ℂ) * I))
    rw [sub_add_cancel] at htri
    have habs_le : |ρ - s| ≤ ρ + s := by
      have h1 := abs_sub_le ρ 0 s
      rw [sub_zero, zero_sub, abs_neg, abs_of_pos (Real.exp_pos w.re), abs_of_pos hs_pos] at h1
      exact h1
    have hprod : ε * |ρ - s| ≤ (1 / 1000 : ℝ) * (ρ + s) :=
      mul_le_mul hε_milli habs_le (abs_nonneg _) (by norm_num)
    dsimp [r_in_ext] at hρ_ge
    linarith only [htri, hdiff, hprod, hs1, hρ_ge, hs_pos, Real.exp_pos w.re]
  have hheight_cone : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
      4 * s ≤ Real.exp w.re → |u_norm w| ≤ Real.exp w.re := by
    intro w hw hρ_ge
    set ρ : ℝ := Real.exp w.re
    have hρ_Ioo : ρ ∈ Ioo (s / 4) (R_loc / (2 * C₂)) :=
      ⟨by rw [← Real.exp_log (by positivity : (0 : ℝ) < s / 4)]; exact Real.exp_lt_exp.mpr hw.1,
       by rw [← Real.exp_log (by positivity : (0 : ℝ) < R_loc / (2 * C₂))]; exact Real.exp_lt_exp.mpr hw.2.1⟩
    have hw_eq : (Real.log ρ : ℂ) + (w.im : ℂ) * I = w := by
      rw [Real.log_exp]; exact Complex.re_add_im w
    have hdiff := hrad_lip w.im ⟨hw.2.2.1, hw.2.2.2⟩ ρ hρ_Ioo s hs_Ioo
    rw [hw_eq] at hdiff
    have hs1 := hheight_s w.im ⟨hw.2.2.1, hw.2.2.2⟩
    have htri := abs_add_le (u_norm w - u_norm ((Real.log s : ℂ) + (w.im : ℂ) * I))
      (u_norm ((Real.log s : ℂ) + (w.im : ℂ) * I))
    rw [sub_add_cancel] at htri
    have habs : |ρ - s| ≤ ρ := by
      rw [abs_of_nonneg (by linarith only [hρ_ge, hs_pos])]; linarith only [hs_pos]
    have hprod : ε * |ρ - s| ≤ (1 / 1000 : ℝ) * ρ :=
      mul_le_mul hε_milli habs (abs_nonneg _) (by norm_num)
    linarith only [htri, hdiff, hprod, hs1, hρ_ge, hs_pos]
  -- Step 4: `OtherHalfTwoValuedGraph (4 * s) ((φ_a + φ_b) / 2 - π) u_pol`.
  let u_pol : ℝ × ℝ → ℝ := fun x => u_norm ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)
  let θ_2v : ℝ := (φ_a + φ_b) / 2 - Real.pi
  have hθ_2v_sub : Icc θ_2v (θ_2v + 4 * Real.pi) ⊆ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)) := by
    intro θ hθ
    have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
    have hN24 : (24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    dsimp [θ_2v, φ_a, φ_b] at hθ
    exact ⟨by nlinarith only [hθ.1, hN1, hN24, Real.pi_pos],
           by nlinarith only [hθ.2, hN1, hN24, Real.pi_pos]⟩
  have h2val : OtherHalfTwoValuedGraph (4 * s) θ_2v u_pol := by
    refine OtherHalfTwoValuedGraph.of_lipPolar (by positivity) ?_ ?_ ?_ ?_
    · intro x hx
      have hρ_pos : 0 < x.1 := by linarith only [hx.1.1, hs_pos]
      have hθ_in := hθ_2v_sub hx.2
      have hmem : (Real.log x.1 : ℂ) + (x.2 : ℂ) * I ∈
          almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
        ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hx.1.1, hs_pos]),
         by simp; exact Real.log_lt_log hρ_pos (by linarith only [hx.1.2, hs_out, hs_pos]),
         by simp; exact hθ_in.1, by simp; exact hθ_in.2⟩
      have hcont_re : ContinuousAt (fun p : ℝ × ℝ => (Real.log p.1 : ℂ)) x :=
        ContinuousAt.comp Complex.continuous_ofReal.continuousAt
          (ContinuousAt.comp (Real.continuousAt_log hρ_pos.ne') continuous_fst.continuousAt)
      have hcont_im : ContinuousAt (fun p : ℝ × ℝ => (p.2 : ℂ) * I) x :=
        (Complex.continuous_ofReal.comp continuous_snd).continuousAt.mul continuousAt_const
      have hu_at : ContinuousAt u_norm ((fun p : ℝ × ℝ => (Real.log p.1 : ℂ) + (p.2 : ℂ) * I) x) :=
        (hmg_norm.smooth _ hmem).continuousAt
      exact (ContinuousAt.comp (g := u_norm)
        (f := fun p : ℝ × ℝ => (Real.log p.1 : ℂ) + (p.2 : ℂ) * I) hu_at (hcont_re.add hcont_im)).continuousWithinAt
    · intro ρ hρ φ hφ
      have hρ_pos : 0 < ρ := by linarith only [hρ.1, hs_pos]
      have hφ1 := hθ_2v_sub ⟨hφ.1, by linarith only [hφ.2, Real.pi_pos]⟩
      have hφ2 := hθ_2v_sub (show φ + 2 * Real.pi ∈ Icc θ_2v (θ_2v + 4 * Real.pi) from
        ⟨by linarith only [hφ.1, Real.pi_pos], by linarith only [hφ.2]⟩)
      have hm1 : (Real.log ρ : ℂ) + (φ : ℂ) * I ∈
          almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
        ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos]),
         by simp; exact Real.log_lt_log hρ_pos (by linarith only [hρ.2, hs_out, hs_pos]),
         by simp; exact hφ1.1, by simp; exact hφ1.2⟩
      have hm2 : (Real.log ρ : ℂ) + (φ : ℂ) * I + logarithmicGraphStep ∈
          almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
        refine ⟨by rw [hstep_re]; exact hm1.1, by rw [hstep_re]; exact hm1.2.1,
          by rw [hstep_im]; simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im,
               mul_zero, mul_one, zero_add, add_zero]; exact hφ2.1,
          by rw [hstep_im]; simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im,
               mul_zero, mul_one, zero_add, add_zero]; exact hφ2.2⟩
      have hlt := hsep_norm _ hm1 hm2
      have heq : (Real.log ρ : ℂ) + (φ : ℂ) * I + logarithmicGraphStep =
          (Real.log ρ : ℂ) + ((φ + 2 * Real.pi : ℝ) : ℂ) * I := by
        simp [logarithmicGraphStep]; ring
      simpa [u_pol, heq] using hlt
    · intro ρ hρ φ hφ
      have hρ_pos : 0 < ρ := by linarith only [hρ.1, hs_pos]
      have hφ_in := hθ_2v_sub hφ
      have hm : (Real.log ρ : ℂ) + (φ : ℂ) * I ∈
          almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
        ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos]),
         by simp; exact Real.log_lt_log hρ_pos (by linarith only [hρ.2, hs_out, hs_pos]),
         by simp; exact hφ_in.1, by simp; exact hφ_in.2⟩
      have hhc := hheight_cone _ hm (by simp [Real.exp_log hρ_pos]; exact hρ.1)
      simpa [u_pol, Real.exp_log hρ_pos] using hhc
    · intro ρ₁ hρ₁ φ₁ hφ₁ ρ₂ hρ₂ φ₂ hφ₂
      have hρ₁_Ioo : ρ₁ ∈ Ioo (s / 4) (R_loc / (2 * C₂)) :=
        ⟨by linarith only [hρ₁.1, hs_pos], by linarith only [hρ₁.2, hs_out, hs_pos]⟩
      have hρ₂_Ioo : ρ₂ ∈ Ioo (s / 4) (R_loc / (2 * C₂)) :=
        ⟨by linarith only [hρ₂.1, hs_pos], by linarith only [hρ₂.2, hs_out, hs_pos]⟩
      have h1 := hrad_lip φ₁ (hθ_2v_sub hφ₁) ρ₁ hρ₁_Ioo ρ₂ hρ₂_Ioo
      have h2 := hang_lip ρ₂ hρ₂_Ioo φ₁ (hθ_2v_sub hφ₁) φ₂ (hθ_2v_sub hφ₂)
      have htri := abs_sub_le (u_pol (ρ₁, φ₁)) (u_pol (ρ₂, φ₁)) (u_pol (ρ₂, φ₂))
      have hε_le : ε ≤ otherHalfEpsS := by have := otherHalfEpsS_pos; linarith only [hε_epsS, this]
      have h3 : ε * ρ₂ * |φ₁ - φ₂| ≤ otherHalfEpsS * (3 * (4 * s) * |φ₁ - φ₂|) := by
        have hm1 : ε * ρ₂ ≤ otherHalfEpsS * (3 * (4 * s)) :=
          mul_le_mul hε_le hρ₂.2 (by linarith only [hρ₂.1, hs_pos]) otherHalfEpsS_pos.le
        have hm2 := mul_le_mul_of_nonneg_right hm1 (abs_nonneg (φ₁ - φ₂))
        linarith only [hm2]
      have h4 : ε * |ρ₁ - ρ₂| ≤ otherHalfEpsS * |ρ₁ - ρ₂| :=
        mul_le_mul_of_nonneg_right hε_le (abs_nonneg _)
      dsimp [u_pol] at htri ⊢
      linarith only [htri, h1, h2, h3, h4]
  -- Step 5: Tilted half-space `(V_s, c_s)` and tilt bound via `Paper.almostFlatMultigraph_halfspace_tilt_bound`.
  let v_raw : Fin 3 → ℝ := L_norm ![0, 0, 1]
  let σ_s : ℝ := if 0 ≤ v_raw 2 then 1 else -1
  let V_s : 𝔼 := σ_s • coordinateToEuclidean v_raw
  let c_s : 𝔼 := coordinateToEuclidean (-L_norm (Y y))
  have hv_unit : v_raw 0 ^ 2 + v_raw 1 ^ 2 + v_raw 2 ^ 2 = 1 := by
    have h := hL_orth ![0, 0, 1] ![0, 0, 1]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
    dsimp [v_raw]; nlinarith only [h]
  have hVs_unit : ‖V_s‖ = 1 := by
    have hσ_abs : |σ_s| = 1 := by dsimp [σ_s]; split_ifs <;> norm_num
    have hnorm_v : ‖coordinateToEuclidean v_raw‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [one_pow, ← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply,
        EuclideanSpace.inner_toLp_toLp, star_trivial]
      simp only [dotProduct, Fin.sum_univ_three]
      nlinarith only [hv_unit]
    simp only [V_s, norm_smul, Real.norm_eq_abs, hσ_abs, one_mul, hnorm_v]
  have hVs2_nn : 0 ≤ V_s 2 := by
    dsimp [V_s, σ_s]
    split_ifs with hnn
    · simpa using hnn
    · push Not at hnn; change 0 ≤ (-1 : ℝ) * v_raw 2; linarith only [hnn]
  have hinner_eq : ∀ q : M, ⟪V_s, coordinateToEuclidean (L_norm (Y q - Y y)) - c_s⟫ = σ_s * Y q 2 := by
    intro q
    have hsub : coordinateToEuclidean (L_norm (Y q - Y y)) - c_s =
        coordinateToEuclidean (L_norm (Y q)) := by
      ext j
      change L_norm (Y q - Y y) j - (-L_norm (Y y)) j = L_norm (Y q) j
      rw [map_sub]; simp
    rw [hsub]
    dsimp [V_s]
    rw [inner_smul_left, RCLike.conj_to_real, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    change σ_s * (L_norm (Y q) ⬝ᵥ v_raw) = σ_s * Y q 2
    rw [dotProduct_comm]; dsimp [v_raw]; rw [hL_orth]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add]
  have hVs_cs : |⟪V_s, c_s⟫| = Y y 2 := by
    have h1 : ⟪V_s, c_s⟫ = -(σ_s * Y y 2) := by
      dsimp [V_s, c_s]
      rw [inner_smul_left, RCLike.conj_to_real, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial]
      change σ_s * ((-L_norm (Y y)) ⬝ᵥ v_raw) = -(σ_s * Y y 2)
      rw [neg_dotProduct, dotProduct_comm]; dsimp [v_raw]; rw [hL_orth]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add]
      ring
    have hσ_abs : |σ_s| = 1 := by dsimp [σ_s]; split_ifs <;> norm_num
    rw [h1, abs_neg, abs_mul, hσ_abs, one_mul, abs_of_nonneg (hHS y (subset_closure hp.memV))]
  have hVs_half : (∀ q ∈ V, 0 ≤ ⟪V_s, coordinateToEuclidean (L_norm (Y q - Y y)) - c_s⟫) ∨
      (∀ q ∈ V, ⟪V_s, coordinateToEuclidean (L_norm (Y q - Y y)) - c_s⟫ ≤ 0) := by
    by_cases hnn : 0 ≤ v_raw 2
    · left; intro q hq; rw [hinner_eq q]; simp only [σ_s, hnn, ↓reduceIte, one_mul]
      exact hHS q (subset_closure hq)
    · right; intro q hq; rw [hinner_eq q]; simp only [σ_s, hnn, ↓reduceIte, neg_mul, one_mul]
      linarith only [hHS q (subset_closure hq)]
  -- Restrict `hmg_norm` to `1` sheet for the sharp `N`-free half-space tilt bound!
  have hsub1 : almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α 1 ⊆
      almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
    intro w hw
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hw2 : w.im < g.α + 2 * Real.pi := by simpa using hw.2.2.2
    exact ⟨hw.1, hw.2.1, hw.2.2.1, by nlinarith only [hw2, hN1, Real.pi_pos]⟩
  have hmg1 : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) L_norm
      g.Ψ u_norm (s / 4) (R_loc / (2 * C₂)) g.α 1 ε :=
    { orthogonal := hmg_norm.orthogonal
      continuous := hmg_norm.continuous.mono hsub1
      graph := fun w hw => hmg_norm.graph w (hsub1 hw)
      smooth := fun w hw => hmg_norm.smooth w (hsub1 hw)
      minimal := fun w hw => hmg_norm.minimal w (hsub1 hw)
      gradient := fun w hw => hmg_norm.gradient w (hsub1 hw)
      curvature := fun w hw => hmg_norm.curvature w (hsub1 hw) }
  have hsin_bound : Real.sqrt (v_raw 0 ^ 2 + v_raw 1 ^ 2) ≤ halfSpacePropII13TiltMax / 4 := by
    have hn0 : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1] = 1 := by
      simp [dotProduct, Fin.sum_univ_three]
    have hw_anc : (Real.log s : ℂ) + ((g.α + Real.pi : ℝ) : ℂ) * I ∈
        almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α 1 := by
      refine ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hs_pos]),
              by simp; exact Real.log_lt_log hs_pos (by linarith only [hs_out, hs_pos]),
              by simp [Real.pi_pos], by simp; linarith only [Real.pi_pos]⟩
    have hhs_mg : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α 1,
        0 ≤ (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ (Y (g.Ψ w) - Y y) + Y y 2 := by
      intro w hw
      have hmemV : g.Ψ w ∈ V := (connectedComponentIn_subset _ _ (g.mapsTo_comp w (hsub1 hw))).1
      have hdot : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ (Y (g.Ψ w) - Y y) + Y y 2 = Y (g.Ψ w) 2 := by
        simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          zero_mul, one_mul, zero_add]
        ring
      rw [hdot]; exact hHS _ (subset_closure hmemV)
    have htilt := Paper.almostFlatMultigraph_halfspace_tilt_bound (by positivity)
      (by linarith only [hs_out, hs_pos]) le_rfl hε_pos.le hmg1 hn0 hhs_mg hw_anc
    have hdot_sym : L_norm.symm ![0, 0, 1] ⬝ᵥ ![0, 0, 1] = v_raw 2 := by
      have h1 := hL_orth (L_norm.symm ![0, 0, 1]) ![0, 0, 1]
      rw [L_norm.apply_symm_apply] at h1
      rw [← h1]
      simp [dotProduct, Fin.sum_univ_three, v_raw]
    have h1_sub : 1 - (L_norm.symm ![0, 0, 1] ⬝ᵥ ![0, 0, 1]) ^ 2 = v_raw 0 ^ 2 + v_raw 1 ^ 2 := by
      rw [hdot_sym]; linarith only [hv_unit]
    rw [h1_sub] at htilt
    have hu_anc : |u_norm ((Real.log s : ℂ) + ((g.α + Real.pi : ℝ) : ℂ) * I)| ≤ 2 * s := by
      have hN24 : (24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have h1 := hheight_s (g.α + Real.pi)
        ⟨by linarith only [Real.pi_pos], by nlinarith only [hN24, Real.pi_pos]⟩
      linarith only [h1, hs_pos]
    have hterm_s : 2 * s / (R_loc / (2 * C₂)) ≤ halfSpacePropII13TiltMax / 16 := by
      have hC0_t : 64 / halfSpacePropII13TiltMax ≤ halfSpacePropII13C0 :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      have h1 : 8 * C₂ * (64 / halfSpacePropII13TiltMax) * s < R_loc :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC0_t (by positivity)) hs_pos.le).trans_lt hscale
      have h2 : 2 * s / (R_loc / (2 * C₂)) = (4 * C₂ * s) / R_loc := by
        field_simp [hR_pos.ne', hC₂_pos.ne']; ring
      rw [h2, div_le_iff₀ hR_pos]
      have h3 : (halfSpacePropII13TiltMax / 16) * (8 * C₂ * (64 / halfSpacePropII13TiltMax) * s) =
          32 * C₂ * s := by
        have htne := halfSpacePropII13TiltMax_pos.ne'
        field_simp [htne]; ring
      have h4 : (halfSpacePropII13TiltMax / 16) * (8 * C₂ * (64 / halfSpacePropII13TiltMax) * s) ≤
          (halfSpacePropII13TiltMax / 16) * R_loc :=
        mul_le_mul_of_nonneg_left h1.le (by positivity [halfSpacePropII13TiltMax_pos])
      nlinarith only [h3, h4, hC₂_pos, hs_pos]
    have hterm_y : Y y 2 / (R_loc / (2 * C₂)) ≤ halfSpacePropII13TiltMax / 20 := by
      have hβ_t : halfSpacePropII13Beta C₂ ≤ halfSpacePropII13TiltMax / (40 * C₂) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have h1 : Y y 2 / (R_loc / (2 * C₂)) = (2 * C₂ * Y y 2) / R_loc := by
        field_simp [hR_pos.ne', hC₂_pos.ne']
      rw [h1, div_le_iff₀ hR_pos]
      have h2 : 2 * C₂ * Y y 2 ≤ 2 * C₂ * (halfSpacePropII13TiltMax / (40 * C₂) * R_loc) :=
        mul_le_mul_of_nonneg_left (hy_h.trans (mul_le_mul_of_nonneg_right hβ_t hR_pos.le)) (by positivity)
      have h3 : 2 * C₂ * (halfSpacePropII13TiltMax / (40 * C₂) * R_loc) =
          (halfSpacePropII13TiltMax / 20) * R_loc := by
        field_simp [hC₂_pos.ne']; ring
      linarith only [h2, h3]
    have hterm_e : ε * (1 + 2 * Real.pi * ((1 : ℕ) : ℝ)) ≤ halfSpacePropII13TiltMax / 10 := by
      have hpi3 : 3 < Real.pi := Real.pi_gt_three
      have h1 : ε * (1 + 2 * Real.pi * ((1 : ℕ) : ℝ)) ≤
          (halfSpacePropII13TiltMax / (40 * Real.pi)) * (1 + 2 * Real.pi) := by
        simpa using mul_le_mul_of_nonneg_right hε_tilt (by positivity : (0 : ℝ) ≤ 1 + 2 * Real.pi)
      have h2 : (halfSpacePropII13TiltMax / (40 * Real.pi)) * (1 + 2 * Real.pi) ≤
          halfSpacePropII13TiltMax / 10 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have htpos := halfSpacePropII13TiltMax_pos
        nlinarith only [hpi3, htpos]
      exact h1.trans h2
    have hsplit : (|u_norm ((Real.log s : ℂ) + ((g.α + Real.pi : ℝ) : ℂ) * I)| + Y y 2) / (R_loc / (2 * C₂)) ≤
        2 * s / (R_loc / (2 * C₂)) + Y y 2 / (R_loc / (2 * C₂)) := by
      rw [add_div]
      exact add_le_add (div_le_div_of_nonneg_right hu_anc (by positivity : (0 : ℝ) ≤ R_loc / (2 * C₂))) le_rfl
    linarith only [htilt, hsplit, hterm_s, hterm_y, hterm_e, halfSpacePropII13TiltMax_pos]
  have hVs_tilt : ‖verticalUnit - V_s‖ ≤ halfSpacePropII13TiltMax := by
    have hsq_eq : ‖verticalUnit - V_s‖ ^ 2 = 2 * (1 - V_s 2) := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hVs_unit]
      have hvu : ‖verticalUnit‖ = 1 := by
        apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
        rw [one_pow, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
        simp [verticalUnit, dotProduct, Fin.sum_univ_three]
      have hdot : ⟪verticalUnit, V_s⟫ = V_s 2 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [verticalUnit, dotProduct, Fin.sum_univ_three]
      have hdot2 : ⟪V_s, verticalUnit⟫ = V_s 2 := by rw [real_inner_comm]; exact hdot
      rw [hvu, hdot, hdot2]; ring
    have hV2_sq : V_s 2 ^ 2 = v_raw 2 ^ 2 := by
      have hσ_sq : σ_s ^ 2 = 1 := by dsimp [σ_s]; split_ifs <;> norm_num
      change (σ_s * v_raw 2) ^ 2 = v_raw 2 ^ 2
      rw [mul_pow, hσ_sq, one_mul]
    have h2_le : 2 * (1 - V_s 2) ≤ 2 * (v_raw 0 ^ 2 + v_raw 1 ^ 2) := by
      have h1 : 1 - V_s 2 ^ 2 = v_raw 0 ^ 2 + v_raw 1 ^ 2 := by rw [hV2_sq]; linarith only [hv_unit]
      have h2 : (1 - V_s 2) * (1 + V_s 2) = v_raw 0 ^ 2 + v_raw 1 ^ 2 := by linarith only [h1]
      have h3 : 1 - V_s 2 ≤ (1 - V_s 2) * (1 + V_s 2) := by
        have hV2_le : V_s 2 ≤ 1 := by nlinarith only [hv_unit, hV2_sq, sq_nonneg (v_raw 0), sq_nonneg (v_raw 1)]
        nlinarith only [hVs2_nn, hV2_le]
      linarith only [h2, h3]
    have hsq_sin : v_raw 0 ^ 2 + v_raw 1 ^ 2 ≤ (halfSpacePropII13TiltMax / 4) ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : (0 : ℝ) ≤ v_raw 0 ^ 2 + v_raw 1 ^ 2)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsin_bound 2
    apply le_of_sq_le_sq _ halfSpacePropII13TiltMax_pos.le
    rw [hsq_eq]
    nlinarith only [h2_le, hsq_sin]
  exact ⟨L_norm, u_norm, flipped, hL_orth, hchoice, hmg_norm, hsep_norm, hheight_s, hheight_3s,
    hheight_3ρ, hheight_cone, hrad_lip, h2val, ⟨V_s, c_s, hVs_unit, hVs_tilt, hVs_cs, hVs_half⟩⟩

/-! ## 3. Half-Space Raw Other-Half Sheet (`ThinSlabOtherHalfSheetData`) -/

private theorem halfSpace_otherHalf_hit_B2s
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000)
    (hs_out : 100 * s < R_loc / (2 * C₂)) (h4s_lt : 4 * s < R_loc)
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    {L_norm : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {u_norm : ℂ → ℝ}
    (hL_orth : ∀ a b, L_norm a ⬝ᵥ L_norm b = a ⬝ᵥ b)
    (hY_norm_emb : IsClosedEmbedding (fun q => L_norm (Y q - Y y)))
    (hY_norm_reg : ∀ q : M, RegularImmersionChart (fun m => L_norm (Y m - Y y)) (chartAt ℂ q))
    (hY_norm_min : ∀ q : M,
      coordinateMeanCurvature ((fun m => L_norm (Y m - Y y)) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (hdist_fr : ∀ q ∈ frontier V, R_loc < dist (coordinateToEuclidean (L_norm (Y q - Y y))) 0)
    (hmg_norm : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) L_norm
      g.Ψ u_norm (s / 4) (R_loc / (2 * C₂)) g.α N ε)
    (hsep_norm : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
      w + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N →
      u_norm (w + logarithmicGraphStep) < u_norm w)
    (hheight_3s : ∀ ρ ∈ Icc (3 * s / 4) (3 * s), ∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
      |u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I)| ≤ (176 / 100 : ℝ) * s)
    (hΨ_in_V : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N, g.Ψ w ∈ V)
    (hg_in_B2s : ∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
      g.Ψ ((Real.log ((4 / 5 : ℝ) * s) : ℂ) + (θ : ℂ) * I) ∈
        thinSlabExtrinsicBallComponent Y V y (2 * s)) :
    ∃ q_hit ∈ V,
      q_hit ∈ thinSlabExtrinsicBallComponent Y V y (2 * s) ∧
      L_norm (Y q_hit - Y y) ∈ otherHalfBandSpace ((4 / 5 : ℝ) * s) (3 * s)
        (g.α + Real.pi) (g.α + Real.pi + 2 * Real.pi * ((N - 2 : ℕ) : ℝ))
        (fun x => u_norm ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)) := by
  have hs_pos : 0 < s := hp.s_pos
  let Y_norm : M → Fin 3 → ℝ := fun q => L_norm (Y q - Y y)
  let u_pol : ℝ × ℝ → ℝ := fun x => u_norm ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)
  let α₂ : ℝ := g.α + Real.pi
  have hθ_in_dom : g.α + 2 * Real.pi ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)) := by
    have hN24 : (24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact ⟨by linarith only [Real.pi_pos], by nlinarith only [hN24, Real.pi_pos]⟩
  let q_in : M := g.Ψ ((Real.log ((4 / 5 : ℝ) * s) : ℂ) + ((g.α + 2 * Real.pi : ℝ) : ℂ) * I)
  have hq_in_B2 : q_in ∈ thinSlabExtrinsicBallComponent Y V y (2 * s) := hg_in_B2s _ hθ_in_dom
  have hB2_open : IsOpen (thinSlabExtrinsicBallComponent Y V y (2 * s)) := by
    have instLC : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
    exact (d.openV.inter (isOpen_ball.preimage
      (coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous))).connectedComponentIn
  have hB2_joined : JoinedIn (thinSlabExtrinsicBallComponent Y V y (2 * s)) y q_in := by
    have instLPC : LocallyPathConnectedSpace M := chartedSpace_locallyPathConnectedSpace
    have hpc : IsPathConnected (thinSlabExtrinsicBallComponent Y V y (2 * s)) :=
      hB2_open.isConnected_iff_isPathConnected.mp
        ⟨⟨y, mem_connectedComponentIn ⟨hp.memV, mem_ball_self (by positivity)⟩⟩,
         isPreconnected_connectedComponentIn⟩
    exact hpc.joinedIn y (mem_connectedComponentIn ⟨hp.memV, mem_ball_self (by positivity)⟩) q_in hq_in_B2
  obtain ⟨γ_in, hγ_in_mem⟩ := hB2_joined
  have hcont_d : Continuous (fun τ : unitInterval =>
      dist (coordinateToEuclidean (Y (γ_in τ))) (coordinateToEuclidean (Y y))) :=
    ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).comp γ_in.continuous).dist continuous_const
  obtain ⟨τ_max, -, hτ_max⟩ := (isCompact_univ : IsCompact (univ : Set unitInterval)).exists_isMaxOn
    ⟨0, mem_univ _⟩ hcont_d.continuousOn
  set M_in : ℝ := dist (coordinateToEuclidean (Y (γ_in τ_max))) (coordinateToEuclidean (Y y))
  have hM_in_lt : M_in < 2 * s :=
    mem_ball.mp (connectedComponentIn_subset _ _ (hγ_in_mem τ_max)).2
  set t₁ : ℝ := max ((195 / 100 : ℝ) * s) ((M_in + 2 * s) / 2)
  set t₂ : ℝ := (t₁ + 2 * s) / 2
  have ht₁_ge : (195 / 100 : ℝ) * s ≤ t₁ := le_max_left _ _
  have ht₁_gt_M : M_in < t₁ := lt_of_lt_of_le (by linarith only [hM_in_lt]) (le_max_right _ _)
  have ht₁_lt_2s : t₁ < 2 * s := max_lt (by linarith only [hs_pos]) (by linarith only [hM_in_lt])
  have ht₁₂ : t₁ < t₂ := by dsimp [t₂]; linarith only [ht₁_lt_2s]
  have ht₂_lt_2s : t₂ < 2 * s := by dsimp [t₂]; linarith only [ht₁_lt_2s]
  have hq_in_t₁ : q_in ∈ connectedComponentIn (V ∩ (coordinateToEuclidean ∘ Y_norm) ⁻¹' ball 0 t₁) y := by
    have hsub : γ_in '' (univ : Set unitInterval) ⊆ V ∩ (coordinateToEuclidean ∘ Y_norm) ⁻¹' ball 0 t₁ := by
      rintro _ ⟨τ, -, rfl⟩
      refine ⟨(connectedComponentIn_subset _ _ (hγ_in_mem τ)).1, mem_ball.mpr ?_⟩
      have hd_eq : dist (coordinateToEuclidean (Y_norm (γ_in τ))) 0 =
          dist (coordinateToEuclidean (Y (γ_in τ))) (coordinateToEuclidean (Y y)) := by
        rw [dist_zero_right, orthogonal_coord_norm_eq hL_orth, map_sub, dist_eq_norm]
      change dist (coordinateToEuclidean (Y_norm (γ_in τ))) 0 < t₁
      rw [hd_eq]; exact (hτ_max (mem_univ τ)).trans_lt ht₁_gt_M
    exact (isPreconnected_univ.image γ_in γ_in.continuous.continuousOn).subset_connectedComponentIn
      ⟨0, mem_univ _, γ_in.source⟩ hsub ⟨1, mem_univ _, γ_in.target⟩
  obtain ⟨H, hH⟩ := d.closedDisk
  let θ_b_sph : ℝ := α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) + 2 * Real.pi
  have hθ_sub : Icc α₂ θ_b_sph ⊆ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)) := by
    intro θ hθ
    have hN2 : ((N - 2 : ℕ) : ℝ) + 2 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 2 ≤ N)
    dsimp [α₂, θ_b_sph] at hθ
    exact ⟨by linarith only [hθ.1, Real.pi_pos], by nlinarith only [hθ.2, hN2, Real.pi_pos]⟩
  have hdom_sph : ∀ x ∈ Icc ((4 / 5 : ℝ) * s) (3 * s) ×ˢ Icc α₂ θ_b_sph,
      (Real.log x.1 : ℂ) + (x.2 : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
    intro x hx
    have hρ_pos : 0 < x.1 := by linarith only [hx.1.1, hs_pos]
    have hθ := hθ_sub hx.2
    exact ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hx.1.1, hs_pos]),
           by simp; exact Real.log_lt_log hρ_pos (by linarith only [hx.1.2, hs_out, hs_pos]),
           by simp; exact hθ.1, by simp; exact hθ.2⟩
  have hsph_deriv : ∀ θ ∈ Icc α₂ θ_b_sph, ∀ ρ ∈ Ioo ((4 / 5 : ℝ) * s) (3 * s),
      HasDerivAt (fun r => u_pol (r, θ)) (ρ⁻¹ * fderiv ℝ u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I) 1) ρ := by
    intro θ hθ ρ hρ
    have hρ_pos : 0 < ρ := by linarith only [hρ.1, hs_pos]
    have hm := hdom_sph (ρ, θ) ⟨Ioo_subset_Icc_self hρ, hθ⟩
    have hdu := (hmg_norm.smooth _ hm).differentiableAt (by simp)
    have hγd : HasDerivAt (fun r : ℝ => (Real.log r : ℂ) + (θ : ℂ) * I) ((ρ⁻¹ : ℝ) • (1 : ℂ)) ρ := by
      simpa [Complex.real_smul] using (Real.hasDerivAt_log hρ_pos.ne').ofReal_comp.add_const ((θ : ℂ) * I)
    have hc := hdu.hasFDerivAt.comp_hasDerivAt ρ hγd
    rw [map_smul, smul_eq_mul] at hc
    exact hc
  let instSC_M : SecondCountableTopology M := d.closedEmbedding.isEmbedding.secondCountableTopology
  obtain ⟨_, _, q_hit, hq_V, _, hq_t₂, hq_band⟩ :=
    thinSlab_disk_frontier_hits_band hY_norm_emb hY_norm_reg hY_norm_min
      d.openV H hH (r_lo := (4 / 5 : ℝ) * s) (r_hi := 3 * s) (θ_a := α₂) (θ_b := θ_b_sph)
      (t₁ := t₁) (t₂ := t₂) (by positivity)
      (by
        have hN2 : (22 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (show 22 ≤ N - 2 by omega)
        dsimp [θ_b_sph]; nlinarith only [hN2, Real.pi_pos])
      (by linarith only [ht₁_ge, hs_pos]) ht₁₂ (by linarith only [ht₂_lt_2s, hs_pos])
      (fun q hq => (by linarith only [ht₂_lt_2s, h4s_lt, hs_pos] : t₂ < R_loc).trans (hdist_fr q hq))
      (u := u_pol)
      (fun x hx => by
        have hρ_pos : 0 < x.1 := by linarith only [hx.1.1, hs_pos]
        have hcont_re : ContinuousAt (fun p : ℝ × ℝ => (Real.log p.1 : ℂ)) x :=
          ContinuousAt.comp Complex.continuous_ofReal.continuousAt
            (ContinuousAt.comp (Real.continuousAt_log hρ_pos.ne') continuous_fst.continuousAt)
        have hcont_im : ContinuousAt (fun p : ℝ × ℝ => (p.2 : ℂ) * I) x :=
          (Complex.continuous_ofReal.comp continuous_snd).continuousAt.mul continuousAt_const
        have hu_at : ContinuousAt u_norm ((fun p : ℝ × ℝ => (Real.log p.1 : ℂ) + (p.2 : ℂ) * I) x) :=
          (hmg_norm.smooth _ (hdom_sph x hx)).continuousAt
        exact (ContinuousAt.comp (g := u_norm)
          (f := fun p : ℝ × ℝ => (Real.log p.1 : ℂ) + (p.2 : ℂ) * I) hu_at (hcont_re.add hcont_im)).continuousWithinAt)
      (fun θ hθ ρ hρ => (hsph_deriv θ hθ ρ hρ).differentiableAt)
      (fun θ hθ ρ hρ => by
        have hρ_pos : 0 < ρ := by linarith only [hρ.1, hs_pos]
        rw [(hsph_deriv θ hθ ρ hρ).deriv, abs_mul, abs_inv, abs_of_pos hρ_pos]
        have hgr := hmg_norm.gradient _ (hdom_sph (ρ, θ) ⟨Ioo_subset_Icc_self hρ, hθ⟩)
        have hre : ((Real.log ρ : ℂ) + (θ : ℂ) * I).re = Real.log ρ := by simp
        have hexp : Real.exp (2 * Real.log ρ) = ρ ^ 2 := by
          rw [show 2 * Real.log ρ = Real.log ρ * 2 by ring, Real.exp_mul, Real.exp_log hρ_pos]; norm_num
        rw [hre, hexp] at hgr
        have hfd_abs : |fderiv ℝ u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I) 1| ≤ ε * ρ := by
          apply abs_le_of_sq_le_sq _ (mul_nonneg hε_pos.le hρ_pos.le)
          nlinarith only [hgr, sq_nonneg (fderiv ℝ u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I) I)]
        calc ρ⁻¹ * |fderiv ℝ u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I) 1|
            ≤ ρ⁻¹ * (ε * ρ) := mul_le_mul_of_nonneg_left hfd_abs (inv_nonneg.mpr hρ_pos.le)
          _ = ε := by field_simp [hρ_pos.ne']
          _ ≤ 1 / 100 := by linarith only [hε_milli])
      (fun ρ hρ θ hθ => by
        have hm1 := hdom_sph (ρ, θ) ⟨hρ, ⟨hθ.1, by linarith only [hθ.2, Real.pi_pos]⟩⟩
        have hm2 := hdom_sph (ρ, θ + 2 * Real.pi) ⟨hρ, ⟨by linarith only [hθ.1, Real.pi_pos], by linarith only [hθ.2]⟩⟩
        have heq : (Real.log ρ : ℂ) + (θ : ℂ) * I + logarithmicGraphStep =
            (Real.log ρ : ℂ) + ((θ + 2 * Real.pi : ℝ) : ℂ) * I := by simp [logarithmicGraphStep]; ring
        simpa [u_pol, heq] using hsep_norm _ hm1 (heq ▸ hm2))
      (fun θ hθ => by
        have hu := hheight_3s ((4 / 5 : ℝ) * s) ⟨by linarith only [hs_pos], by linarith only [hs_pos]⟩ θ (hθ_sub hθ)
        have hu_sq : u_pol ((4 / 5 : ℝ) * s, θ) ^ 2 ≤ ((176 / 100 : ℝ) * s) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
        nlinarith only [hu_sq, ht₁_ge, hs_pos])
      (fun ρ hρ θ hθ => by
        have hu := hheight_3s ρ ⟨by linarith only [hρ.1, hs_pos], hρ.2⟩ θ (hθ_sub hθ)
        linarith only [hu, ht₁_ge, hs_pos])
      (fun ρ hρ θ hθ => by
        have hu := hheight_3s ρ ⟨by linarith only [hρ.1, hs_pos], hρ.2⟩ θ (hθ_sub hθ)
        linarith only [hu, hρ.1, hs_pos])
      (fun x hx => by
        have hm := hdom_sph x hx
        have hρ_pos : 0 < x.1 := by linarith only [hx.1.1, hs_pos]
        refine ⟨g.Ψ ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I), hΨ_in_V _ hm, ?_⟩
        rw [hmg_norm.graph _ hm]
        have hexp_x : Complex.exp ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I) = (x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * I) := by
          rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ_pos]
        ext j; fin_cases j
        · simp [logarithmicGraph, otherHalfBandMap, hexp_x, Complex.exp_ofReal_mul_I_re]
        · simp [logarithmicGraph, otherHalfBandMap, hexp_x, Complex.exp_ofReal_mul_I_im]
        · simp [logarithmicGraph, otherHalfBandMap, u_pol])
      hp.memV (by simp; linarith only [ht₁_ge, hs_pos])
      (θ₀ := g.α + 2 * Real.pi)
      (by
        have hN2 : (22 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (show 22 ≤ N - 2 by omega)
        exact ⟨by dsimp [α₂]; linarith only [Real.pi_pos], by dsimp [θ_b_sph, α₂]; nlinarith only [hN2, Real.pi_pos]⟩)
      ⟨q_in, hq_in_t₁, by
        have hm := hdom_sph ((4 / 5 : ℝ) * s, g.α + 2 * Real.pi)
          ⟨⟨le_rfl, by linarith only [hs_pos]⟩,
           ⟨by dsimp [α₂]; linarith only [Real.pi_pos],
            by have hN2 : (22 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (show 22 ≤ N - 2 by omega)
               dsimp [θ_b_sph, α₂]; nlinarith only [hN2, Real.pi_pos]⟩⟩
        change L_norm (Y (g.Ψ ((Real.log ((4 / 5 : ℝ) * s) : ℂ) + ((g.α + 2 * Real.pi : ℝ) : ℂ) * I)) - Y y) = _
        rw [hmg_norm.graph _ hm]
        have hexp_q : Complex.exp ((Real.log ((4 / 5 : ℝ) * s) : ℂ) + ((g.α + 2 * Real.pi : ℝ) : ℂ) * I) =
            (((4 / 5 : ℝ) * s : ℝ) : ℂ) * Complex.exp (((g.α + 2 * Real.pi : ℝ) : ℂ) * I) := by
          rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by positivity : (0 : ℝ) < (4 / 5 : ℝ) * s)]
        ext j; fin_cases j
        · change (Complex.exp ((Real.log ((4 / 5 : ℝ) * s) : ℂ) + ((g.α + 2 * Real.pi : ℝ) : ℂ) * I)).re =
            (4 / 5 : ℝ) * s * Real.cos (g.α + 2 * Real.pi)
          rw [hexp_q, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]; ring
        · change (Complex.exp ((Real.log ((4 / 5 : ℝ) * s) : ℂ) + ((g.α + 2 * Real.pi : ℝ) : ℂ) * I)).im =
            (4 / 5 : ℝ) * s * Real.sin (g.α + 2 * Real.pi)
          rw [hexp_q, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im]; ring
        · simp [logarithmicGraph, otherHalfBandMap, u_pol]⟩
  have hq_B2 : q_hit ∈ thinSlabExtrinsicBallComponent Y V y (2 * s) := by
    have hsub : V ∩ (coordinateToEuclidean ∘ Y_norm) ⁻¹' ball 0 t₂ ⊆
        V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (2 * s) := by
      intro p hp'
      refine ⟨hp'.1, mem_ball.mpr ?_⟩
      have hd_eq : dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y)) =
          dist (coordinateToEuclidean (Y_norm p)) 0 := by
        rw [dist_zero_right, orthogonal_coord_norm_eq hL_orth, map_sub, dist_eq_norm]
      change dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y)) < 2 * s
      rw [hd_eq]; exact (mem_ball.mp hp'.2).trans ht₂_lt_2s
    exact connectedComponentIn_mono y hsub hq_t₂
  have hθ_b_sub : θ_b_sph - 2 * Real.pi = α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) := by dsimp [θ_b_sph]; ring
  rw [hθ_b_sub] at hq_band
  exact ⟨q_hit, hq_V, hq_B2, hq_band⟩

set_option maxHeartbeats 1600000 in
/-- Constructs `ThinSlabOtherHalfSheetData d g` under pure one-sided half-space `0 ≤ Y · 2`
plus the single-point height bound `Y y 2 ≤ halfSpacePropII13Beta C₂ * R_loc`. -/
theorem halfSpace_propII13_other_half_sheet
    {d₁ d₂ : ℝ} (hd₁ : 8 ≤ d₁) (hd₂_pos : 0 < d₂)
    (hIII24 : ∀ (M' : Type) [TopologicalSpace M'] [T2Space M'] [ChartedSpace ℂ M']
      [IsManifold 𝓘(ℝ,ℂ) ∞ M'] (Y' : M' → Fin 3 → ℝ),
      IsClosedEmbedding Y' →
      (∀ q, RegularImmersionChart Y' (chartAt ℂ q)) →
      (∀ q, coordinateMeanCurvature (Y' ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0) →
      ∀ (U : Set M') (r₀ : ℝ) (y₀ : ℂ),
        IsOpen U → 0 < r₀ → ‖y₀‖ = 5 * r₀ →
        (∃ D : closedBall (0 : ℂ) 1 ≃ₜ closure U, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D z).1 ∈ U) →
        (∀ q ∈ frontier U, d₁ * r₀ ≤ dist (coordinateToEuclidean (Y' q)) 0) →
        ∀ (σ₁ σ₂ : ℂ → M') (v₁ v₂ : ℂ → ℝ),
          ContinuousOn σ₁ (ball y₀ (3 * r₀)) → ContinuousOn σ₂ (ball y₀ (3 * r₀)) →
          (∀ w ∈ ball y₀ (3 * r₀),
            σ₁ w ∈ U ∧ σ₂ w ∈ U ∧
            Y' (σ₁ w) = euclideanGraph v₁ w ∧ Y' (σ₂ w) = euclideanGraph v₂ w ∧
            v₁ w < v₂ w ∧ ContDiffAt ℝ ∞ v₁ w ∧ ContDiffAt ℝ ∞ v₂ w ∧
            ‖fderiv ℝ v₁ w‖ ≤ d₂ ∧ ‖fderiv ℝ v₂ w‖ ≤ d₂) →
          (∃ w₁ ∈ ball y₀ (3 * r₀),
            dist (coordinateToEuclidean (Y' (σ₁ w₁))) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < d₂ * r₀) →
          (∃ w₂ ∈ ball y₀ (3 * r₀),
            dist (coordinateToEuclidean (Y' (σ₂ w₂))) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < d₂ * r₀) →
          (∃ p₁ ∈ σ₁ '' ball y₀ (3 * r₀), ∃ p₂ ∈ σ₂ '' ball y₀ (3 * r₀),
            JoinedIn (U ∩ (coordinateToEuclidean ∘ Y') ⁻¹' ball (0 : 𝔼) (3 * r₀)) p₁ p₂) →
          ∀ q ∈ U,
            dist (coordinateToEuclidean (Y' q)) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < r₀ →
            v₁ (spatialGraphProjection 0 1 (Y' q)) < Y' q 2 →
            Y' q 2 < v₂ (spatialGraphProjection 0 1 (Y' q)) →
            let K := connectedComponentIn
              (U ∩ (coordinateToEuclidean ∘ Y') ⁻¹'
                ball (coordinateToEuclidean ![y₀.re, y₀.im, 0]) r₀) q
            InjOn (spatialGraphProjection 0 1 ∘ Y') K ∧
            ∀ p ∈ K, Function.Injective
              (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y') ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)))
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    (hHS : ∀ q ∈ closure V, 0 ≤ Y q 2)
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hR_pos : 0 < R_loc) (hB : dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r)
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000)
    (hε_le : ε ≤ halfSpacePropII13Eps0 d₂)
    (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100)
    (hC₂_min : thinSlabPropII13C2Min d₁ ≤ C₂)
    (hscale : 8 * C₂ * halfSpacePropII13C0 * s < R_loc)
    (hy_h : Y y 2 ≤ halfSpacePropII13Beta C₂ * R_loc)
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃) :
    Nonempty (ThinSlabOtherHalfSheetData d g) := by
  classical
  have hs_pos : 0 < s := hp.s_pos
  have hC₂ : 8 ≤ C₂ := le_trans (le_max_left _ _) hC₂_min
  have hd₁_C₂ : 2 * d₁ ≤ C₂ := le_trans (le_max_right _ _) hC₂_min
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hε_ts : ε ≤ thinSlabPropII13Eps0 d₂ := le_trans hε_le (min_le_left _ _)
  have hε_loc : ε ≤ thinSlabLocalGraphEpsMax := le_trans hε_ts (min_le_left _ _)
  have hε_d₂ : ε ≤ d₂ / 100 := le_trans hε_ts (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_epsS : ε ≤ otherHalfEpsS / 100 :=
    le_trans hε_ts (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hε_tilt : ε ≤ halfSpacePropII13TiltMax / (40 * Real.pi) := le_trans hε_le (min_le_right _ _)
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * halfSpacePropII13C0 * s :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left halfSpacePropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have h4s_lt : 4 * s < R_loc := by
    have h1 : 8 * C₂ * 100 * s < R_loc :=
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left halfSpacePropII13C0_ge_100 (by positivity)) hs_pos.le).trans_lt hscale
    nlinarith only [h1, hC₂, hs_pos]
  -- Step 1: Sign-normalize `g`, extract global normal `N_V`, and inner entry `g_in_B2s`.
  obtain ⟨L_norm, u_norm, flipped, hL_orth, hchoice, hmg_norm, hsep_norm, hheight_s, hheight_3s,
    hheight_3ρ, hheight_cone, hrad_lip, h2val, ⟨V_s, c_s, hVs_unit, hVs_tilt_hs, hVs_cs, hVs_half⟩⟩ :=
    halfSpace_pairGraph_sign_norm_and_bounds d hHS hp hR_pos hN hε_pos hε_milli hε_epsS hε_tilt hNε
      hC₂ hscale hy_h g
  let Y_norm : M → Fin 3 → ℝ := fun q => L_norm (Y q - Y y)
  have hY_norm_emb : IsClosedEmbedding Y_norm :=
    L_norm.toHomeomorph.isClosedEmbedding.comp
      ((Homeomorph.subRight (Y y)).isClosedEmbedding.comp d.closedEmbedding)
  have hY_norm_reg : ∀ q : M, RegularImmersionChart Y_norm (chartAt ℂ q) := by
    intro q z hz
    obtain ⟨hsm, hinj⟩ := d.regular q z hz
    refine ⟨L_norm.contDiff.contDiffAt.comp _ (hsm.sub contDiffAt_const), ?_⟩
    have hfd : fderiv ℝ (Y_norm ∘ (chartAt ℂ q).symm) z =
        L_norm.toContinuousLinearMap.comp (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) z) :=
      (L_norm.hasFDerivAt.comp z ((hsm.differentiableAt (by simp)).hasFDerivAt.sub_const (Y y))).fderiv
    rw [hfd]; exact L_norm.injective.comp hinj
  have hY_norm_min : ∀ q : M, coordinateMeanCurvature (Y_norm ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0 := by
    intro q
    have heq : Y_norm ∘ (chartAt ℂ q).symm = fun w => (-L_norm (Y y)) + L_norm ((Y ∘ (chartAt ℂ q).symm) w) := by
      funext w; change L_norm (Y ((chartAt ℂ q).symm w) - Y y) = -L_norm (Y y) + L_norm (Y ((chartAt ℂ q).symm w))
      rw [map_sub]; abel
    rw [heq]; exact coordinate_minimal_orthogonal_affine L_norm hL_orth (-L_norm (Y y)) (d.minimal q)
  have hΨ_in_V : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N, g.Ψ w ∈ V :=
    fun w hw => (connectedComponentIn_subset _ _ (g.mapsTo_comp w hw)).1
  obtain ⟨N_V, hNV_cont, hNV_unit, hNV_up_g⟩ :=
    thinSlab_disk_global_unit_normal d L_norm hL_orth (by positivity)
      (by linarith only [hs_out, hs_pos]) (by omega : 1 ≤ N) hmg_norm hΨ_in_V
  have hg_in_B2s : ∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
      g.Ψ ((Real.log ((4 / 5 : ℝ) * s) : ℂ) + (θ : ℂ) * I) ∈
        thinSlabExtrinsicBallComponent Y V y (2 * s) :=
    thinSlab_pairGraph_enters_B2s d hp hB hε_pos hε_milli h4s_lt (by linarith only [hs_out, hs_pos])
      g hL_orth hmg_norm hheight_3s
  have hdist_fr : ∀ q ∈ frontier V, R_loc < dist (coordinateToEuclidean (Y_norm q)) 0 := by
    intro q hq
    have hsph : dist (coordinateToEuclidean (Y q)) 0 = 2 * r := mem_sphere.mp (d.frontierOnSphere q hq)
    have htri := dist_triangle (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) 0
    have heq : dist (coordinateToEuclidean (Y_norm q)) 0 =
        dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) := by
      rw [dist_zero_right, orthogonal_coord_norm_eq hL_orth, map_sub, dist_eq_norm]
    rw [heq]; linarith only [hsph, htri, hB]
  -- Step 2: Obtain sphere-hitting witness `q_hit ∈ Σ_{y, 2 * s}`.
  obtain ⟨q_hit, hq_hit_V, hq_hit_B2, hq_hit_band⟩ :=
    halfSpace_otherHalf_hit_B2s d hp hN hε_pos hε_milli hs_out h4s_lt g hL_orth
      hY_norm_emb hY_norm_reg hY_norm_min hdist_fr hmg_norm hsep_norm hheight_3s hΨ_in_V hg_in_B2s
  -- Step 3: Restrict to path-connected component `M_c = connectedComponentOpen y`.
  let M_c : TopologicalSpace.Opens M := DifferentialGeometry.connectedComponentOpen (I := 𝓘(ℝ,ℂ)) y
  let Y_sub : M_c → Fin 3 → ℝ := fun q => Y_norm q.1
  let V_sub : Set M_c := Subtype.val ⁻¹' V
  obtain ⟨hpath_Mc, hY_sub_emb, hY_sub_reg, hY_sub_min, hV_sub_open, hclV_sub, ⟨H_sub, hH_sub⟩, hfr_sub⟩ :=
    thinSlab_connectedComponent_submanifold d L_norm hL_orth hp.memV
  let Ψ₁_sub : ℂ → M_c := fun w =>
    if hw : w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N then
      ⟨g.Ψ w, hclV_sub (subset_closure (hΨ_in_V w hw))⟩
    else ⟨y, hclV_sub (subset_closure hp.memV)⟩
  let N_sub : M_c → 𝔼 := fun q => N_V q.1
  have hNV_sub_cont : ContinuousOn N_sub V_sub :=
    hNV_cont.comp continuous_subtype_val.continuousOn (fun _ h => h)
  have hNV_sub_unit : ∀ q ∈ V_sub, TubeUnitNormalAt Y_sub q (N_sub q) := by
    intro q hq
    have hq_src : q ∈ (chartAt ℂ q).source := mem_chart_source ℂ q
    have hq_t : (chartAt ℂ q) q ∈ (chartAt ℂ q).target := (chartAt ℂ q).map_source hq_src
    obtain ⟨h1, h2⟩ := tube_opens_chart_symm M_c q hq_t
    have heq : Y_sub ∘ (chartAt ℂ q).symm =ᶠ[𝓝 ((chartAt ℂ q) q)] Y_norm ∘ (chartAt ℂ q.1).symm := by
      filter_upwards [(chartAt ℂ q).open_target.mem_nhds hq_t] with w hw
      exact congrArg Y_norm (tube_opens_chart_symm M_c q hw).1
    have hval : (chartAt ℂ q) q = (chartAt ℂ q.1) q.1 := by
      have hsub : ((chartAt ℂ q).symm ((chartAt ℂ q) q) : M) = q.1 := congrArg Subtype.val ((chartAt ℂ q).left_inv hq_src)
      rw [h1] at hsub
      have := congrArg (chartAt ℂ q.1) hsub
      rwa [(chartAt ℂ q.1).right_inv h2] at this
    have hsign := tubeUnitNormalAt_eq (hY_norm_reg q.1) (mem_chart_source ℂ q.1) (hNV_unit q.1 hq)
    have hfd_eq : fderiv ℝ (coordinateToEuclidean ∘ (Y_sub ∘ (chartAt ℂ q).symm)) ((chartAt ℂ q) q) =
        fderiv ℝ (coordinateToEuclidean ∘ (Y_norm ∘ (chartAt ℂ q.1).symm)) ((chartAt ℂ q.1) q.1) := by
      rw [← hval]
      have heq_e : coordinateToEuclidean ∘ (Y_sub ∘ (chartAt ℂ q).symm) =ᶠ[𝓝 ((chartAt ℂ q) q)]
          coordinateToEuclidean ∘ (Y_norm ∘ (chartAt ℂ q.1).symm) :=
        heq.mono fun w hw => congrArg coordinateToEuclidean hw
      exact heq_e.fderiv_eq
    refine ⟨(hNV_unit q.1 hq).1, chartAt ℂ q, hY_sub_reg q, hq_src, fun v => ?_⟩
    rw [hfd_eq]
    have hperp_chart := tube_chart_normal_tangent (hY_norm_reg q.1)
      ((chartAt ℂ q.1).map_source (mem_chart_source ℂ q.1)) v
    rcases hsign with hpos | hneg
    · change ⟪N_V q.1, _⟫ = 0; rw [hpos]; exact hperp_chart
    · change ⟪N_V q.1, _⟫ = 0; rw [hneg, inner_neg_left, hperp_chart, neg_zero]
  have hcurv_sub : ∀ q : M_c, surfaceCurvatureScale Y_sub q = surfaceCurvatureScale Y q.1 := by
    intro q
    have hq_src : q ∈ (chartAt ℂ q).source := mem_chart_source ℂ q
    have hq_t : (chartAt ℂ q) q ∈ (chartAt ℂ q).target := (chartAt ℂ q).map_source hq_src
    obtain ⟨h1, h2⟩ := tube_opens_chart_symm M_c q hq_t
    have heq : Y_sub ∘ (chartAt ℂ q).symm =ᶠ[𝓝 ((chartAt ℂ q) q)] Y_norm ∘ (chartAt ℂ q.1).symm := by
      filter_upwards [(chartAt ℂ q).open_target.mem_nhds hq_t] with w hw
      exact congrArg Y_norm (tube_opens_chart_symm M_c q hw).1
    have hval : (chartAt ℂ q) q = (chartAt ℂ q.1) q.1 := by
      have hsub : ((chartAt ℂ q).symm ((chartAt ℂ q) q) : M) = q.1 := congrArg Subtype.val ((chartAt ℂ q).left_inv hq_src)
      rw [h1] at hsub
      have := congrArg (chartAt ℂ q.1) hsub
      rwa [(chartAt ℂ q.1).right_inv h2] at this
    have hsame : surfaceCurvatureScale Y_sub q = surfaceCurvatureScale Y_norm q.1 := by
      unfold surfaceCurvatureScale chartCurvatureScale chartGaussianCurvature
        chartScalarSecondFundamentalForm unitCrossNormal
      have hfd1 : fderiv ℝ (Y_sub ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) =
          fderiv ℝ (Y_norm ∘ (chartAt ℂ q.1).symm) ((chartAt ℂ q) q) := heq.fderiv_eq
      have hfd2 : iteratedFDeriv ℝ 2 (Y_sub ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) =
          iteratedFDeriv ℝ 2 (Y_norm ∘ (chartAt ℂ q.1).symm) ((chartAt ℂ q) q) :=
        (heq.iteratedFDeriv ℝ 2).self_of_nhds
      rw [hfd1, hfd2, hval]
    have hnorm_Y : surfaceCurvatureScale Y_norm q.1 = surfaceCurvatureScale Y q.1 := by
      have hfun : Y_norm = fun m => (-L_norm (Y y)) + L_norm (Y m) := by
        funext m; change L_norm (Y m - Y y) = _; rw [map_sub]; abel
      rw [hfun]
      exact thinSlab_surfaceCurvatureScale_orthogonal_affine L_norm hL_orth (-L_norm (Y y)) q.1
    exact hsame.trans hnorm_Y
  have hmg_sub : AlmostFlatMultigraph Y_sub (surfaceCurvatureScale Y_sub)
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ₁_sub u_norm (s / 4) (R_loc / (2 * C₂)) g.α N ε :=
    { orthogonal := fun _ _ => rfl
      continuous := by
        have h1 : ContinuousOn (fun w => (Ψ₁_sub w).1) (almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N) :=
          hmg_norm.continuous.congr fun w hw => by simp only [Ψ₁_sub, hw, ↓reduceDIte]
        exact continuousOn_iff_continuous_domRestrict.mpr
          (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp h1) _)
      graph := fun w hw => by
        simp only [ContinuousLinearEquiv.refl_apply, Y_sub, Ψ₁_sub, hw, ↓reduceDIte]
        exact hmg_norm.graph w hw
      smooth := hmg_norm.smooth
      minimal := hmg_norm.minimal
      gradient := hmg_norm.gradient
      curvature := fun w hw => by
        rw [hcurv_sub]; simp only [Ψ₁_sub, hw, ↓reduceDIte]; exact hmg_norm.curvature w hw }
  -- Step 4: Extended strip parameters with `ρstar := (1 / 8) * R_loc / C₂` for full `ball a (1/8)` margin!
  let r_in_ext : ℝ := (21 / 32 : ℝ) * s
  let r_out_ext : ℝ := (7 / 24 : ℝ) * R_loc / C₂
  let ρstar : ℝ := (1 / 8 : ℝ) * R_loc / C₂
  let φ_a : ℝ := g.α + Real.pi / 2
  let φ_b : ℝ := g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) - Real.pi / 2
  let u_pol : ℝ × ℝ → ℝ := fun x => u_norm ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)
  let α₂ : ℝ := g.α + Real.pi
  let U_ext : Set ℂ := thinSlabOtherHalfUExt s R_loc C₂ g.α N
  have hr_in_ext_pos : 0 < r_in_ext := by dsimp [r_in_ext]; positivity
  have hρstar_pos : 0 < ρstar := by dsimp [ρstar]; positivity
  have hr_ext_lt : r_in_ext < r_out_ext := by
    dsimp [r_in_ext, r_out_ext]
    have h1 : (7 / 24 : ℝ) * R_loc / C₂ = (7 / 12 : ℝ) * (R_loc / (2 * C₂)) := by ring
    linarith only [h1, hs_out, hs_pos]
  have hmargin_in : s / 4 < (2 / 5 : ℝ) * r_in_ext := by dsimp [r_in_ext]; linarith only [hs_pos]
  have hmargin_out : (8 / 5 : ℝ) * r_out_ext < R_loc / (2 * C₂) := by
    dsimp [r_out_ext]
    have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
    have h1 : (8 / 5 : ℝ) * ((7 / 24 : ℝ) * R_loc / C₂) = (7 / 15 : ℝ) * (R_loc / C₂) := by ring
    have h2 : R_loc / (2 * C₂) = (1 / 2 : ℝ) * (R_loc / C₂) := by ring
    linarith only [hpos, h1, h2]
  have hmargin_lo : g.α + 1 ≤ φ_a := by dsimp [φ_a]; linarith only [Real.pi_gt_three]
  have hmargin_hi : φ_b + 2 * Real.pi + 1 ≤ g.α + 2 * Real.pi * (N : ℝ) := by
    have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
    dsimp [φ_b]; nlinarith only [hN1, Real.pi_gt_three]
  have hdom_ext_g : ∀ x ∈ Icc r_in_ext r_out_ext ×ˢ Icc φ_a (φ_b + 2 * Real.pi),
      (Real.log x.1 : ℂ) + (x.2 : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
    intro x hx
    have hρ_pos : 0 < x.1 := hr_in_ext_pos.trans_le hx.1.1
    refine ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hmargin_in, hx.1.1, hr_in_ext_pos]),
            by simp; exact Real.log_lt_log hρ_pos (by linarith only [hmargin_out, hx.1.2, hr_in_ext_pos, hr_ext_lt]),
            by simp; linarith only [hmargin_lo, hx.2.1],
            by simp; linarith only [hmargin_hi, hx.2.2]⟩
  obtain ⟨hLoc_sub, hNV_ne_E1_sub⟩ :=
    thinSlab_local_horiz_graph_of_cm1_thmIII24 hY_sub_emb hY_sub_reg hY_sub_min
      hV_sub_open H_sub hH_sub hNV_sub_unit (by positivity) hmg_sub
      (fun w hw => by simp only [mem_preimage, Ψ₁_sub, hw, ↓reduceDIte]; exact hΨ_in_V w hw)
      hsep_norm hr_in_ext_pos hmargin_in hmargin_out hmargin_lo hmargin_hi
      hd₁ hd₂_pos hIII24 hε_pos hε_d₂ hε_milli
      (fun ρ hρ φ hφ q hq_fr => by
        have hdist_R := hdist_fr q.1 (hfr_sub q hq_fr)
        have hm1 := hdom_ext_g (ρ, φ) ⟨Ioo_subset_Icc_self hρ, ⟨hφ.1.le, by linarith only [hφ.2, Real.pi_pos]⟩⟩
        have hm2 := hdom_ext_g (ρ, φ + 2 * Real.pi) ⟨Ioo_subset_Icc_self hρ, ⟨by linarith only [hφ.1, Real.pi_pos], by linarith only [hφ.2]⟩⟩
        have hρ_pos : 0 < ρ := hr_in_ext_pos.trans hρ.1
        have hu1 := hheight_3ρ _ hm1 (by simp [Real.exp_log hρ_pos]; exact hρ.1.le)
        have hu2 := hheight_3ρ _ hm2 (by simp [Real.exp_log hρ_pos]; exact hρ.1.le)
        have hre1 : ((Real.log ρ : ℂ) + (φ : ℂ) * I).re = Real.log ρ := by simp
        have hre2 : ((Real.log ρ : ℂ) + ((φ + 2 * Real.pi : ℝ) : ℂ) * I).re = Real.log ρ := by simp
        rw [hre1, Real.exp_log hρ_pos] at hu1
        rw [hre2, Real.exp_log hρ_pos] at hu2
        set z_mid := (u_norm ((Real.log ρ : ℂ) + (φ : ℂ) * I) +
          u_norm ((Real.log ρ : ℂ) + ((φ + 2 * Real.pi : ℝ) : ℂ) * I)) / 2
        have hz_le : |z_mid| ≤ 3 * ρ := by
          dsimp [z_mid]; rw [abs_le]
          exact ⟨by linarith only [(abs_le.mp hu1).1, (abs_le.mp hu2).1],
                 by linarith only [(abs_le.mp hu1).2, (abs_le.mp hu2).2]⟩
        have hnorm_z : dist (coordinateToEuclidean (![0, 0, z_mid] : Fin 3 → ℝ)) 0 = |z_mid| := by
          rw [dist_zero_right]
          apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
          rw [sq_abs, ← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply,
            EuclideanSpace.inner_toLp_toLp, star_trivial]
          simp [dotProduct, Fin.sum_univ_three]; ring
        have htri := dist_triangle (coordinateToEuclidean (Y_sub q)) (coordinateToEuclidean ![0, 0, z_mid]) 0
        have hcoeff : (d₁ / 5 + 3) * ρ < R_loc := by
          have h1 : d₁ / 5 + 3 ≤ (1 / 2 : ℝ) * C₂ := by linarith only [hd₁_C₂, hC₂]
          have h2 : (d₁ / 5 + 3) * ρ ≤ ((1 / 2 : ℝ) * C₂) * ((7 / 24 : ℝ) * R_loc / C₂) :=
            mul_le_mul h1 hρ.2.le hρ_pos.le (by positivity)
          have h3 : ((1 / 2 : ℝ) * C₂) * ((7 / 24 : ℝ) * R_loc / C₂) = (7 / 48 : ℝ) * R_loc := by
            field_simp [hC₂_pos.ne']; ring
          linarith only [h2, h3, hR_pos]
        change (d₁ / 5) * ρ ≤ dist (coordinateToEuclidean (Y_sub q)) (coordinateToEuclidean ![0, 0, z_mid])
        change R_loc < dist (coordinateToEuclidean (Y_sub q)) 0 at hdist_R
        linarith only [htri, hdist_R, hnorm_z, hz_le, hcoeff])
  -- Step 5: Verify `halfSpace_otherHalf_propII13_complete` hypotheses on `M_c`!
  have hB_ext : OtherHalfBand r_in_ext r_out_ext φ_a φ_b u_pol :=
    { r_in_pos := hr_in_ext_pos
      radii := hr_ext_lt
      angles := by
        have hN1 : (23 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 23 ≤ N - 1 by omega)
        dsimp [φ_a, φ_b]; nlinarith only [hN1, Real.pi_pos]
      continuousU := fun x hx => by
        have hρ_pos : 0 < x.1 := hr_in_ext_pos.trans_le hx.1.1
        have hcont_re : ContinuousAt (fun p : ℝ × ℝ => (Real.log p.1 : ℂ)) x :=
          ContinuousAt.comp Complex.continuous_ofReal.continuousAt
            (ContinuousAt.comp (Real.continuousAt_log hρ_pos.ne') continuous_fst.continuousAt)
        have hcont_im : ContinuousAt (fun p : ℝ × ℝ => (p.2 : ℂ) * I) x :=
          (Complex.continuous_ofReal.comp continuous_snd).continuousAt.mul continuousAt_const
        have hu_at : ContinuousAt u_norm ((fun p : ℝ × ℝ => (Real.log p.1 : ℂ) + (p.2 : ℂ) * I) x) :=
          (hmg_norm.smooth _ (hdom_ext_g x hx)).continuousAt
        exact (ContinuousAt.comp (g := u_norm)
          (f := fun p : ℝ × ℝ => (Real.log p.1 : ℂ) + (p.2 : ℂ) * I) hu_at (hcont_re.add hcont_im)).continuousWithinAt
      strictSep := fun ρ hρ φ hφ => by
        have hm1 := hdom_ext_g (ρ, φ) ⟨hρ, ⟨hφ.1, by linarith only [hφ.2, Real.pi_pos]⟩⟩
        have hm2 := hdom_ext_g (ρ, φ + 2 * Real.pi) ⟨hρ, ⟨by linarith only [hφ.1, Real.pi_pos], by linarith only [hφ.2]⟩⟩
        have heq : (Real.log ρ : ℂ) + (φ : ℂ) * I + logarithmicGraphStep =
            (Real.log ρ : ℂ) + ((φ + 2 * Real.pi : ℝ) : ℂ) * I := by simp [logarithmicGraphStep]; ring
        simpa [u_pol, heq] using hsep_norm _ hm1 (heq ▸ hm2) }
  have hNonempty_sub : (otherHalfBandSpace r_in_ext r_out_ext φ_a φ_b u_pol ∩ Y_sub '' V_sub).Nonempty := by
    refine ⟨Y_norm q_hit, ?_, ⟨⟨q_hit, hclV_sub (subset_closure hq_hit_V)⟩, hq_hit_V, rfl⟩⟩
    obtain ⟨⟨ρ_h, φ_h, z_h⟩, ⟨hρ_h, hφ_h, hlo_h, hhi_h⟩, hEq_h⟩ := hq_hit_band
    have hN2 : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 1)
    refine ⟨(ρ_h, φ_h, z_h), ⟨⟨by dsimp [r_in_ext]; linarith only [hρ_h.1, hs_pos],
      by dsimp [r_out_ext]
         have h1 : (7 / 24 : ℝ) * R_loc / C₂ = (7 / 12 : ℝ) * (R_loc / (2 * C₂)) := by ring
         linarith only [hρ_h.2, hs_out, hs_pos, h1]⟩,
      ⟨by dsimp [φ_a, α₂] at hφ_h ⊢; linarith only [hφ_h.1, Real.pi_pos],
       by dsimp [φ_b, α₂] at hφ_h ⊢; nlinarith only [hφ_h.2, hN2, Real.pi_pos]⟩,
      hlo_h, hhi_h⟩, hEq_h⟩
  have hCs_bound : otherHalfCs * (4 * s) ≤ ρstar / 4 := by
    have hC₀_ge : 16 * otherHalfCs ≤ halfSpacePropII13C0 :=
      (le_max_right _ _ : 16 * otherHalfCs ≤ thinSlabPropII13C0).trans halfSpacePropII13C0_ge_thinSlab
    have h1 : 8 * C₂ * (16 * otherHalfCs) * s < R_loc :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₀_ge (by positivity)) hs_pos.le).trans_lt hscale
    have h2 : otherHalfCs * (4 * s) < R_loc / (32 * C₂) := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 32 * C₂)]
      nlinarith only [h1]
    have h3 : R_loc / (32 * C₂) = ρstar / 4 := by dsimp [ρstar]; ring
    linarith only [h2, h3]
  let H_slab : ℝ := otherHalfLemmaBHMax ρstar / 2
  have hH_pos : 0 < H_slab := div_pos (otherHalfLemmaBHMax_pos hρstar_pos) two_pos
  have hH_eq : H_slab / 4 = (otherHalfLemmaBHMax 1 / (64 * C₂)) * R_loc := by
    dsimp [H_slab, ρstar]; rw [otherHalfLemmaBHMax_scale]; field_simp [hC₂_pos.ne']; ring
  let M_u : ℝ := 2 * s + ε * r_out_ext
  have hMu_nn : 0 ≤ M_u := by dsimp [M_u, r_out_ext]; positivity
  have hMu_H : M_u ≤ H_slab / 4 := by
    rw [hH_eq]
    have hH1_pos : 0 < otherHalfLemmaBHMax 1 := otherHalfLemmaBHMax_pos zero_lt_one
    have hC0_H : 256 / otherHalfLemmaBHMax 1 ≤ halfSpacePropII13C0 :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h1 : 8 * C₂ * (256 / otherHalfLemmaBHMax 1) * s < R_loc :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC0_H (by positivity)) hs_pos.le).trans_lt hscale
    have h2s : 2 * s ≤ (otherHalfLemmaBHMax 1 / (128 * C₂)) * R_loc := by
      have hm := mul_le_mul_of_nonneg_left h1.le (by positivity : (0 : ℝ) ≤ otherHalfLemmaBHMax 1 / (128 * C₂))
      have heq : (otherHalfLemmaBHMax 1 / (128 * C₂)) * (8 * C₂ * (256 / otherHalfLemmaBHMax 1) * s) = 16 * s := by
        field_simp [hC₂_pos.ne', hH1_pos.ne']; ring
      linarith only [hm, heq, hs_pos]
    have hε_H : ε ≤ otherHalfLemmaBHMax 1 / 64 := by
      have h1' : halfSpacePropII13TiltMax ≤ otherHalfLemmaBHMax 1 / 16 := min_le_right _ _
      have hpi3 : 3 < Real.pi := Real.pi_gt_three
      have h2' : halfSpacePropII13TiltMax / (40 * Real.pi) ≤ (otherHalfLemmaBHMax 1 / 16) / (40 * 3) := by
        exact div_le_div₀ (by positivity) h1' (by norm_num) (by linarith only [hpi3])
      linarith only [hε_tilt, h2', hH1_pos]
    have hεr : ε * r_out_ext ≤ (otherHalfLemmaBHMax 1 / (128 * C₂)) * R_loc := by
      dsimp [r_out_ext]
      have hm := mul_le_mul_of_nonneg_right hε_H (by positivity : (0 : ℝ) ≤ (7 / 24 : ℝ) * R_loc / C₂)
      have heq : (otherHalfLemmaBHMax 1 / 64) * ((7 / 24 : ℝ) * R_loc / C₂) =
          (7 / 1536 : ℝ) * (otherHalfLemmaBHMax 1 * R_loc / C₂) := by ring
      have heq2 : (otherHalfLemmaBHMax 1 / (128 * C₂)) * R_loc =
          (12 / 1536 : ℝ) * (otherHalfLemmaBHMax 1 * R_loc / C₂) := by ring
      have hnn : 0 ≤ otherHalfLemmaBHMax 1 * R_loc / C₂ := by positivity
      linarith only [hm, heq, heq2, hnn]
    have hsum : (otherHalfLemmaBHMax 1 / (128 * C₂)) * R_loc + (otherHalfLemmaBHMax 1 / (128 * C₂)) * R_loc =
        (otherHalfLemmaBHMax 1 / (64 * C₂)) * R_loc := by ring
    dsimp [M_u]; linarith only [h2s, hεr, hsum]
  have hcs_H : |⟪V_s, c_s⟫| ≤ H_slab / 4 := by
    rw [hVs_cs, hH_eq]
    have hβ_H : halfSpacePropII13Beta C₂ ≤ otherHalfLemmaBHMax 1 / (64 * C₂) :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    exact hy_h.trans (mul_le_mul_of_nonneg_right hβ_H hR_pos.le)
  have hTilt_H : 2 * ρstar * ‖verticalUnit - V_s‖ ≤ H_slab / 4 := by
    have ht1 : ‖verticalUnit - V_s‖ ≤ otherHalfLemmaBHMax 1 / 16 := hVs_tilt_hs.trans (min_le_right _ _)
    have hm := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ 2 * ρstar)
    have heq : 2 * ρstar * (otherHalfLemmaBHMax 1 / 16) = H_slab / 4 := by
      dsimp only [H_slab]; rw [otherHalfLemmaBHMax_scale ρstar]; ring
    linarith only [hm, heq]
  have hCs_H : otherHalfCs * (4 * s) ≤ H_slab / 4 := by
    rw [hH_eq]
    have hH1_pos : 0 < otherHalfLemmaBHMax 1 := otherHalfLemmaBHMax_pos zero_lt_one
    have hC0_cs : 256 * otherHalfCs / otherHalfLemmaBHMax 1 ≤ halfSpacePropII13C0 :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have h1 : 8 * C₂ * (256 * otherHalfCs / otherHalfLemmaBHMax 1) * s < R_loc :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC0_cs (by positivity)) hs_pos.le).trans_lt hscale
    have hm := mul_le_mul_of_nonneg_left h1.le (by positivity : (0 : ℝ) ≤ otherHalfLemmaBHMax 1 / (64 * C₂))
    have heq : (otherHalfLemmaBHMax 1 / (64 * C₂)) * (8 * C₂ * (256 * otherHalfCs / otherHalfLemmaBHMax 1) * s) =
        32 * (otherHalfCs * s) := by
      field_simp [hC₂_pos.ne', hH1_pos.ne']; ring
    have hcs_pos : 0 < otherHalfCs := lt_trans (by norm_num) otherHalfCs_gt_two
    nlinarith only [hm, heq, hcs_pos, hs_pos]
  have hu_bound : ∀ x ∈ Icc (4 * s) r_out_ext ×ˢ Icc φ_a (φ_b + 2 * Real.pi), |u_pol x| ≤ M_u := by
    intro x hx
    have hθ_dom : x.2 ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)) :=
      ⟨by linarith only [hmargin_lo, hx.2.1], by linarith only [hmargin_hi, hx.2.2]⟩
    have hρ_dom : x.1 ∈ Ioo (s / 4) (R_loc / (2 * C₂)) :=
      ⟨by linarith only [hx.1.1, hs_pos], by linarith only [hx.1.2, hmargin_out, hr_in_ext_pos, hr_ext_lt]⟩
    have hs_dom : s ∈ Ioo (s / 4) (R_loc / (2 * C₂)) :=
      ⟨by linarith only [hs_pos], by linarith only [hs_out, hs_pos]⟩
    have h1 := hrad_lip x.2 hθ_dom x.1 hρ_dom s hs_dom
    have h2 := hheight_s x.2 hθ_dom
    have habs : |x.1 - s| ≤ r_out_ext := by
      rw [abs_of_nonneg (by linarith only [hx.1.1, hs_pos])]; linarith only [hx.1.2, hs_pos]
    have htri := abs_add_le (u_pol x - u_norm ((Real.log s : ℂ) + (x.2 : ℂ) * I))
      (u_norm ((Real.log s : ℂ) + (x.2 : ℂ) * I))
    rw [sub_add_cancel] at htri
    have hm := mul_le_mul_of_nonneg_left habs hε_pos.le
    dsimp [u_pol, M_u] at htri ⊢
    linarith only [htri, h1, h2, hm, hs_pos]
  have hu_lip_r : ∀ φ ∈ Icc φ_a (φ_b + 2 * Real.pi), ∀ ρ₁ ∈ Icc (4 * s) r_out_ext, ∀ ρ₂ ∈ Icc (4 * s) r_out_ext,
      |u_pol (ρ₁, φ) - u_pol (ρ₂, φ)| ≤ (1 / 100 : ℝ) * |ρ₁ - ρ₂| := by
    intro φ hφ ρ₁ hρ₁ ρ₂ hρ₂
    have hθ_dom : φ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)) :=
      ⟨by linarith only [hmargin_lo, hφ.1], by linarith only [hmargin_hi, hφ.2]⟩
    have hρ₁_dom : ρ₁ ∈ Ioo (s / 4) (R_loc / (2 * C₂)) :=
      ⟨by linarith only [hρ₁.1, hs_pos], by linarith only [hρ₁.2, hmargin_out, hr_in_ext_pos, hr_ext_lt]⟩
    have hρ₂_dom : ρ₂ ∈ Ioo (s / 4) (R_loc / (2 * C₂)) :=
      ⟨by linarith only [hρ₂.1, hs_pos], by linarith only [hρ₂.2, hmargin_out, hr_in_ext_pos, hr_ext_lt]⟩
    have h1 := hrad_lip φ hθ_dom ρ₁ hρ₁_dom ρ₂ hρ₂_dom
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith only [hε_milli]) (abs_nonneg _))
  -- Radial Lipschitz callback `hLipG` on `Icc (77 * ρstar / 64) (15 * ρstar / 8)` via `thinSlab_interleaved_graph_almost_flat`!
  have hU_ext_open : IsOpen U_ext := by
    have h1 : U_ext = {w : ℂ | Real.log r_in_ext < w.re} ∩ {w : ℂ | w.re < Real.log r_out_ext} ∩
        {w : ℂ | φ_a < w.im} ∩ {w : ℂ | w.im < φ_b} := by
      ext w; simp [U_ext, thinSlabOtherHalfUExt, r_in_ext, r_out_ext, φ_a, φ_b, and_assoc]
    rw [h1]
    exact (((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).inter
      (isOpen_lt continuous_const Complex.continuous_im)).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hU_ext_strip : ∀ w ∈ U_ext, (Real.exp w.re, w.im) ∈ otherHalfBandStrip r_in_ext r_out_ext φ_a φ_b := fun w hw =>
    ⟨⟨by rw [← Real.exp_log hr_in_ext_pos]; exact Real.exp_lt_exp.mpr hw.1,
      by rw [← Real.exp_log (hr_in_ext_pos.trans hr_ext_lt)]; exact Real.exp_lt_exp.mpr hw.2.1⟩,
     ⟨hw.2.2.1, hw.2.2.2⟩⟩
  have hU_ext_sub_g : ∀ w ∈ U_ext,
      w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N ∧
      w + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
    intro w hw
    have hst := hU_ext_strip w hw
    have hm1 := hdom_ext_g (Real.exp w.re, w.im) ⟨Ioo_subset_Icc_self hst.1, ⟨hst.2.1.le, by linarith only [hst.2.2, Real.pi_pos]⟩⟩
    have hm2 := hdom_ext_g (Real.exp w.re, w.im + 2 * Real.pi) ⟨Ioo_subset_Icc_self hst.1, ⟨by linarith only [hst.2.1, Real.pi_pos], by linarith only [hst.2.2]⟩⟩
    have heq1 : (Real.log (Real.exp w.re) : ℂ) + (w.im : ℂ) * I = w := by rw [Real.log_exp]; exact Complex.re_add_im w
    have heq2 : (Real.log (Real.exp w.re) : ℂ) + ((w.im + 2 * Real.pi : ℝ) : ℂ) * I = w + logarithmicGraphStep := by
      rw [Real.log_exp]; simp [logarithmicGraphStep]; linear_combination Complex.re_add_im w
    exact ⟨heq1 ▸ hm1, heq2 ▸ hm2⟩
  have hLipG_sub : ∀ g2 : ℝ × ℝ → ℝ, ContinuousOn g2 (otherHalfBandStrip r_in_ext r_out_ext φ_a φ_b) →
      (∀ x ∈ otherHalfBandStrip r_in_ext r_out_ext φ_a φ_b, u_pol (x.1, x.2 + 2 * Real.pi) < g2 x ∧ g2 x < u_pol x) →
      (∀ x ∈ otherHalfBandStrip r_in_ext r_out_ext φ_a φ_b, ∃ q ∈ V_sub, Y_sub q = otherHalfBandMap (x.1, x.2, g2 x)) →
      ∀ φ ∈ ({φ_b - Real.pi / 4, φ_a + Real.pi / 4} : Set ℝ),
        ∀ ρ₁ ∈ Icc (77 * ρstar / 64) (15 * ρstar / 8), ∀ ρ₂ ∈ Icc (77 * ρstar / 64) (15 * ρstar / 8),
        |g2 (ρ₁, φ) - g2 (ρ₂, φ)| ≤ (1 / 100 : ℝ) * |ρ₁ - ρ₂| := by
    intro g2 hg2_cont hg2_bt hg2_inV φ hφ ρ₁ hρ₁ ρ₂ hρ₂
    let u2 : ℂ → ℝ := fun w => g2 (Real.exp w.re, w.im)
    have hΨ2_ex : ∀ w ∈ U_ext, ∃ q ∈ V_sub, Y_sub q = logarithmicGraph u2 w := by
      intro w hw
      obtain ⟨q, hqV, hYq⟩ := hg2_inV (Real.exp w.re, w.im) (hU_ext_strip w hw)
      refine ⟨q, hqV, hYq.trans ?_⟩
      ext j; fin_cases j <;> simp [otherHalfBandMap, logarithmicGraph, u2, Complex.exp_re, Complex.exp_im]
    let Ψ2 : ℂ → M_c := fun w => if hw : w ∈ U_ext then Classical.choose (hΨ2_ex w hw) else ⟨y, hclV_sub (subset_closure hp.memV)⟩
    have hΨ2_inV : ∀ w ∈ U_ext, Ψ2 w ∈ V_sub := fun w hw => by
      simp only [Ψ2, hw, ↓reduceDIte]; exact (Classical.choose_spec (hΨ2_ex w hw)).1
    have hΨ2_graph : ∀ w ∈ U_ext, Y_sub (Ψ2 w) = logarithmicGraph u2 w := fun w hw => by
      simp only [Ψ2, hw, ↓reduceDIte]; exact (Classical.choose_spec (hΨ2_ex w hw)).2
    have hΨ2_cont : ContinuousOn Ψ2 U_ext := by
      have hu2_cont : ContinuousOn u2 U_ext :=
        hg2_cont.comp ((Real.continuous_exp.comp Complex.continuous_re).prodMk Complex.continuous_im).continuousOn
          hU_ext_strip
      have hlog_cont : ContinuousOn (logarithmicGraph u2) U_ext := by
        rw [continuousOn_pi]; intro i; fin_cases i
        · exact (Complex.continuous_re.comp Complex.continuous_exp).continuousOn
        · exact (Complex.continuous_im.comp Complex.continuous_exp).continuousOn
        · exact hu2_cont
      rw [hY_sub_emb.isEmbedding.continuousOn_iff]
      exact hlog_cont.congr hΨ2_graph
    have hΨ2_norm : ∀ w ∈ U_ext, (N_sub (Ψ2 w)).ofLp 2 ≠ 0 := by
      intro w hw
      have hst := hU_ext_strip w hw
      have hbt := hg2_bt _ hst
      have hmem : Y_sub (Ψ2 w) ∈ otherHalfBandSpace r_in_ext r_out_ext φ_a φ_b u_pol := by
        refine ⟨(Real.exp w.re, w.im, u2 w), ⟨hst.1, hst.2, hbt.1, hbt.2⟩, ?_⟩
        rw [hΨ2_graph w hw]
        ext j; fin_cases j <;> simp [otherHalfBandMap, logarithmicGraph, Complex.exp_re, Complex.exp_im]
      exact hNV_ne_E1_sub (Ψ2 w) (hΨ2_inV w hw) hmem
    have hΨ2_bt : ∀ w ∈ U_ext, u_norm (w + logarithmicGraphStep) < u2 w ∧ u2 w < u_norm w := by
      intro w hw
      have hbt := hg2_bt _ (hU_ext_strip w hw)
      have heq1 : (Real.log (Real.exp w.re) : ℂ) + (w.im : ℂ) * I = w := by rw [Real.log_exp]; exact Complex.re_add_im w
      have heq2 : (Real.log (Real.exp w.re) : ℂ) + ((w.im + 2 * Real.pi : ℝ) : ℂ) * I = w + logarithmicGraphStep := by
        rw [Real.log_exp]; simp [logarithmicGraphStep]; linear_combination Complex.re_add_im w
      dsimp only [u_pol] at hbt; rw [heq1, heq2] at hbt; exact hbt
    have hN_perp : ∀ w ∈ U_ext, ∀ v : ℂ,
        ⟪fderiv ℝ ((coordinateToEuclidean ∘ Y_sub) ∘ (chartAt ℂ (Ψ2 w)).symm)
          ((chartAt ℂ (Ψ2 w)) (Ψ2 w)) v, N_sub (Ψ2 w)⟫ = 0 := by
      intro w hw v
      have hsign := tubeUnitNormalAt_eq (hY_sub_reg (Ψ2 w)) (mem_chart_source ℂ (Ψ2 w))
        (hNV_sub_unit (Ψ2 w) (hΨ2_inV w hw))
      have hperp := tube_chart_normal_tangent (hY_sub_reg (Ψ2 w))
        ((chartAt ℂ (Ψ2 w)).map_source (mem_chart_source ℂ (Ψ2 w))) v
      rw [real_inner_comm]
      rcases hsign with hpos | hneg
      · rw [hpos]; exact hperp
      · rw [hneg, inner_neg_left]; exact neg_eq_zero.mpr hperp
    -- Choose 1-sheet angle window `α_sub` containing `φ` with `1/8` margin inside `(φ_a, φ_b)`!
    let α_sub : ℝ := if φ = φ_b - Real.pi / 4 then φ_b - 2 * Real.pi - Real.pi / 8 else φ_a + Real.pi / 8
    have hN1 : (23 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 23 ≤ N - 1 by omega)
    have hφ_span_big : φ_a + 20 * Real.pi ≤ φ_b := by dsimp [φ_a, φ_b]; nlinarith only [hN1, Real.pi_pos]
    have hα_margin : φ_a + 1 / 8 < α_sub ∧ α_sub + 2 * Real.pi * ((1 : ℕ) : ℝ) + 1 / 8 < φ_b := by
      dsimp [α_sub]; split_ifs
      · constructor <;> linarith only [hφ_span_big, Real.pi_gt_three]
      · constructor <;> linarith only [hφ_span_big, Real.pi_gt_three]
    have hφ_in_sub : φ ∈ Ioo α_sub (α_sub + 2 * Real.pi * ((1 : ℕ) : ℝ)) := by
      rcases hφ with rfl | rfl
      · simp only [α_sub, ↓reduceIte, Nat.cast_one, mul_one]
        exact ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
      · have hne : φ_a + Real.pi / 4 ≠ φ_b - Real.pi / 4 := by linarith only [hφ_span_big, Real.pi_pos]
        simp only [α_sub, hne, ↓reduceIte, Nat.cast_one, mul_one]
        exact ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
    have hmargin_sub : ∀ a ∈ almostFlatLogRegion ρstar (2 * ρstar) α_sub 1, ball a (1 / 8) ⊆ U_ext := by
      intro a ha w hw
      have hdist : ‖w - a‖ < 1 / 8 := by simpa [mem_ball, dist_eq_norm] using hw
      have hre_abs : |w.re - a.re| < 1 / 8 := lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (w - a)) hdist
      have him_abs : |w.im - a.im| < 1 / 8 := lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (w - a)) hdist
      have hexp8 := exp_one_eighth_lt_eight_sevenths'
      have hlog_in : Real.log r_in_ext + 1 / 8 < Real.log ρstar := by
        have h1 : r_in_ext * Real.exp (1 / 8 : ℝ) < ρstar := by
          dsimp [r_in_ext, ρstar]
          have hmul := mul_lt_mul_of_pos_left hexp8 (by positivity : (0 : ℝ) < (21 / 32 : ℝ) * s)
          have hrew : (1 / 8 : ℝ) * R_loc / C₂ = (1 / 4 : ℝ) * (R_loc / (2 * C₂)) := by ring
          linarith only [hmul, hs_out, hs_pos, hrew]
        rw [← Real.log_exp (1 / 8 : ℝ), ← Real.log_mul hr_in_ext_pos.ne' (Real.exp_pos _).ne']
        exact Real.log_lt_log (by positivity) h1
      have hlog_out : Real.log (2 * ρstar) + 1 / 8 < Real.log r_out_ext := by
        have h1 : (2 * ρstar) * Real.exp (1 / 8 : ℝ) < r_out_ext := by
          dsimp [ρstar, r_out_ext]
          have hpos : 0 < 2 * ((1 / 8 : ℝ) * R_loc / C₂) := by positivity
          have hmul := mul_lt_mul_of_pos_left hexp8 hpos
          have hrew : (7 / 24 : ℝ) * R_loc / C₂ = (7 / 6 : ℝ) * (2 * ((1 / 8 : ℝ) * R_loc / C₂)) := by ring
          linarith only [hmul, hrew, hpos]
        rw [← Real.log_exp (1 / 8 : ℝ), ← Real.log_mul (by positivity) (Real.exp_pos _).ne']
        exact Real.log_lt_log (by positivity) h1
      refine ⟨by linarith only [ha.1, (abs_lt.mp hre_abs).1, hlog_in],
              by linarith only [ha.2.1, (abs_lt.mp hre_abs).2, hlog_out],
              by change φ_a < w.im; linarith only [ha.2.2.1, (abs_lt.mp him_abs).1, hα_margin.1],
              by change w.im < φ_b
                 have h1 := ha.2.2.2; have h2 := hα_margin.2
                 simp only [Nat.cast_one, mul_one] at h1 h2
                 linarith only [h1, (abs_lt.mp him_abs).2, h2]⟩
    have hmg2_sub := thinSlab_interleaved_graph_almost_flat hY_sub_reg hY_sub_min
      hε_pos hε_loc hmg_sub hU_ext_open hN_perp hΨ2_cont hΨ2_graph hΨ2_norm hU_ext_sub_g hΨ2_bt hmargin_sub
    have hρ₁_pos : 0 < ρ₁ := by linarith only [hρ₁.1, hρstar_pos]
    have hρ₂_pos : 0 < ρ₂ := by linarith only [hρ₂.1, hρstar_pos]
    have hm1 : (⟨Real.log ρ₁, φ⟩ : ℂ) ∈ almostFlatLogRegion ρstar (2 * ρstar) α_sub 1 :=
      ⟨Real.log_lt_log hρstar_pos (by linarith only [hρ₁.1, hρstar_pos]),
       Real.log_lt_log hρ₁_pos (by linarith only [hρ₁.2, hρstar_pos]), hφ_in_sub.1, hφ_in_sub.2⟩
    have hm2 : (⟨Real.log ρ₂, φ⟩ : ℂ) ∈ almostFlatLogRegion ρstar (2 * ρstar) α_sub 1 :=
      ⟨Real.log_lt_log hρstar_pos (by linarith only [hρ₂.1, hρstar_pos]),
       Real.log_lt_log hρ₂_pos (by linarith only [hρ₂.2, hρstar_pos]), hφ_in_sub.1, hφ_in_sub.2⟩
    rcases le_total ρ₁ ρ₂ with hle | hle
    · have hosc := Paper.almostFlatMultigraph_radial_oscillation (by norm_num) hmg2_sub
        (Real.log_le_log hρ₁_pos hle) hm1 hm2
      simp only [u2, Real.exp_log hρ₁_pos, Real.exp_log hρ₂_pos] at hosc
      rw [abs_sub_comm, abs_sub_comm ρ₁ ρ₂, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hosc.trans (mul_le_mul_of_nonneg_right (by norm_num) (sub_nonneg.mpr hle))
    · have hosc := Paper.almostFlatMultigraph_radial_oscillation (by norm_num) hmg2_sub
        (Real.log_le_log hρ₂_pos hle) hm2 hm1
      simp only [u2, Real.exp_log hρ₁_pos, Real.exp_log hρ₂_pos] at hosc
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hosc.trans (mul_le_mul_of_nonneg_right (by norm_num) (sub_nonneg.mpr hle))
  let instSC_M : SecondCountableTopology M := d.closedEmbedding.isEmbedding.secondCountableTopology
  let instSC_Mc : SecondCountableTopology M_c := hY_sub_emb.isEmbedding.secondCountableTopology
  obtain ⟨_, g₂_pol, hg₂_cont, hg₂_between, hBand_eq_sub, _, hg₂_neg_sub⟩ :=
    halfSpace_otherHalf_propII13_complete hY_sub_emb hpath_Mc hY_sub_reg hY_sub_min hV_sub_open H_sub hH_sub
      hB_ext (by dsimp [r_in_ext]; linarith only [hs_pos]) hρstar_pos hCs_bound
      (by dsimp [ρstar, r_out_ext]; have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
          have e1 : 2 * ((1 / 8 : ℝ) * R_loc / C₂) = (6 / 24 : ℝ) * (R_loc / C₂) := by ring
          have e2 : (7 / 24 : ℝ) * R_loc / C₂ = (7 / 24 : ℝ) * (R_loc / C₂) := by ring
          linarith only [hpos, e1, e2])
      (by
        have hN1 : (23 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 23 ≤ N - 1 by omega)
        dsimp [φ_a, φ_b]; nlinarith only [hN1, Real.pi_pos])
      h2val
      (fun q hq => by
        have h1 := hdist_fr q.1 (hfr_sub q hq)
        have h2 : 4 * ρstar < R_loc := by
          dsimp [ρstar]
          have h3 : 4 * ((1 / 8 : ℝ) * R_loc / C₂) = (1 / 2 : ℝ) * (R_loc / C₂) := by ring
          have h4 : R_loc / C₂ ≤ R_loc / 8 := div_le_div_of_nonneg_left hR_pos.le (by norm_num) hC₂
          linarith only [h3, h4, hR_pos]
        exact h2.trans h1)
      (fun q hq t ht hEq => by
        have h1 := hdist_fr q.1 (hfr_sub q hq)
        set ρm := (r_in_ext + r_out_ext) / 2
        set φm := (φ_a + φ_b) / 2
        have hρm_pos : 0 < ρm := by dsimp [ρm]; linarith only [hr_in_ext_pos, hr_ext_lt]
        have hρm_ge : r_in_ext ≤ ρm := by dsimp [ρm]; linarith only [hr_ext_lt]
        have hm1 := hdom_ext_g (ρm, φm) ⟨⟨hρm_ge, by dsimp [ρm]; linarith only [hr_ext_lt]⟩,
          ⟨by dsimp [φm]; linarith only [hB_ext.angles], by dsimp [φm]; linarith only [hB_ext.angles, Real.pi_pos]⟩⟩
        have hm2 := hdom_ext_g (ρm, φm + 2 * Real.pi) ⟨⟨hρm_ge, by dsimp [ρm]; linarith only [hr_ext_lt]⟩,
          ⟨by dsimp [φm]; linarith only [hB_ext.angles, Real.pi_pos], by dsimp [φm]; linarith only [hB_ext.angles, Real.pi_pos]⟩⟩
        have hre1 : ((Real.log ρm : ℂ) + (φm : ℂ) * I).re = Real.log ρm := by simp
        have hre2 : ((Real.log ρm : ℂ) + ((φm + 2 * Real.pi : ℝ) : ℂ) * I).re = Real.log ρm := by simp
        have hu1 := hheight_3ρ _ hm1 (by rw [hre1, Real.exp_log hρm_pos]; exact hρm_ge)
        have hu2 := hheight_3ρ _ hm2 (by rw [hre2, Real.exp_log hρm_pos]; exact hρm_ge)
        rw [hre1, Real.exp_log hρm_pos] at hu1
        rw [hre2, Real.exp_log hρm_pos] at hu2
        have ht_abs : |t| ≤ 3 * ρm := abs_le.mpr
          ⟨by linarith only [ht.1, (abs_le.mp hu2).1], by linarith only [ht.2, (abs_le.mp hu1).2]⟩
        have hdist_sq : dist (coordinateToEuclidean (Y_sub q)) 0 ^ 2 = ρm ^ 2 + t ^ 2 := by
          rw [dist_zero_right, ← real_inner_self_eq_norm_sq]
          dsimp only [Y_sub, Y_norm] at hEq ⊢
          rw [hEq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, star_trivial]
          simp only [dotProduct, Fin.sum_univ_three, otherHalfBandMap, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          nlinarith only [Real.cos_sq_add_sin_sq φm]
        have hρm_le : ρm < R_loc / 20 := by
          dsimp [ρm, r_in_ext, r_out_ext]
          have h1' : (7 / 24 : ℝ) * R_loc / C₂ ≤ (7 / 192 : ℝ) * R_loc := by
            have := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (7 / 24 : ℝ) * R_loc) (by norm_num) hC₂
            linarith only [this]
          have h2' : 100 * s < R_loc / 16 := by
            have := div_le_div_of_nonneg_left hR_pos.le (by norm_num : (0 : ℝ) < 16) (by linarith only [hC₂] : (16 : ℝ) ≤ 2 * C₂)
            linarith only [hs_out, this]
          linarith only [h1', h2', hs_pos, hR_pos]
        have hle_sq : ρm ^ 2 + t ^ 2 < R_loc ^ 2 := by
          have ht2 : t ^ 2 ≤ (3 * ρm) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht_abs 2
          nlinarith only [ht2, hρm_pos, hρm_le, hR_pos]
        have hgt_sq : R_loc ^ 2 < dist (coordinateToEuclidean (Y_sub q)) 0 ^ 2 :=
          sq_lt_sq' (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y_sub q)) (y := 0), hR_pos]) h1
        linarith only [hdist_sq, hle_sq, hgt_sq])
      (fun x hx => by
        have hm := hdom_ext_g x hx
        have hρ_pos : 0 < x.1 := hr_in_ext_pos.trans_le hx.1.1
        refine ⟨⟨g.Ψ ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I), hclV_sub (subset_closure (hΨ_in_V _ hm))⟩, hΨ_in_V _ hm, ?_⟩
        change L_norm (Y (g.Ψ ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)) - Y y) = _
        rw [hmg_norm.graph _ hm]
        have hexp_x : Complex.exp ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I) = (x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * I) := by
          rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ_pos]
        ext j; fin_cases j
        · simp [logarithmicGraph, otherHalfBandMap, hexp_x, Complex.exp_ofReal_mul_I_re]
        · simp [logarithmicGraph, otherHalfBandMap, hexp_x, Complex.exp_ofReal_mul_I_im]
        · simp [logarithmicGraph, otherHalfBandMap, u_pol])
      hLoc_sub hNV_sub_cont hNV_sub_unit
      (fun x hx q _ hYq => by
        have hm := hdom_ext_g x hx
        have hρ_pos : 0 < x.1 := hr_in_ext_pos.trans_le hx.1.1
        have hYg : Y_norm (g.Ψ ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)) = otherHalfBandMap (x.1, x.2, u_pol x) := by
          change L_norm (Y (g.Ψ ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)) - Y y) = _
          rw [hmg_norm.graph _ hm]
          have hexp_x : Complex.exp ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I) = (x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * I) := by
            rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ_pos]
          ext j; fin_cases j
          · simp [logarithmicGraph, otherHalfBandMap, hexp_x, Complex.exp_ofReal_mul_I_re]
          · simp [logarithmicGraph, otherHalfBandMap, hexp_x, Complex.exp_ofReal_mul_I_im]
          · simp [logarithmicGraph, otherHalfBandMap, u_pol]
        have hq_eq : q.1 = g.Ψ ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I) :=
          hY_norm_emb.injective (hYq.trans hYg.symm)
        change 0 < N_V q.1 2; rw [hq_eq]; exact hNV_up_g _ hm)
      hNV_ne_E1_sub hH_pos le_rfl hVs_unit (hVs_tilt_hs.trans (min_le_left _ _))
      (hVs_half.imp (fun h q hq => h q.1 hq) (fun h q hq => h q.1 hq))
      hMu_nn hMu_H hcs_H hTilt_H hCs_H hu_bound hu_lip_r hLipG_sub hNonempty_sub
  -- Step 6: Lift `(Ψ₂, u₂_norm, u₂)` onto `M` and assemble `ThinSlabOtherHalfSheetData d g`.
  let u₂_norm : ℂ → ℝ := fun w => g₂_pol (Real.exp w.re, w.im)
  let u₂ : ℂ → ℝ := if flipped then (fun w => -u₂_norm w) else u₂_norm
  have hBand_eq_M :
      otherHalfBandSpace r_in_ext r_out_ext φ_a φ_b u_pol ∩ Y_norm '' V =
      otherHalfStripGraph r_in_ext r_out_ext φ_a φ_b (fun x => u₂_norm ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)) := by
    have himg_eq : Y_sub '' V_sub = Y_norm '' V := by
      ext P; constructor
      · rintro ⟨q, hq, rfl⟩; exact ⟨q.1, hq, rfl⟩
      · rintro ⟨q, hq, rfl⟩; exact ⟨⟨q, hclV_sub (subset_closure hq)⟩, hq, rfl⟩
    rw [← himg_eq, hBand_eq_sub]
    ext P; constructor <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩
    · have hρ : 0 < x.1 := hr_in_ext_pos.trans hx.1.1; simp [u₂_norm, Real.exp_log hρ]
    · have hρ : 0 < x.1 := hr_in_ext_pos.trans hx.1.1; simp [u₂_norm, Real.exp_log hρ]
  have hΨ₂_ex : ∀ w ∈ U_ext, ∃ q ∈ V, Y_norm q = logarithmicGraph u₂_norm w := by
    intro w hw
    have hst := hU_ext_strip w hw
    have hmem : otherHalfBandMap (Real.exp w.re, w.im, g₂_pol (Real.exp w.re, w.im)) ∈
        otherHalfBandSpace r_in_ext r_out_ext φ_a φ_b u_pol ∩ Y_norm '' V := by
      rw [hBand_eq_M]; refine ⟨(Real.exp w.re, w.im), hst, ?_⟩; simp [u₂_norm, Real.log_exp]
    obtain ⟨q, hqV, hYq⟩ := hmem.2
    refine ⟨q, hqV, hYq.trans ?_⟩
    ext j; fin_cases j <;> simp [otherHalfBandMap, logarithmicGraph, u₂_norm, Complex.exp_re, Complex.exp_im]
  let Ψ₂ : ℂ → M := fun w => if hw : w ∈ U_ext then Classical.choose (hΨ₂_ex w hw) else y
  have hΨ₂_in_V : ∀ w ∈ U_ext, Ψ₂ w ∈ V := fun w hw => by
    simp only [Ψ₂, hw, ↓reduceDIte]; exact (Classical.choose_spec (hΨ₂_ex w hw)).1
  have hΨ₂_graph : ∀ w ∈ U_ext, Y_norm (Ψ₂ w) = logarithmicGraph u₂_norm w := fun w hw => by
    simp only [Ψ₂, hw, ↓reduceDIte]; exact (Classical.choose_spec (hΨ₂_ex w hw)).2
  have hΨ₂_cont : ContinuousOn Ψ₂ U_ext := by
    have hu₂_cont : ContinuousOn u₂_norm U_ext :=
      hg₂_cont.comp ((Real.continuous_exp.comp Complex.continuous_re).prodMk Complex.continuous_im).continuousOn
        hU_ext_strip
    have hlog_cont : ContinuousOn (logarithmicGraph u₂_norm) U_ext := by
      rw [continuousOn_pi]; intro i; fin_cases i
      · exact (Complex.continuous_re.comp Complex.continuous_exp).continuousOn
      · exact (Complex.continuous_im.comp Complex.continuous_exp).continuousOn
      · exact hu₂_cont
    rw [hY_norm_emb.isEmbedding.continuousOn_iff]
    exact hlog_cont.congr hΨ₂_graph
  have hΨ₂_down : ∀ w ∈ U_ext, N_V (Ψ₂ w) 2 < 0 := by
    intro w hw
    have hst := hU_ext_strip w hw
    have hq_sub : (⟨Ψ₂ w, hclV_sub (subset_closure (hΨ₂_in_V w hw))⟩ : M_c) ∈ V_sub := hΨ₂_in_V w hw
    have hYq : Y_sub ⟨Ψ₂ w, hclV_sub (subset_closure (hΨ₂_in_V w hw))⟩ =
        otherHalfBandMap (Real.exp w.re, w.im, g₂_pol (Real.exp w.re, w.im)) := by
      change Y_norm (Ψ₂ w) = _
      rw [hΨ₂_graph w hw]
      ext j; fin_cases j <;> simp [otherHalfBandMap, logarithmicGraph, u₂_norm, Complex.exp_re, Complex.exp_im]
    exact hg₂_neg_sub _ hst _ hq_sub hYq
  have hΨ₂_between : ∀ w ∈ U_ext, u_norm (w + logarithmicGraphStep) < u₂_norm w ∧ u₂_norm w < u_norm w := by
    intro w hw
    have hb := hg₂_between _ (hU_ext_strip w hw)
    have heq1 : (Real.log (Real.exp w.re) : ℂ) + (w.im : ℂ) * I = w := by rw [Real.log_exp]; exact Complex.re_add_im w
    have heq2 : (Real.log (Real.exp w.re) : ℂ) + ((w.im + 2 * Real.pi : ℝ) : ℂ) * I = w + logarithmicGraphStep := by
      rw [Real.log_exp]; simp [logarithmicGraphStep]; linear_combination Complex.re_add_im w
    dsimp only [u_pol] at hb; rw [heq1, heq2] at hb; exact hb
  have hinjOn₂_ext : InjOn Ψ₂ U_ext := by
    have hiter_decr : ∀ (n : ℕ) (w : ℂ), w ∈ U_ext → w + (n : ℝ) • logarithmicGraphStep ∈ U_ext →
        (n = 0 ∨ u_norm (w + (n : ℝ) • logarithmicGraphStep) ≤ u_norm (w + logarithmicGraphStep)) := by
      intro n
      induction n with
      | zero => intro _ _ _; exact Or.inl rfl
      | succ k ih =>
        intro w hw hwk; right
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · have hprev_in : w + (k : ℝ) • logarithmicGraphStep ∈ U_ext := by
            have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
            have hre1 : (w + (k : ℝ) • logarithmicGraphStep).re = w.re := by simp [logarithmicGraphStep]
            have him1 : (w + (k : ℝ) • logarithmicGraphStep).im = w.im + (k : ℝ) * (2 * Real.pi) := by
              simp [logarithmicGraphStep]
            have him2 : (w + ((k + 1 : ℕ) : ℝ) • logarithmicGraphStep).im = w.im + ((k : ℝ) + 1) * (2 * Real.pi) := by
              rw [hk1]; simp [logarithmicGraphStep]
            refine ⟨by rw [hre1]; exact hw.1, by rw [hre1]; exact hw.2.1,
              by rw [him1]; have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
                 nlinarith only [hw.2.2.1, this, Real.pi_pos],
              by have hlt := hwk.2.2.2; rw [him2] at hlt; rw [him1]; linarith only [hlt, Real.pi_pos]⟩
          have hstep := hsep_norm _ (hU_ext_sub_g _ hprev_in).1 (hU_ext_sub_g _ hprev_in).2
          have heq : w + (k : ℝ) • logarithmicGraphStep + logarithmicGraphStep =
              w + ((k + 1 : ℕ) : ℝ) • logarithmicGraphStep := by
            push_cast; simp [add_smul, add_assoc]
          rw [heq] at hstep
          rcases ih w hw hprev_in with h0 | hle
          · omega
          · exact hstep.le.trans hle
    intro w₁ hw₁ w₂ hw₂ hEq
    have hgr : logarithmicGraph u₂_norm w₁ = logarithmicGraph u₂_norm w₂ := by
      rw [← hΨ₂_graph w₁ hw₁, ← hΨ₂_graph w₂ hw₂, hEq]
    have hexp : Complex.exp w₁ = Complex.exp w₂ := Complex.ext
      (by simpa [logarithmicGraph] using congrArg (fun P : Fin 3 → ℝ => P 0) hgr)
      (by simpa [logarithmicGraph] using congrArg (fun P : Fin 3 → ℝ => P 1) hgr)
    have hu_eq : u₂_norm w₁ = u₂_norm w₂ := by
      simpa [logarithmicGraph] using congrArg (fun P : Fin 3 → ℝ => P 2) hgr
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hk0 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · let n : ℕ := (-k).toNat
        have hn_pos : 0 < n := by omega
        have hn_eq : (n : ℝ) = -(k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -k by omega)
        have hw₂_eq : w₂ = w₁ + (n : ℝ) • logarithmicGraphStep := by
          simp only [logarithmicGraphStep, Complex.real_smul, hn_eq]; push_cast; linear_combination -hk
        rcases hiter_decr n w₁ hw₁ (hw₂_eq ▸ hw₂) with h0 | hle
        · omega
        · rw [← hw₂_eq] at hle
          linarith only [(hΨ₂_between w₁ hw₁).1, (hΨ₂_between w₂ hw₂).2, hle, hu_eq]
      · let n : ℕ := k.toNat
        have hn_pos : 0 < n := by omega
        have hn_eq : (n : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ k by omega)
        have hw₁_eq : w₁ = w₂ + (n : ℝ) • logarithmicGraphStep := by
          simp only [logarithmicGraphStep, Complex.real_smul, hn_eq]; linear_combination hk
        rcases hiter_decr n w₂ hw₂ (hw₁_eq ▸ hw₁) with h0 | hle
        · omega
        · rw [← hw₁_eq] at hle
          linarith only [(hΨ₂_between w₂ hw₂).1, (hΨ₂_between w₁ hw₁).2, hle, hu_eq]
    subst hk0; simpa using hk
  exact ⟨{
    L_norm := L_norm, u_norm := u_norm, flipped := flipped, L_orth := hL_orth, choice := hchoice
    mg_norm := hmg_norm, sep_norm := hsep_norm
    N_V := N_V, NV_cont := hNV_cont, NV_unit := hNV_unit, NV_up_g := hNV_up_g
    height_s := hheight_s, height_3s := hheight_3s, height_3ρ := hheight_3ρ, height_cone := hheight_cone
    g_in_B2s := hg_in_B2s
    Ψ₂ := Ψ₂, u₂ := u₂, u₂_norm := u₂_norm, α₂ := α₂, α₂_eq := rfl
    u₂_norm_eq := ⟨fun hf => by simp [u₂, hf], fun ht => by ext w; simp [u₂, ht]⟩
    Ψ₂_in_V_ext := hΨ₂_in_V, Ψ₂_cont_ext := hΨ₂_cont, Ψ₂_graph_ext := hΨ₂_graph
    Ψ₂_down_ext := hΨ₂_down, Ψ₂_between_ext := hΨ₂_between, injOn₂_ext := hinjOn₂_ext
    band_eq_ext := hBand_eq_M, q_hit_ex := ⟨q_hit, hq_hit_V, hq_hit_B2, hq_hit_band⟩
  }⟩

/-! ## 4. Full Half-Space `ThinSlabRegionsBundle` Assembly -/

/-- Builds `ThinSlabRegionsBundle d g` under pure one-sided half-space `∀ q ∈ closure V, 0 ≤ Y q 2`
plus the single-point base height bound `Y y 2 ≤ halfSpacePropII13Beta C₂ * R_loc`. -/
theorem halfSpace_propII13_regions
    {d₁ d₂ : ℝ} (hd₁ : 8 ≤ d₁) (hd₂_pos : 0 < d₂)
    (hIII24 : ∀ (M' : Type) [TopologicalSpace M'] [T2Space M'] [ChartedSpace ℂ M']
      [IsManifold 𝓘(ℝ,ℂ) ∞ M'] (Y' : M' → Fin 3 → ℝ),
      IsClosedEmbedding Y' →
      (∀ q, RegularImmersionChart Y' (chartAt ℂ q)) →
      (∀ q, coordinateMeanCurvature (Y' ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0) →
      ∀ (U : Set M') (r₀ : ℝ) (y₀ : ℂ),
        IsOpen U → 0 < r₀ → ‖y₀‖ = 5 * r₀ →
        (∃ D : closedBall (0 : ℂ) 1 ≃ₜ closure U, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D z).1 ∈ U) →
        (∀ q ∈ frontier U, d₁ * r₀ ≤ dist (coordinateToEuclidean (Y' q)) 0) →
        ∀ (σ₁ σ₂ : ℂ → M') (v₁ v₂ : ℂ → ℝ),
          ContinuousOn σ₁ (ball y₀ (3 * r₀)) → ContinuousOn σ₂ (ball y₀ (3 * r₀)) →
          (∀ w ∈ ball y₀ (3 * r₀),
            σ₁ w ∈ U ∧ σ₂ w ∈ U ∧
            Y' (σ₁ w) = euclideanGraph v₁ w ∧ Y' (σ₂ w) = euclideanGraph v₂ w ∧
            v₁ w < v₂ w ∧ ContDiffAt ℝ ∞ v₁ w ∧ ContDiffAt ℝ ∞ v₂ w ∧
            ‖fderiv ℝ v₁ w‖ ≤ d₂ ∧ ‖fderiv ℝ v₂ w‖ ≤ d₂) →
          (∃ w₁ ∈ ball y₀ (3 * r₀),
            dist (coordinateToEuclidean (Y' (σ₁ w₁))) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < d₂ * r₀) →
          (∃ w₂ ∈ ball y₀ (3 * r₀),
            dist (coordinateToEuclidean (Y' (σ₂ w₂))) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < d₂ * r₀) →
          (∃ p₁ ∈ σ₁ '' ball y₀ (3 * r₀), ∃ p₂ ∈ σ₂ '' ball y₀ (3 * r₀),
            JoinedIn (U ∩ (coordinateToEuclidean ∘ Y') ⁻¹' ball (0 : 𝔼) (3 * r₀)) p₁ p₂) →
          ∀ q ∈ U,
            dist (coordinateToEuclidean (Y' q)) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < r₀ →
            v₁ (spatialGraphProjection 0 1 (Y' q)) < Y' q 2 →
            Y' q 2 < v₂ (spatialGraphProjection 0 1 (Y' q)) →
            let K := connectedComponentIn
              (U ∩ (coordinateToEuclidean ∘ Y') ⁻¹'
                ball (coordinateToEuclidean ![y₀.re, y₀.im, 0]) r₀) q
            InjOn (spatialGraphProjection 0 1 ∘ Y') K ∧
            ∀ p ∈ K, Function.Injective
              (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y') ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)))
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    (hHS : ∀ q ∈ closure V, 0 ≤ Y q 2)
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hR_pos : 0 < R_loc) (hB : dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r)
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000)
    (hε_le : ε ≤ halfSpacePropII13Eps0 d₂)
    (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100)
    (hC₂_min : thinSlabPropII13C2Min d₁ ≤ C₂)
    (hscale : 8 * C₂ * halfSpacePropII13C0 * s < R_loc)
    (hy_h : Y y 2 ≤ halfSpacePropII13Beta C₂ * R_loc)
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃) :
    Nonempty (ThinSlabRegionsBundle d g) := by
  have hC₂ : 8 ≤ C₂ := (thinSlabPropII13C2Min_ge_eight d₁).trans hC₂_min
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hscale_ts : 8 * C₂ * thinSlabPropII13C0 * s < R_loc :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left halfSpacePropII13C0_ge_thinSlab (by positivity)) hs_pos.le).trans_lt hscale
  have hε_loc : ε ≤ thinSlabLocalGraphEpsMax :=
    le_trans (le_trans hε_le (min_le_left _ _)) (min_le_left _ _)
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale_ts, hC₂_pos, hs_pos]
  have hs_out4 : 50 * s < R_loc / (4 * C₂) := by
    linarith only [hs_out, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
  have hN2 : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 1)
  have hN3 : ((N - 3 : ℕ) : ℝ) + 1 = ((N - 2 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 2)
  have hN4 : ((N - 4 : ℕ) : ℝ) + 1 = ((N - 3 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 3)
  have hN6 : ((N - 6 : ℕ) : ℝ) + 6 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 6 ≤ N)
  have hN22 : (22 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (show 22 ≤ N - 2 by omega)
  obtain ⟨sh⟩ := halfSpace_propII13_other_half_sheet hd₁ hd₂_pos hIII24 d hHS hp hR_pos hB
    hN hε_pos hε_milli hε_le hNε hC₂_min hscale hy_h g
  obtain ⟨ds⟩ := thinSlab_propII13_double_spiral_of_sheet d hp hR_pos hN hε_pos hε_loc hC₂ hscale_ts g sh
  obtain ⟨base⟩ := thinSlab_propII13_disk_base d hp hR_pos hB hN hε_pos hε_milli hC₂ hscale_ts g ds
  obtain ⟨sp⟩ := thinSlab_propII13_disk_split d hp hN hε_pos hε_milli hC₂ hscale_ts g ds base
  let Core : Set M := thinSlabExtrinsicBallComponent Y V y (2 * s)
  let S₁_in : Set M := g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2)
  let S₁_full : Set M := g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N
  let S₂_in : Set M := ds.Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) (ds.α₂ + 2 * Real.pi) (N - 4)
  let S₂_full : Set M := ds.Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2)
  let E : Set M := Core ∪ S₁_in ∪ S₂_in
  let Ehat : Set M := Core ∪ S₁_full ∪ S₂_full
  let SigmaMinus : Set M := if 0 ≤ ds.L_norm ![0, 0, 1] 2 then sp.U_low else sp.U_high
  let instLC : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  have hCore_open : IsOpen Core :=
    (d.openV.inter ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).isOpen_preimage _
      isOpen_ball)).connectedComponentIn
  have hY_norm_emb : IsClosedEmbedding (fun p => ds.L_norm (Y p - Y y)) :=
    ds.L_norm.toHomeomorph.isClosedEmbedding.comp
      ((Homeomorph.subRight (Y y)).isClosedEmbedding.comp d.closedEmbedding)
  have hY_norm_reg : ∀ p : M, RegularImmersionChart (fun q => ds.L_norm (Y q - Y y)) (chartAt ℂ p) := fun p z hz => by
    obtain ⟨hsm, hinj'⟩ := d.regular p z hz
    refine ⟨ds.L_norm.contDiff.contDiffAt.comp _ (hsm.sub contDiffAt_const), ?_⟩
    have hfd : fderiv ℝ ((fun q => ds.L_norm (Y q - Y y)) ∘ (chartAt ℂ p).symm) z =
        ds.L_norm.toContinuousLinearMap.comp (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) z) :=
      (ds.L_norm.hasFDerivAt.comp z ((hsm.differentiableAt (by simp)).hasFDerivAt.sub_const (Y y))).fderiv
    rw [hfd]; exact ds.L_norm.injective.comp hinj'
  have hlog_open : ∀ (a b c : ℝ) (m : ℕ), IsOpen (almostFlatLogRegion a b c m) := fun a b c m => by
    have hEq : almostFlatLogRegion a b c m = ({z : ℂ | Real.log a < z.re} ∩ {z : ℂ | z.re < Real.log b}) ∩
        ({z : ℂ | c < z.im} ∩ {z : ℂ | z.im < c + 2 * Real.pi * (m : ℝ)}) := by
      ext z; simp only [almostFlatLogRegion, mem_inter_iff]; exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨h1, h2, h3, h4⟩⟩
    rw [hEq]
    exact ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))
  have hmg₂_norm : AlmostFlatMultigraph (fun p => Y p - Y y) (surfaceCurvatureScale Y) ds.L_norm
      ds.Ψ₂ ds.u₂_norm (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) (1 / 1000) := by
    rcases ds.choice with ⟨hff, hL, _⟩ | ⟨hft, hL, _⟩
    · rw [hL, ds.u₂_norm_eq.1 hff]; exact ds.mg₂
    · rw [hL, ds.u₂_norm_eq.2 hft]; exact almostFlatMultigraph_flip_sign ds.mg₂
  have hsub₁ : almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2) ⊆
      almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := fun z hz =>
    ⟨hz.1, hz.2.1, by linarith only [hz.2.2.1, Real.pi_pos], by nlinarith only [hz.2.2.2, hN1, hN2, Real.pi_pos]⟩
  have hsub₂ : almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) (ds.α₂ + 2 * Real.pi) (N - 4) ⊆
      almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) := fun z hz =>
    ⟨hz.1, hz.2.1, by linarith only [hz.2.2.1, Real.pi_pos], by nlinarith only [hz.2.2.2, hN3, hN4, Real.pi_pos]⟩
  have hS₁_in_open : IsOpen S₁_in :=
    thinSlab_log_graph_image_isOpen hY_norm_emb hY_norm_reg (hlog_open _ _ _ _) (ds.mg_norm.continuous.mono hsub₁)
      (fun z hz => ⟨ds.mg_norm.graph z (hsub₁ hz), ds.mg_norm.smooth z (hsub₁ hz)⟩)
  have hS₁_full_open : IsOpen S₁_full :=
    thinSlab_log_graph_image_isOpen hY_norm_emb hY_norm_reg (hlog_open _ _ _ _) ds.mg_norm.continuous
      (fun z hz => ⟨ds.mg_norm.graph z hz, ds.mg_norm.smooth z hz⟩)
  have hS₂_in_open : IsOpen S₂_in :=
    thinSlab_log_graph_image_isOpen hY_norm_emb hY_norm_reg (hlog_open _ _ _ _) (hmg₂_norm.continuous.mono hsub₂)
      (fun z hz => ⟨hmg₂_norm.graph z (hsub₂ hz), hmg₂_norm.smooth z (hsub₂ hz)⟩)
  have hS₂_full_open : IsOpen S₂_full :=
    thinSlab_log_graph_image_isOpen hY_norm_emb hY_norm_reg (hlog_open _ _ _ _) hmg₂_norm.continuous
      (fun z hz => ⟨hmg₂_norm.graph z hz, hmg₂_norm.smooth z hz⟩)
  have hSM_open : IsOpen SigmaMinus := by by_cases h : 0 ≤ ds.L_norm ![0, 0, 1] 2 <;> simp [SigmaMinus, h, sp.U_low_open, sp.U_high_open]
  have hSM_sub : SigmaMinus ⊆ thinSlabExtrinsicBallComponent Y V y (R_loc / (4 * C₂)) := by
    have hD_sub : base.D ⊆ thinSlabExtrinsicBallComponent Y V y (R_loc / (4 * C₂)) := by
      rw [base.D_eq]
      exact connectedComponentIn_mono y (inter_subset_inter_right V
        (preimage_mono (ball_subset_ball (by linarith only [base.R_out_mem.2, hs_pos]))))
    intro q hq
    by_cases h : 0 ≤ ds.L_norm ![0, 0, 1] 2
    · simp only [SigmaMinus, h, ↓reduceIte] at hq; exact hD_sub (sp.W_low_sub_D (sp.U_low_eq ▸ hq).1)
    · simp only [SigmaMinus, h, ↓reduceIte] at hq; exact hD_sub (sp.W_high_sub_D (sp.U_high_eq ▸ hq).1)
  have hdisj_E_SM : Disjoint E SigmaMinus := by
    rw [disjoint_left]; intro q hqE hqSM
    by_cases h : 0 ≤ ds.L_norm ![0, 0, 1] 2
    · simp only [SigmaMinus, h, ↓reduceIte] at hqSM
      rcases hqE with (hc | h1) | h2
      · exact (sp.U_low_eq ▸ hqSM).2 (subset_closure hc)
      · exact disjoint_left.mp sp.disj_U_low_E hqSM (Or.inl h1)
      · exact disjoint_left.mp sp.disj_U_low_E hqSM (Or.inr h2)
    · simp only [SigmaMinus, h, ↓reduceIte] at hqSM
      rcases hqE with (hc | h1) | h2
      · exact (sp.U_high_eq ▸ hqSM).2 (subset_closure hc)
      · exact disjoint_left.mp sp.disj_U_high_E hqSM (Or.inl h1)
      · exact disjoint_left.mp sp.disj_U_high_E hqSM (Or.inr h2)
  have hEhat_ann : ∀ q ∈ Ehat, 2 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) →
      dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < R_loc / (5 * C₂) →
      q ∈ S₁_full ∨ q ∈ S₂_full := by
    intro q hq hgt2 _
    rcases hq with (hc | h1) | h2
    · exact absurd (mem_ball.mp (connectedComponentIn_subset _ _ hc).2) (not_lt_of_gt hgt2)
    · exact Or.inl h1
    · exact Or.inr h2
  let oh : ThinSlabOtherHalfData d g := {
    E := E, Ehat := Ehat, SigmaMinus := SigmaMinus,
    open_E := (hCore_open.union hS₁_in_open).union hS₂_in_open,
    open_Ehat := (hCore_open.union hS₁_full_open).union hS₂_full_open,
    open_SigmaMinus := hSM_open,
    E_sub_Ehat := union_subset_union (union_subset_union Subset.rfl (image_mono hsub₁)) (image_mono hsub₂),
    SigmaMinus_sub_comp := hSM_sub,
    disjoint_E_SigmaMinus := hdisj_E_SM,
    graph_sub_E := fun w hw => Or.inl (Or.inr ⟨w, hw, rfl⟩),
    graph_sub_Ehat := fun w hw => Or.inl (Or.inr ⟨w, hw, rfl⟩),
    other_half_graph := ⟨g.T, ds.Ψ₂, ds.u₂, ds.α₂, ds.mg₂, ds.height₂, fun q hq hgt hlt => by
      rcases hEhat_ann q hq hgt hlt with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
      · exact Or.inl ⟨w, hw, rfl⟩
      · exact Or.inr ⟨w, hw, rfl⟩⟩,
    intrinsic_ball_in_SigmaMinus := fun q hq hnot hgt hlt => by
      by_cases h : 0 ≤ ds.L_norm ![0, 0, 1] 2
      · simp only [SigmaMinus, h, ↓reduceIte] at hq ⊢
        exact thinSlab_intrinsic_ball_in_U_low hp hε_pos hε_milli hN hC₂ hscale_ts sp hq hnot hgt hlt
      · simp only [SigmaMinus, h, ↓reduceIte] at hq ⊢
        exact thinSlab_intrinsic_ball_in_U_high hp hε_pos hε_milli hN hC₂ hscale_ts sp hq hnot hgt hlt,
    frontier_sub := fun q hq hlt => by
      by_cases h : 0 ≤ ds.L_norm ![0, 0, 1] 2
      · simp only [SigmaMinus, h, ↓reduceIte] at hq
        exact (thinSlab_frontier_U_low_sub hp hN hC₂ hscale_ts sp hq hlt).1
      · simp only [SigmaMinus, h, ↓reduceIte] at hq
        exact (thinSlab_frontier_U_high_sub hp hN hC₂ hscale_ts sp hq hlt).1,
    below_graph := fun htilt q hq hgt w hw hproj =>
      thinSlab_below_graph_ambient hp hε_pos hε_milli hN hC₂ hscale_ts sp htilt hq hgt hw hproj,
    Ψ₂ := ds.Ψ₂, u₂ := ds.u₂, α₂ := ds.α₂, mg₂ := ds.mg₂,
    mapsTo_comp₂ := ds.mapsTo_comp₂, injOn₂ := ds.injOn₂, height₂ := ds.height₂,
    disjoint_graphs := ds.disjoint_graphs,
    graph₂_sub_E := fun w hw => Or.inr ⟨w, hw, rfl⟩,
    graph₂_sub_Ehat := fun w hw => Or.inr ⟨w, hw, rfl⟩,
    near_center₂ := ds.near_center₂,
    interleaved := ds.interleaved, interleaved_inner := ds.interleaved_inner,
    Ehat_inner_sub_comp := fun q hq hlt => thinSlab_Ehat_inner_sub_comp hp hε_pos hε_milli hN hC₂ hscale_ts ds hq hlt,
    Ehat_annulus_sub_graphs := hEhat_ann,
    frontier_sub_core := fun q hq hlt => by
      by_cases h : 0 ≤ ds.L_norm ![0, 0, 1] 2
      · simp only [SigmaMinus, h, ↓reduceIte] at hq
        exact (thinSlab_frontier_U_low_sub hp hN hC₂ hscale_ts sp hq hlt).2
      · simp only [SigmaMinus, h, ↓reduceIte] at hq
        exact (thinSlab_frontier_U_high_sub hp hN hC₂ hscale_ts sp hq hlt).2,
    bottom_seam_in_SigmaMinus := thinSlab_bottom_seam_in_SigmaMinus hp hε_pos hε_milli hN hC₂ hscale_ts sp
  }
  exact ⟨{ ds := ds, base := base, sp := sp, oh := oh, SigmaMinus_eq := rfl, E_eq := rfl, Ehat_eq := rfl }⟩

end TwoAxisHelicoid
