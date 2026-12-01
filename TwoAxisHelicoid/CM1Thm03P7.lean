import TwoAxisHelicoid.CM1Thm03Prep
import TwoAxisHelicoid.CM1Thm03Primary
import TwoAxisHelicoid.CM1Thm03P7DiskLoop
import TwoAxisHelicoid.MinimalSurfaceGenericRadii

/-!
# CM I Theorem 0.3 P7 Band Non-Verticality (`CM1Thm03P7`)

Proves pointwise non-verticality of `U` everywhere inside the primary spacer barrier band
`u_G (w_top + 2πi) < Y q 2 < u_G w_top` (`cm1_thm03_p7_band_nonvertical`):

Given a hypothetical vertical point `pstar ∈ U` trapped between consecutive sheets of the primary
spacer multigraph `u_G`:
1. Extracts nested transverse generic minimal disks `U_loc ⊆ U_sec ⊆ U` around `Y pstar` of radii
   `R_loc ∈ (0.1 ζ, 0.11 ζ)` and `R_sec ∈ (0.8 R₀, 0.85 R₀)`.
2. Confines all of `U_loc` between the single-valued top/bottom walls `G_top, G_bot` of `u_G`,
   yielding the thin-slab bound `|Y q 2 - Y pstar 2| ≤ 7 τ_G ζ ≤ 70 τ_G R_loc`.
3. Invokes `hPropIII11` on `U_loc` to obtain an initial `N_in_S`-valued multigraph `(Ψ_S0, u_S0)`,
   then `CM1Thm03Primary.cm1_thm03_spacer_disk_of_multigraph` on `U_sec` to build the secondary
   `2`-sheet spacer multigraph `u_S` avoiding `U_sec`.
4. Closes `False` via `CM1Thm03P7DiskLoop.cm1_thm03_p7_rerouting_loop_open` with
   `c₃ := 96 * r_S_in / ζ ≥ 28 * c_r1_S * c_in_S`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Function Filter Metric Topology InnerProductSpace Manifold Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace Matrix

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Opposite inward angle selection and `U_loc` confinement helpers -/

private lemma cm1_thm03_p7_pick_opposite_angle (φ₀ α_S : ℝ) :
    ∃ θ_S : ℝ,
      Complex.exp ((θ_S : ℂ) * I) = -Complex.exp ((φ₀ : ℂ) * I) ∧
      α_S + Real.pi / 2 ≤ θ_S ∧
      θ_S + Real.pi / 2 ≤ α_S + 2 * Real.pi * ((2 : ℕ) : ℝ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  set θ₀ : ℝ := φ₀ + Real.pi
  set k : ℤ := ⌈(α_S + Real.pi / 2 - θ₀) / (2 * Real.pi)⌉
  refine ⟨θ₀ + (k : ℝ) * (2 * Real.pi), ?_, ?_, ?_⟩
  · have h1 : ((θ₀ + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I =
        (φ₀ : ℂ) * I + (Real.pi : ℂ) * I + (k : ℂ) * (2 * Real.pi * I) := by
      dsimp only [θ₀]; push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I,
      Complex.exp_int_mul_two_pi_mul_I k, mul_one, mul_neg_one]
  · have hle : (α_S + Real.pi / 2 - θ₀) / (2 * Real.pi) ≤ (k : ℝ) := Int.le_ceil _
    have hmul := (div_le_iff₀ h2pi).mp hle
    linarith only [hmul]
  · have hlt : (k : ℝ) < (α_S + Real.pi / 2 - θ₀) / (2 * Real.pi) + 1 := Int.ceil_lt_add_one _
    have hmul : (k : ℝ) * (2 * Real.pi) < ((α_S + Real.pi / 2 - θ₀) / (2 * Real.pi) + 1) * (2 * Real.pi) :=
      mul_lt_mul_of_pos_right hlt h2pi
    rw [add_mul, div_mul_cancel₀ _ h2pi.ne', one_mul] at hmul
    have hcast : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hcast]; linarith only [hmul, hpi]

private lemma cm1_thm03_p7_Uloc_confined
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {Y : M → Fin 3 → ℝ} (hcontY : Continuous Y)
    {U U_loc : Set M} (hUloc_sub : U_loc ⊆ U) (hUloc_conn : IsPreconnected U_loc)
    {pstar : M} (hp_loc : pstar ∈ U_loc)
    {u_G : ℂ → ℝ} {r_G_in r_G_out α_G τ_G : ℝ} {m_G : ℕ}
    (hrGin : 0 < r_G_in) (hτG0 : 0 ≤ τ_G)
    (hG_sm : ∀ w ∈ almostFlatLogRegion r_G_in r_G_out α_G m_G, ContDiffAt ℝ ∞ u_G w)
    (hG_gr : ∀ w ∈ almostFlatLogRegion r_G_in r_G_out α_G m_G,
      fderiv ℝ u_G w 1 ^ 2 + fderiv ℝ u_G w I ^ 2 ≤ τ_G ^ 2 * Real.exp (2 * w.re))
    (hG_avoid : ∀ w ∈ almostFlatLogRegion r_G_in r_G_out α_G m_G, ∀ q ∈ U,
      Y q ≠ logarithmicGraph u_G w)
    {w_top : ℂ} {R_loc : ℝ}
    (h3rGin : 3 * r_G_in < Real.exp w_top.re)
    (h12rGout : (12 / 10 : ℝ) * Real.exp w_top.re ≤ r_G_out)
    (hα_lo : α_G + Real.pi / 3 ≤ w_top.im)
    (hα_hi : w_top.im + 2 * Real.pi + Real.pi / 3 ≤ α_G + 2 * Real.pi * (m_G : ℝ))
    (hp_proj : spatialGraphProjection 0 1 (Y pstar) = Complex.exp w_top)
    (hp_lo : u_G (w_top + logarithmicGraphStep) < Y pstar 2)
    (hp_hi : Y pstar 2 < u_G w_top)
    (hRloc_lt : R_loc < (11 / 100 : ℝ) * Real.exp w_top.re)
    (hUloc_maps : ∀ m ∈ U_loc, ‖coordinateToEuclidean (Y m - Y pstar)‖ < R_loc) :
    ∀ m ∈ U_loc,
      u_G (cm1SectorLog (w_top.im + 2 * Real.pi) (spatialGraphProjection 0 1 (Y m))) < Y m 2 ∧
      Y m 2 < u_G (cm1SectorLog w_top.im (spatialGraphProjection 0 1 (Y m))) ∧
      |Y m 2 - Y pstar 2| ≤ 7 * τ_G * Real.exp w_top.re := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  set ζ : ℝ := Real.exp w_top.re
  set φ₀ : ℝ := w_top.im
  set z' : ℂ := Complex.exp w_top
  have hζ : 0 < ζ := Real.exp_pos _
  have hz'_polar : z' = (ζ : ℂ) * Complex.exp ((φ₀ : ℂ) * I) := by
    dsimp only [z', ζ, φ₀]
    conv_lhs => rw [← Complex.re_add_im w_top]
    rw [Complex.exp_add, Complex.ofReal_exp]
  have hz'_norm : ‖z'‖ = ζ := Complex.norm_exp w_top
  set B : Set ℂ := ball z' ((12 / 100 : ℝ) * ζ)
  have hrot_cancel : ∀ (θ : ℝ) (x : ℂ), Complex.exp ((θ : ℂ) * I) = Complex.exp ((φ₀ : ℂ) * I) →
      x * Complex.exp (-((θ : ℂ) * I)) = (ζ : ℂ) + (x - z') * Complex.exp (-((φ₀ : ℂ) * I)) := by
    intro θ x hθ
    have hneg : Complex.exp (-((θ : ℂ) * I)) = Complex.exp (-((φ₀ : ℂ) * I)) := by
      rw [Complex.exp_neg, hθ, Complex.exp_neg]
    rw [hneg, sub_mul, hz'_polar, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    ring
  have hB_props : ∀ x ∈ B,
      0 < (x * Complex.exp (-((φ₀ : ℂ) * I))).re ∧
      0 < (x * Complex.exp (-(((φ₀ + 2 * Real.pi : ℝ) : ℂ) * I))).re ∧
      cm1SectorLog φ₀ x ∈ almostFlatLogRegion r_G_in r_G_out α_G m_G ∧
      cm1SectorLog (φ₀ + 2 * Real.pi) x ∈ almostFlatLogRegion r_G_in r_G_out α_G m_G := by
    intro x hx
    rw [mem_ball, dist_eq_norm] at hx
    have hexp2 : Complex.exp (((φ₀ + 2 * Real.pi : ℝ) : ℂ) * I) = Complex.exp ((φ₀ : ℂ) * I) := by
      rw [show ((φ₀ + 2 * Real.pi : ℝ) : ℂ) * I = (φ₀ : ℂ) * I + 2 * Real.pi * I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hrot1 := hrot_cancel φ₀ x rfl
    have hrot2 := hrot_cancel (φ₀ + 2 * Real.pi) x hexp2
    have hnorm_d : ‖(x - z') * Complex.exp (-((φ₀ : ℂ) * I))‖ < (12 / 100 : ℝ) * ζ := by
      rw [norm_mul, show -((φ₀ : ℂ) * I) = ((-φ₀ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hx
    have hre_d : |((x - z') * Complex.exp (-((φ₀ : ℂ) * I))).re| < (12 / 100 : ℝ) * ζ :=
      lt_of_le_of_lt (Complex.abs_re_le_norm _) hnorm_d
    have him_d : |((x - z') * Complex.exp (-((φ₀ : ℂ) * I))).im| < (12 / 100 : ℝ) * ζ :=
      lt_of_le_of_lt (Complex.abs_im_le_norm _) hnorm_d
    have hre_pos : (88 / 100 : ℝ) * ζ < (x * Complex.exp (-((φ₀ : ℂ) * I))).re := by
      rw [hrot1, Complex.add_re, Complex.ofReal_re]
      linarith only [(abs_lt.mp hre_d).1]
    have him_lt : |(x * Complex.exp (-((φ₀ : ℂ) * I))).im| < (12 / 100 : ℝ) * ζ := by
      rw [hrot1, Complex.add_im, Complex.ofReal_im, zero_add]; exact him_d
    have harg1 : |Complex.arg (x * Complex.exp (-((φ₀ : ℂ) * I)))| < Real.pi / 3 :=
      cm1_p7_abs_arg_lt_pi_div_three (by linarith only [hre_pos, hζ]) (by linarith only [hre_pos, him_lt, hζ])
    have hrot_eq : x * Complex.exp (-(((φ₀ + 2 * Real.pi : ℝ) : ℂ) * I)) = x * Complex.exp (-((φ₀ : ℂ) * I)) := by
      rw [hrot1, hrot2]
    have hx_lo : (88 / 100 : ℝ) * ζ < ‖x‖ := by
      have htri := norm_sub_norm_le z' x; rw [norm_sub_rev, hz'_norm] at htri
      linarith only [htri, hx]
    have hx_hi : ‖x‖ < (112 / 100 : ℝ) * ζ := by
      have htri := norm_add_le (x - z') z'; rw [sub_add_cancel, hz'_norm] at htri
      linarith only [htri, hx]
    have hlog_lo : Real.log r_G_in < (cm1SectorLog φ₀ x).re := by
      rw [cm1_sectorLog_re]; exact Real.log_lt_log hrGin (by linarith only [h3rGin, hx_lo, hrGin])
    have hlog_hi : (cm1SectorLog φ₀ x).re < Real.log r_G_out := by
      rw [cm1_sectorLog_re]; exact Real.log_lt_log (by linarith only [hx_lo, hζ]) (by linarith only [hx_hi, h12rGout, hζ])
    have hre_same : (cm1SectorLog (φ₀ + 2 * Real.pi) x).re = (cm1SectorLog φ₀ x).re := by
      rw [cm1_sectorLog_re, cm1_sectorLog_re]
    refine ⟨by linarith only [hre_pos, hζ], by rw [hrot_eq]; linarith only [hre_pos, hζ],
      ⟨hlog_lo, hlog_hi,
        by rw [cm1_sectorLog_im]; linarith only [hα_lo, (abs_lt.mp harg1).1, hpi],
        by rw [cm1_sectorLog_im]; linarith only [hα_hi, (abs_lt.mp harg1).2, hpi]⟩,
      ⟨by rw [hre_same]; exact hlog_lo, by rw [hre_same]; exact hlog_hi,
        by rw [cm1_sectorLog_im, hrot_eq]; linarith only [hα_lo, (abs_lt.mp harg1).1, hpi],
        by rw [cm1_sectorLog_im, hrot_eq]; linarith only [hα_hi, (abs_lt.mp harg1).2, hpi]⟩⟩
  let G_top : ℂ → ℝ := fun x => u_G (cm1SectorLog φ₀ x)
  let G_bot : ℂ → ℝ := fun x => u_G (cm1SectorLog (φ₀ + 2 * Real.pi) x)
  obtain ⟨hGtop_sm, _, hGtop_lip⟩ :=
    cm1_p7_sectorLog_lip_and_smooth (c := 0) (θ_a := φ₀) hrGin hτG0 hG_sm hG_gr
      (fun x hx => by simpa only [sub_zero] using (hB_props x hx).1)
      (fun x hx => by simpa only [sub_zero] using (hB_props x hx).2.2.1)
  obtain ⟨hGbot_sm, _, hGbot_lip⟩ :=
    cm1_p7_sectorLog_lip_and_smooth (c := 0) (θ_a := φ₀ + 2 * Real.pi) hrGin hτG0 hG_sm hG_gr
      (fun x hx => by simpa only [sub_zero] using (hB_props x hx).2.1)
      (fun x hx => by simpa only [sub_zero] using (hB_props x hx).2.2.2)
  have hlog_z'1 : cm1SectorLog φ₀ z' = w_top := by
    have hrot : z' * Complex.exp (-((φ₀ : ℂ) * I)) = (ζ : ℂ) := by
      rw [hrot_cancel φ₀ z' rfl, sub_self, zero_mul, add_zero]
    unfold cm1SectorLog
    rw [hrot, ← Complex.ofReal_log hζ.le, Real.log_exp]
    exact Complex.re_add_im w_top
  have hlog_z'2 : cm1SectorLog (φ₀ + 2 * Real.pi) z' = w_top + logarithmicGraphStep := by
    have hexp2 : Complex.exp (((φ₀ + 2 * Real.pi : ℝ) : ℂ) * I) = Complex.exp ((φ₀ : ℂ) * I) := by
      rw [show ((φ₀ + 2 * Real.pi : ℝ) : ℂ) * I = (φ₀ : ℂ) * I + 2 * Real.pi * I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hrot : z' * Complex.exp (-(((φ₀ + 2 * Real.pi : ℝ) : ℂ) * I)) = (ζ : ℂ) := by
      rw [hrot_cancel (φ₀ + 2 * Real.pi) z' hexp2, sub_self, zero_mul, add_zero]
    unfold cm1SectorLog logarithmicGraphStep
    rw [hrot, ← Complex.ofReal_log hζ.le, Real.log_exp]
    apply Complex.ext <;> simp [φ₀]
  have hUloc_in_cb : ∀ m ∈ U_loc, spatialGraphProjection 0 1 (Y m) ∈ closedBall z' ((11 / 100 : ℝ) * ζ) := by
    intro m hm
    rw [mem_closedBall, dist_eq_norm, ← hp_proj, ← map_sub]
    have hle : ‖spatialGraphProjection 0 1 (Y m - Y pstar)‖ ≤ ‖coordinateToEuclidean (Y m - Y pstar)‖ :=
      catenoidSpatialRadius_le_physical_norm (Y m - Y pstar)
    exact hle.trans (le_of_lt ((hUloc_maps m hm).trans hRloc_lt))
  have hcb_sub_B : closedBall z' ((11 / 100 : ℝ) * ζ) ⊆ B :=
    closedBall_subset_ball (by linarith only [hζ])
  have hπ_cont : Continuous (fun m : M => spatialGraphProjection 0 1 (Y m)) :=
    (spatialGraphProjection 0 1).continuous.comp hcontY
  have hGtop_cont : ContinuousOn (fun m : M => G_top (spatialGraphProjection 0 1 (Y m))) U_loc := by
    refine ContinuousOn.comp (f := fun m => spatialGraphProjection 0 1 (Y m)) (g := G_top)
      (fun x hx => (by simpa only [sub_zero] using hGtop_sm x hx : ContDiffAt ℝ ∞ G_top x).continuousAt.continuousWithinAt)
      hπ_cont.continuousOn (fun m hm => hcb_sub_B (hUloc_in_cb m hm))
  have hGbot_cont : ContinuousOn (fun m : M => G_bot (spatialGraphProjection 0 1 (Y m))) U_loc := by
    refine ContinuousOn.comp (f := fun m => spatialGraphProjection 0 1 (Y m)) (g := G_bot)
      (fun x hx => (by simpa only [sub_zero] using hGbot_sm x hx : ContDiffAt ℝ ∞ G_bot x).continuousAt.continuousWithinAt)
      hπ_cont.continuousOn (fun m hm => hcb_sub_B (hUloc_in_cb m hm))
  have hY2_cont : ContinuousOn (fun m : M => Y m 2) U_loc :=
    ((continuous_apply (2 : Fin 3)).comp hcontY).continuousOn
  have htop_lt : ∀ m ∈ U_loc, Y m 2 < G_top (spatialGraphProjection 0 1 (Y m)) := by
    let f : M → ℝ := fun m => Y m 2 - G_top (spatialGraphProjection 0 1 (Y m))
    have hf_cont : ContinuousOn f U_loc := hY2_cont.sub hGtop_cont
    have hf_ne : ∀ m ∈ U_loc, f m ≠ 0 := by
      intro m hm h0
      have heq2 : Y m 2 = G_top (spatialGraphProjection 0 1 (Y m)) := sub_eq_zero.mp h0
      have hxB := hcb_sub_B (hUloc_in_cb m hm)
      have hexp := cm1_sectorLog_exp (hB_props _ hxB).1
      apply hG_avoid _ (hB_props _ hxB).2.2.1 m (hUloc_sub hm)
      ext j; fin_cases j
      · simpa [logarithmicGraph, spatialGraphProjection] using (congrArg Complex.re hexp).symm
      · simpa [logarithmicGraph, spatialGraphProjection] using (congrArg Complex.im hexp).symm
      · exact heq2
    have hfp : f pstar < 0 := by
      dsimp only [f, G_top]; rw [hp_proj, hlog_z'1]; linarith only [hp_hi]
    intro m hm
    by_contra hnot; push Not at hnot
    have h0in : (0 : ℝ) ∈ Icc (f pstar) (f m) := ⟨hfp.le, sub_nonneg.mpr hnot⟩
    obtain ⟨q0, hq0, hfq0⟩ := (hUloc_conn.image f hf_cont).Icc_subset ⟨pstar, hp_loc, rfl⟩ ⟨m, hm, rfl⟩ h0in
    exact hf_ne q0 hq0 hfq0
  have hbot_lt : ∀ m ∈ U_loc, G_bot (spatialGraphProjection 0 1 (Y m)) < Y m 2 := by
    let f : M → ℝ := fun m => G_bot (spatialGraphProjection 0 1 (Y m)) - Y m 2
    have hf_cont : ContinuousOn f U_loc := hGbot_cont.sub hY2_cont
    have hf_ne : ∀ m ∈ U_loc, f m ≠ 0 := by
      intro m hm h0
      have heq2 : Y m 2 = G_bot (spatialGraphProjection 0 1 (Y m)) := (sub_eq_zero.mp h0).symm
      have hxB := hcb_sub_B (hUloc_in_cb m hm)
      have hexp := cm1_sectorLog_exp (hB_props _ hxB).2.1
      apply hG_avoid _ (hB_props _ hxB).2.2.2 m (hUloc_sub hm)
      ext j; fin_cases j
      · simpa [logarithmicGraph, spatialGraphProjection] using (congrArg Complex.re hexp).symm
      · simpa [logarithmicGraph, spatialGraphProjection] using (congrArg Complex.im hexp).symm
      · exact heq2
    have hfp : f pstar < 0 := by
      dsimp only [f, G_bot]; rw [hp_proj, hlog_z'2]; linarith only [hp_lo]
    intro m hm
    by_contra hnot; push Not at hnot
    have h0in : (0 : ℝ) ∈ Icc (f pstar) (f m) := ⟨hfp.le, sub_nonneg.mpr hnot⟩
    obtain ⟨q0, hq0, hfq0⟩ := (hUloc_conn.image f hf_cont).Icc_subset ⟨pstar, hp_loc, rfl⟩ ⟨m, hm, rfl⟩ h0in
    exact hf_ne q0 hq0 hfq0
  have hgap_z' : G_top z' - G_bot z' ≤ 2 * Real.pi * ζ * τ_G := by
    have hv := cm1_p7_vertical_log_variation hτG0 hG_sm hG_gr hζ (by linarith only [hpi])
      (r := ζ) (t₁ := φ₀) (t₂ := φ₀ + 2 * Real.pi) fun t ht =>
        ⟨by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
            exact Real.log_lt_log hrGin (by linarith only [h3rGin, hrGin]),
         by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
            exact Real.log_lt_log hζ (by linarith only [h12rGout, hζ]),
         by simp; linarith only [ht.1, hα_lo, hpi],
         by simp; linarith only [ht.2, hα_hi, hpi]⟩
    have hw1 : (Real.log ζ : ℂ) + (φ₀ : ℂ) * I = w_top := by
      rw [Real.log_exp]; exact Complex.re_add_im w_top
    have hw2 : (Real.log ζ : ℂ) + ((φ₀ + 2 * Real.pi : ℝ) : ℂ) * I = w_top + logarithmicGraphStep := by
      rw [Real.log_exp]; unfold logarithmicGraphStep; apply Complex.ext <;> simp [φ₀]
    rw [hw1, hw2] at hv
    dsimp only [G_top, G_bot]; rw [hlog_z'1, hlog_z'2]
    have h1 := (abs_le.mp hv).1
    have h2 : τ_G * ζ * (φ₀ + 2 * Real.pi - φ₀) = 2 * Real.pi * ζ * τ_G := by ring
    linarith only [h1, h2]
  intro m hm
  have hxm := hUloc_in_cb m hm
  have hdist_m : ‖spatialGraphProjection 0 1 (Y m) - z'‖ ≤ (11 / 100 : ℝ) * ζ := by
    rwa [mem_closedBall, dist_eq_norm] at hxm
  have hl_top : |G_top (spatialGraphProjection 0 1 (Y m)) - G_top z'| ≤ τ_G * ((11 / 100 : ℝ) * ζ) := by
    have h1 := hGtop_lip z' ((11 / 100 : ℝ) * ζ) hcb_sub_B (spatialGraphProjection 0 1 (Y m)) hxm
    simp only [sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hdist_m hτG0)
  have hl_bot : |G_bot (spatialGraphProjection 0 1 (Y m)) - G_bot z'| ≤ τ_G * ((11 / 100 : ℝ) * ζ) := by
    have h1 := hGbot_lip z' ((11 / 100 : ℝ) * ζ) hcb_sub_B (spatialGraphProjection 0 1 (Y m)) hxm
    simp only [sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hdist_m hτG0)
  have hlo_m := hbot_lt m hm
  have hhi_m := htop_lt m hm
  have hlo_p : G_bot z' < Y pstar 2 := by dsimp only [G_bot]; rw [hlog_z'2]; exact hp_lo
  have hhi_p : Y pstar 2 < G_top z' := by dsimp only [G_top]; rw [hlog_z'1]; exact hp_hi
  have h2pi_lt : 2 * Real.pi * ζ * τ_G ≤ (63 / 10 : ℝ) * (τ_G * ζ) := by
    have h1 : 2 * Real.pi ≤ (63 / 10 : ℝ) := by linarith only [hpi_lt]
    have h2 : 0 ≤ τ_G * ζ := mul_nonneg hτG0 hζ.le
    nlinarith only [h1, h2]
  have h11_eq : τ_G * ((11 / 100 : ℝ) * ζ) = (11 / 100 : ℝ) * (τ_G * ζ) := by ring
  have h7_eq : 7 * τ_G * ζ = 7 * (τ_G * ζ) := by ring
  have hτζ_nn : 0 ≤ τ_G * ζ := mul_nonneg hτG0 hζ.le
  refine ⟨hlo_m, hhi_m, abs_le.mpr ⟨?_, ?_⟩⟩
  · have h1 := (abs_le.mp hl_bot).1
    linarith only [hlo_m, hhi_p, hgap_z', h2pi_lt, h1, h11_eq, h7_eq, hτζ_nn]
  · have h1 := (abs_le.mp hl_top).2
    linarith only [hhi_m, hlo_p, hgap_z', h2pi_lt, h1, h11_eq, h7_eq, hτζ_nn]

/-! ## 2. Main P7 band non-verticality theorem -/

/-- **CM I Theorem 0.3 P7 Band Non-Verticality (`CM1Thm03P7`).**
Given `CM1TheoremIII24Statement` and `hPropIII11`, yields universal constants `(τ_max, Ω_p7)` such
that any point `q ∈ U` trapped between consecutive sheets `u_G (w_top + 2πi) < Y q 2 < u_G w_top`
of a `U`-avoiding primary spacer multigraph `u_G` (with slope `≤ τ_max` and radius
`3 * r_G_in < exp w_top.re < R₀ / Ω_p7`) is non-vertical. -/
theorem cm1_thm03_p7_band_nonvertical
    (hIII24 : CM1TheoremIII24Statement)
    (hPropIII11 : ∀ (N : ℕ), 1 ≤ N → ∀ (ω_r ε : ℝ), 1 < ω_r → 0 < ε →
      ∃ (δ c_in : ℝ), 0 < δ ∧ 0 < c_in ∧
        ∀ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
          [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ},
          IsClosedEmbedding Y →
          (∀ q, RegularImmersionChart Y (chartAt ℂ q)) →
          (∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0) →
          ∀ {U : Set M} {pstar : M} {R : ℝ},
            IsOpen U → 0 < R → pstar ∈ U → Y pstar = 0 →
            (∃ D : closedBall (0 : ℂ) 1 ≃ₜ closure U, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D z).1 ∈ U) →
            MapsTo (coordinateToEuclidean ∘ Y) U (ball (0 : 𝔼) R) →
            (∀ q ∈ frontier U, coordinateToEuclidean (Y q) ∈ sphere (0 : 𝔼) R) →
            (∀ q ∈ U, |Y q 2| ≤ δ * R) →
            ¬ Function.Injective
                (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ pstar).symm)
                  ((chartAt ℂ pstar) pstar)) →
            ∃ (r_in r_out : ℝ) (Ψ_g : ℂ → M) (u_g : ℂ → ℝ),
              c_in * R ≤ r_in ∧ ω_r * r_in ≤ r_out ∧ r_out ≤ (18 / 100 : ℝ) * R ∧
              AlmostFlatMultigraph Y (surfaceCurvatureScale Y)
                (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r_in r_out (-Real.pi) N ε ∧
              (∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) N, Ψ_g w ∈ U) ∧
              InjOn Ψ_g (almostFlatLogRegion r_in r_out (-Real.pi) N) ∧
              ((∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) N,
                w + logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out (-Real.pi) N →
                u_g (w + logarithmicGraphStep) < u_g w) ∨
               (∀ w ∈ almostFlatLogRegion r_in r_out (-Real.pi) N,
                w + logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out (-Real.pi) N →
                u_g w < u_g (w + logarithmicGraphStep)))) :
    ∃ (τ_max Ω_p7 : ℝ), 0 < τ_max ∧ τ_max ≤ 1 / 10 ^ 6 ∧ 20 ≤ Ω_p7 ∧
      ∀ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
        [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ},
        IsClosedEmbedding Y →
        (∀ q, RegularImmersionChart Y (chartAt ℂ q)) →
        (∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0) →
        ∀ {U : Set M} {R₀ : ℝ},
          IsOpen U → 0 < R₀ →
          (∃ D : closedBall (0 : ℂ) 1 ≃ₜ closure U, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D z).1 ∈ U) →
          MapsTo (coordinateToEuclidean ∘ Y) U (ball (0 : 𝔼) R₀) →
          (∀ q ∈ frontier U, coordinateToEuclidean (Y q) ∈ sphere (0 : 𝔼) R₀) →
          ∀ {u_G : ℂ → ℝ} {r_G_in r_G_out α_G τ_G : ℝ} {m_G : ℕ},
            0 < r_G_in → 0 ≤ τ_G → τ_G ≤ τ_max →
            (∀ w ∈ almostFlatLogRegion r_G_in r_G_out α_G m_G, ContDiffAt ℝ ∞ u_G w) →
            (∀ w ∈ almostFlatLogRegion r_G_in r_G_out α_G m_G,
              fderiv ℝ u_G w 1 ^ 2 + fderiv ℝ u_G w I ^ 2 ≤ τ_G ^ 2 * Real.exp (2 * w.re)) →
            (∀ w ∈ almostFlatLogRegion r_G_in r_G_out α_G m_G, ∀ q ∈ U,
              Y q ≠ logarithmicGraph u_G w) →
            (∀ w ∈ almostFlatLogRegion r_G_in r_G_out α_G m_G,
              |u_G w| ≤ r_G_in / 2 + τ_G * Real.exp w.re) →
            ∀ {q : M} {w_top : ℂ},
              q ∈ U →
              3 * r_G_in < Real.exp w_top.re →
              Real.exp w_top.re < R₀ / Ω_p7 →
              (12 / 10 : ℝ) * Real.exp w_top.re ≤ r_G_out →
              α_G + Real.pi / 3 ≤ w_top.im →
              w_top.im + 2 * Real.pi + Real.pi / 3 ≤ α_G + 2 * Real.pi * (m_G : ℝ) →
              spatialGraphProjection 0 1 (Y q) = Complex.exp w_top →
              u_G (w_top + logarithmicGraphStep) < Y q 2 →
              Y q 2 < u_G w_top →
              Function.Injective
                (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ q).symm)
                  ((chartAt ℂ q) q)) := by
  -- 1. Universal secondary spacer-disk constants (`N_out = 2`, `τ = 10⁻⁶`).
  obtain ⟨N_in_S, c_r1_S, ω_in_S, Ω_out_S, Ω_req_S, ε_in_S,
      hN_S_ge, hc_r1_S, hω_in_S, hΩ_out_S, hΩ_req_S, hε_in_S_pos, _, hPrimary_S⟩ :=
    cm1_thm03_spacer_disk_of_multigraph hIII24 (N_out := 2) (by omega) (τ := 1 / 10 ^ 6) (by norm_num)
  let ω_S : ℝ := 4 * ω_in_S
  have hω_S_gt1 : 1 < ω_S := by dsimp [ω_S]; linarith only [hω_in_S, hc_r1_S]
  obtain ⟨δ_S, c_in_S, hδ_S_pos, hc_in_S_pos, hIII11_S⟩ :=
    hPropIII11 N_in_S (by omega) ω_S ε_in_S hω_S_gt1 hε_in_S_pos
  let c₃_min : ℝ := 28 * c_r1_S * c_in_S
  have hc₃_min_pos : 0 < c₃_min := by dsimp [c₃_min]; positivity
  let τ_max : ℝ := min (min (c₃_min / 10 ^ 6) (1 / 10 ^ 6)) (min (δ_S / 70) ((3 / 70) * c_in_S))
  have hτ_max_pos : 0 < τ_max := by
    dsimp [τ_max]
    exact lt_min (lt_min (by positivity) (by norm_num)) (lt_min (by positivity) (by positivity))
  have hτ_max_le1 : τ_max ≤ 1 / 10 ^ 6 := (min_le_left _ _).trans (min_le_right _ _)
  let Ω_p7 : ℝ := max 20 (max (4 * Ω_out_S) Ω_req_S)
  have hΩ_p7_ge20 : 20 ≤ Ω_p7 := le_max_left _ _
  refine ⟨τ_max, Ω_p7, hτ_max_pos, hτ_max_le1, hΩ_p7_ge20, ?_⟩
  intro M _ _ _ _ Y embedded regular minimal U R₀ hUopen hR₀ hUdisk hUmaps hUfr
    u_G r_G_in r_G_out α_G τ_G m_G hrGin hτG0 hτG_le hG_sm hG_gr hG_avoid hG_ht
    pstar w_top hpU h3rGin hζ_lt h12rGout hα_lo hα_hi hp_proj hp_lo hp_hi
  by_contra hp_vert
  have hpi : 0 < Real.pi := Real.pi_pos
  have instSC : SecondCountableTopology M := embedded.isEmbedding.secondCountableTopology
  set ζ : ℝ := Real.exp w_top.re
  set φ₀ : ℝ := w_top.im
  set z' : ℂ := Complex.exp w_top
  have hζ : 0 < ζ := Real.exp_pos _
  have hz'_polar : z' = (ζ : ℂ) * Complex.exp ((φ₀ : ℂ) * I) := by
    dsimp only [z', ζ, φ₀]
    conv_lhs => rw [← Complex.re_add_im w_top]
    rw [Complex.exp_add, Complex.ofReal_exp]
  have hz'_norm : ‖z'‖ = ζ := Complex.norm_exp w_top
  have hΩ_p7_pos : 0 < Ω_p7 := by linarith only [hΩ_p7_ge20]
  have h20ζ_lt_R₀ : 20 * ζ < R₀ := by
    have h1 := (lt_div_iff₀ hΩ_p7_pos).mp hζ_lt
    nlinarith only [h1, hΩ_p7_ge20, hζ]
  -- 2. Bound `‖coordinateToEuclidean (Y pstar)‖ < (13 / 10) * ζ` and shift by `Y pstar`.
  have hw_top_mem : w_top ∈ almostFlatLogRegion r_G_in r_G_out α_G m_G :=
    ⟨by rw [← Real.log_exp w_top.re]; exact Real.log_lt_log hrGin (by linarith only [h3rGin, hrGin]),
     by rw [← Real.log_exp w_top.re]; exact Real.log_lt_log hζ (by linarith only [h12rGout, hζ]),
     by linarith only [hα_lo, hpi], by linarith only [hα_hi, hpi]⟩
  have hw_step_mem : w_top + logarithmicGraphStep ∈ almostFlatLogRegion r_G_in r_G_out α_G m_G :=
    ⟨by simpa [logarithmicGraphStep] using hw_top_mem.1,
     by simpa [logarithmicGraphStep] using hw_top_mem.2.1,
     by simp [logarithmicGraphStep]; linarith only [hα_lo, hpi],
     by simp [logarithmicGraphStep]; linarith only [hα_hi, hpi]⟩
  have hτG_1e6 : τ_G ≤ 1 / 10 ^ 6 := hτG_le.trans hτ_max_le1
  have hp_z_abs : |Y pstar 2| ≤ (2 / 10 : ℝ) * ζ := by
    have h1 := abs_le.mp (hG_ht w_top hw_top_mem)
    have h2 := abs_le.mp (hG_ht (w_top + logarithmicGraphStep) hw_step_mem)
    have hre2 : (w_top + logarithmicGraphStep).re = w_top.re := by simp [logarithmicGraphStep]
    rw [hre2] at h2
    exact abs_le.mpr ⟨by nlinarith only [h2.1, hp_lo, h3rGin, hτG_1e6, hζ],
      by nlinarith only [h1.2, hp_hi, h3rGin, hτG_1e6, hζ]⟩
  have hp_norm_lt : ‖coordinateToEuclidean (Y pstar)‖ < (13 / 10 : ℝ) * ζ := by
    have h1 := physical_norm_le_radius_add_height (Y pstar)
    have hrad : catenoidSpatialRadius (Y pstar) = ζ := by
      change ‖spatialGraphProjection 0 1 (Y pstar)‖ = ζ; rw [hp_proj, hz'_norm]
    rw [hrad] at h1; linarith only [h1, hp_z_abs, hζ]
  let Y_p : M → Fin 3 → ℝ := fun m => Y m - Y pstar
  have hYp_dil : Y_p = fun q => (1 : ℝ) • (Y q - Y pstar) := by funext q; simp [Y_p]
  have hYp_emb : IsClosedEmbedding Y_p := (Homeomorph.subRight (Y pstar)).isClosedEmbedding.comp embedded
  have hYp_reg : ∀ q, RegularImmersionChart Y_p (chartAt ℂ q) := fun q => by
    rw [hYp_dil]; exact regular_chart_positive_dilation (regular q) zero_lt_one (Y pstar)
  have hYp_min : ∀ q, coordinateMeanCurvature (Y_p ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0 := fun q => by
    have hcomp : Y_p ∘ (chartAt ℂ q).symm = fun w => (1 : ℝ) • ((Y ∘ (chartAt ℂ q).symm) w - Y pstar) := by
      funext w; simp [Y_p]
    rw [hcomp]; exact coordinate_minimal_dilation_translation one_ne_zero (Y pstar) (minimal q)
  have hYp_p0 : Y_p pstar = 0 := sub_self _
  have hYp_vert : ¬ Function.Injective
      (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y_p) ∘ (chartAt ℂ pstar).symm) ((chartAt ℂ pstar) pstar)) := by
    have hfd : fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y_p) ∘ (chartAt ℂ pstar).symm) ((chartAt ℂ pstar) pstar) =
        fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ pstar).symm) ((chartAt ℂ pstar) pstar) := by
      have hfun : (spatialGraphProjection 0 1 ∘ Y_p) ∘ (chartAt ℂ pstar).symm =
          fun w => ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ pstar).symm) w - spatialGraphProjection 0 1 (Y pstar) := by
        funext w; change spatialGraphProjection 0 1 (Y ((chartAt ℂ pstar).symm w) - Y pstar) = _; rw [map_sub]; rfl
      rw [hfun, fderiv_sub_const]
    rwa [hfd]
  -- 3. Extract nested generic transverse minimal disks `U_loc ⊆ U_sec ⊆ U` around `Y pstar`.
  obtain ⟨D_U, hDU⟩ := hUdisk
  have hfr_sec : ∀ m ∈ frontier U, (85 / 100 : ℝ) * R₀ < dist (coordinateToEuclidean (Y_p m)) (0 : 𝔼) := by
    intro m hm
    have h1 : ‖coordinateToEuclidean (Y m)‖ = R₀ := mem_sphere_zero_iff_norm.mp (hUfr m hm)
    rw [dist_zero_right]
    have htri := norm_add_le (coordinateToEuclidean (Y_p m)) (coordinateToEuclidean (Y pstar))
    have hsum : coordinateToEuclidean (Y_p m) + coordinateToEuclidean (Y pstar) = coordinateToEuclidean (Y m) := by
      rw [← map_add]; congr 1; ext j; simp [Y_p]
    rw [hsum, h1] at htri
    linarith only [htri, hp_norm_lt, h20ζ_lt_R₀, hR₀]
  obtain ⟨R_sec, hRsec_Ioo, hRsec_trans, hRsec_comp⟩ :=
    @thin_slab_transverse_subball_closed_disk_generic M _ _ instSC _ Y_p
      hYp_emb.continuous hYp_reg hYp_min U hUopen D_U hDU (0 : 𝔼)
      ((8 / 10 : ℝ) * R₀) ((85 / 100 : ℝ) * R₀) (by positivity) (by linarith only [hR₀]) hfr_sec
  have hRsec_pos : 0 < R_sec := lt_trans (by positivity) hRsec_Ioo.1
  have hp_ball_sec : coordinateToEuclidean (Y_p pstar) ∈ ball (0 : 𝔼) R_sec := by
    rw [hYp_p0, map_zero]; exact mem_ball_self hRsec_pos
  set U_sec : Set M := connectedComponentIn (U ∩ (coordinateToEuclidean ∘ Y_p) ⁻¹' ball (0 : 𝔼) R_sec) pstar
  obtain ⟨hUsec_open, hp_Usec, hUsec_cl_sub, hUsec_comp, hUsec_maps, hUsec_fr, ⟨D_sec, hDsec⟩⟩ :=
    hRsec_comp pstar hpU hp_ball_sec
  have hUsec_sub_U : U_sec ⊆ U := subset_closure.trans hUsec_cl_sub
  have hfr_loc : ∀ m ∈ frontier U_sec, (11 / 100 : ℝ) * ζ < dist (coordinateToEuclidean (Y_p m)) (0 : 𝔼) := by
    intro m hm
    have hs := mem_sphere.mp (hUsec_fr m hm)
    rw [hs]; linarith only [hRsec_Ioo.1, h20ζ_lt_R₀, hζ]
  obtain ⟨R_loc, hRloc_Ioo, _, hRloc_comp⟩ :=
    @thin_slab_transverse_subball_closed_disk_generic M _ _ instSC _ Y_p
      hYp_emb.continuous hYp_reg hYp_min U_sec hUsec_open D_sec hDsec (0 : 𝔼)
      ((1 / 10 : ℝ) * ζ) ((11 / 100 : ℝ) * ζ) (by positivity) (by linarith only [hζ]) hfr_loc
  have hRloc_pos : 0 < R_loc := lt_trans (by positivity) hRloc_Ioo.1
  have hp_ball_loc : coordinateToEuclidean (Y_p pstar) ∈ ball (0 : 𝔼) R_loc := by
    rw [hYp_p0, map_zero]; exact mem_ball_self hRloc_pos
  set U_loc : Set M := connectedComponentIn (U_sec ∩ (coordinateToEuclidean ∘ Y_p) ⁻¹' ball (0 : 𝔼) R_loc) pstar
  obtain ⟨hUloc_open, hp_Uloc, hUloc_cl_sub, _, hUloc_maps, hUloc_fr, hUloc_disk⟩ :=
    hRloc_comp pstar hp_Usec hp_ball_loc
  have hUloc_sub_Usec : U_loc ⊆ U_sec := subset_closure.trans hUloc_cl_sub
  have hUloc_sub_U : U_loc ⊆ U := hUloc_sub_Usec.trans hUsec_sub_U
  -- 4. Confine `U_loc` between `G_bot` and `G_top`, establishing the thin-slab height bound!
  have hUloc_conf := cm1_thm03_p7_Uloc_confined embedded.continuous hUloc_sub_U
    isPreconnected_connectedComponentIn hp_Uloc hrGin hτG0 hG_sm hG_gr hG_avoid
    h3rGin h12rGout hα_lo hα_hi hp_proj hp_lo hp_hi hRloc_Ioo.2
    (fun m hm => mem_ball_zero_iff.mp (hUloc_maps hm))
  have hUloc_slab : ∀ m ∈ U_loc, |Y_p m 2| ≤ δ_S * R_loc := by
    intro m hm
    change |Y m 2 - Y pstar 2| ≤ δ_S * R_loc
    have h1 := (hUloc_conf m hm).2.2
    have hτ_δ : τ_G ≤ δ_S / 70 := hτG_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hζ_le : ζ ≤ 10 * R_loc := by linarith only [hRloc_Ioo.1]
    have h7 : 7 * τ_G * ζ ≤ 70 * τ_G * R_loc := by nlinarith only [hζ_le, hτG0]
    nlinarith only [h1, h7, hτ_δ, hRloc_pos]
  -- 5. Invoke `hPropIII11` on `U_loc` and build secondary `2`-sheet spacer disk `u_S` on `U_sec`!
  obtain ⟨r_S0_in, r_S0_out, Ψ_S0, u_S0, hrS0_lo, hrS0_ω, hrS0_hi, hmg_S0, hΨS0_loc, hΨS0_inj, hmono_S0⟩ :=
    hIII11_S hYp_emb hYp_reg hYp_min hUloc_open hRloc_pos hp_Uloc hYp_p0 hUloc_disk
      hUloc_maps hUloc_fr hUloc_slab hYp_vert
  have hrS0_pos : 0 < r_S0_in := lt_of_lt_of_le (mul_pos hc_in_S_pos hRloc_pos) hrS0_lo
  set r₀_S : ℝ := 3 * r_S0_in
  have hr₀S_pos : 0 < r₀_S := by dsimp [r₀_S]; linarith only [hrS0_pos]
  have huS0_bdd : ∀ w ∈ almostFlatLogRegion r_S0_in r_S0_out (-Real.pi) N_in_S, |u_S0 w| ≤ r₀_S := by
    intro w hw
    have hgr : Y_p (Ψ_S0 w) 2 = u_S0 w := congrFun (hmg_S0.graph w hw) 2
    rw [← hgr]
    change |Y (Ψ_S0 w) 2 - Y pstar 2| ≤ r₀_S
    have h1 := (hUloc_conf _ (hΨS0_loc w hw)).2.2
    have hτ_c : τ_G ≤ (3 / 70 : ℝ) * c_in_S := hτG_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hζ_le : ζ ≤ 10 * R_loc := by linarith only [hRloc_Ioo.1]
    have h7 : 7 * τ_G * ζ ≤ 70 * τ_G * R_loc := by nlinarith only [hζ_le, hτG0]
    have h3c : 70 * τ_G * R_loc ≤ 3 * (c_in_S * R_loc) := by nlinarith only [hτ_c, hRloc_pos]
    dsimp only [r₀_S]; linarith only [h1, h7, h3c, hrS0_lo]
  have hΩ_req_le : Ω_req_S * r₀_S ≤ R_sec := by
    have hΩ_le : Ω_req_S ≤ Ω_p7 := (le_max_right _ _).trans (le_max_right _ _)
    have hΩreq_ζ : Ω_req_S * ζ < R₀ := by
      have h1 := (lt_div_iff₀ hΩ_p7_pos).mp hζ_lt
      nlinarith only [h1, hΩ_le, hζ]
    have hr0S_small : r₀_S < (1 / 10 : ℝ) * ζ := by
      have h1 : r_S0_in < r_S0_out := by nlinarith only [hrS0_ω, hω_S_gt1, hrS0_pos]
      dsimp only [r₀_S]; linarith only [h1, hrS0_hi, hRloc_Ioo.2, hζ]
    have hΩreq_pos : 0 < Ω_req_S := by
      have hω5 : 0 < ω_in_S / 5 := by linarith only [hω_in_S, hc_r1_S]
      nlinarith only [hΩ_req_S, hΩ_out_S, hω5]
    nlinarith only [hΩreq_ζ, hr0S_small, hΩreq_pos, hRsec_Ioo.1, hR₀]
  obtain ⟨α_S, u_S, hαS_lo, hαS_hi, hS_sm_gr_av, hS_sand⟩ :
      ∃ (α_S : ℝ) (u_S : ℂ → ℝ),
        5 * Real.pi ≤ α_S ∧
        α_S + 2 * Real.pi * ((2 : ℕ) : ℝ) ≤ 5 * Real.pi + 2 * Real.pi * ((N_in_S - 8 : ℕ) : ℝ) ∧
        (∀ w ∈ almostFlatLogRegion (c_r1_S * r₀_S) (R_sec / Ω_out_S) α_S 2,
          ContDiffAt ℝ ∞ u_S w ∧
          fderiv ℝ u_S w 1 ^ 2 + fderiv ℝ u_S w I ^ 2 ≤ (1 / 10 ^ 6 : ℝ) ^ 2 * Real.exp (2 * w.re) ∧
          (∀ m ∈ U_sec, Y_p m ≠ logarithmicGraph u_S w)) ∧
        (∀ w ∈ almostFlatLogRegion (c_r1_S * r₀_S) ((ω_in_S / 5) * r₀_S) α_S 2,
          (u_S0 (w + logarithmicGraphStep) < u_S w ∧ u_S w < u_S0 w) ∨
          (u_S0 w < u_S w ∧ u_S w < u_S0 (w + logarithmicGraphStep))) := by
    rcases hmono_S0 with hdec_S0 | hinc_S0
    · obtain ⟨α_S, u_S, h1, h2, h3, _, h5⟩ :=
        hPrimary_S M Y_p hYp_emb hYp_reg hYp_min R_sec hRsec_pos hRsec_trans
          U_sec hUsec_open ⟨D_sec, hDsec⟩ hUsec_maps hUsec_fr Ψ_S0 u_S0 r₀_S r_S0_in r_S0_out ε_in_S
          hr₀S_pos hrS0_pos (by dsimp [r₀_S]; linarith only [hrS0_pos])
          (by dsimp [r₀_S, ω_S] at hrS0_ω ⊢; nlinarith only [hrS0_ω, hω_in_S, hc_r1_S, hrS0_pos])
          hΩ_req_le hε_in_S_pos le_rfl hmg_S0 (fun w hw => hUloc_sub_Usec (hΨS0_loc w hw))
          hΨS0_inj hdec_S0 huS0_bdd
      exact ⟨α_S, u_S, h1, h2,
        fun w hw => ⟨(h3 w hw).1, by simpa only [min_self] using (h3 w hw).2.2.1, (h3 w hw).2.2.2.1⟩,
        fun w hw => Or.inl (h5 w hw)⟩
    · -- Right-handed spiral: reflect vertically `z ↦ -z`, build decreasing spacer `u_Sf`, then unflip `u_S = -u_Sf`!
      let Lf := cm1VerticalFlipCLE
      let Y_pf : M → Fin 3 → ℝ := fun m => (0 : Fin 3 → ℝ) + Lf (Y_p m)
      have hpres := cm1_orthogonal_affine_preserves_minimal_surface hYp_emb hYp_reg hYp_min Lf
        cm1VerticalFlipCLE_orthogonal (0 : Fin 3 → ℝ)
      obtain ⟨hYpf_emb, hYpf_reg, hYpf_min, hdist_f, htrans_f⟩ := hpres
      have hκ_f : ∀ m, surfaceCurvatureScale Y_pf m = surfaceCurvatureScale Y_p m :=
        cm1_thm03_curvatureScale_orthogonal_affine Lf cm1VerticalFlipCLE_orthogonal (0 : Fin 3 → ℝ)
      have hX0f : coordinateToEuclidean ((0 : Fin 3 → ℝ) + Lf (0 : Fin 3 → ℝ)) = (0 : 𝔼) := by
        simp [Lf]
      have hUsec_maps_f : MapsTo (coordinateToEuclidean ∘ Y_pf) U_sec (ball (0 : 𝔼) R_sec) := fun m hm => by
        rw [mem_ball, ← hX0f]; change dist (coordinateToEuclidean ((0 : Fin 3 → ℝ) + Lf (Y_p m))) _ < R_sec
        rw [hdist_f]; simpa [mem_ball] using hUsec_maps hm
      have hUsec_fr_f : ∀ m ∈ frontier U_sec, coordinateToEuclidean (Y_pf m) ∈ sphere (0 : 𝔼) R_sec := fun m hm => by
        rw [mem_sphere, ← hX0f]; change dist (coordinateToEuclidean ((0 : Fin 3 → ℝ) + Lf (Y_p m))) _ = R_sec
        rw [hdist_f]; simpa [mem_sphere] using hUsec_fr m hm
      have hRsec_trans_f : ∀ m : M, dist (coordinateToEuclidean (Y_pf m)) (0 : 𝔼) = R_sec →
          ∃ a : M, m ∈ (chartAt ℂ a).source ∧ ∃ v : ℂ,
            ⟪coordinateToEuclidean (fderiv ℝ (Y_pf ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) m) v),
              (0 : 𝔼) - coordinateToEuclidean (Y_pf m)⟫ ≠ 0 := fun m hm => by
        rw [← hX0f] at hm
        obtain ⟨a, ha, v, hv⟩ := htrans_f (0 : Fin 3 → ℝ) R_sec
          (fun q hq => by simpa only [map_zero] using hRsec_trans q (by simpa only [map_zero] using hq)) m hm
        exact ⟨a, ha, v, by rwa [hX0f] at hv⟩
      let u_S0f : ℂ → ℝ := fun w => -u_S0 w
      have hmg_S0f : AlmostFlatMultigraph Y_pf (surfaceCurvatureScale Y_pf)
          (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_S0 u_S0f r_S0_in r_S0_out (-Real.pi) N_in_S ε_in_S :=
        { orthogonal := fun _ _ => rfl
          continuous := hmg_S0.continuous
          graph := fun w hw => by
            have hgr : Y_p (Ψ_S0 w) = logarithmicGraph u_S0 w := hmg_S0.graph w hw
            change (0 : Fin 3 → ℝ) + Lf (Y_p (Ψ_S0 w)) = logarithmicGraph u_S0f w
            rw [zero_add, hgr]; ext j; fin_cases j <;> simp [Lf, cm1VerticalFlipCLE, logarithmicGraph, u_S0f]
          smooth := fun w hw => (hmg_S0.smooth w hw).neg
          minimal := fun w hw => by
            have h1 := cm1_logarithmicGraph_minimal_shift_flip (u := u_S0) (θ := 0) (flip := true) (w := w)
              (by simpa using hmg_S0.minimal w hw)
            simpa [cm1SignVal, u_S0f] using h1
          gradient := fun w hw => by
            have hfd : fderiv ℝ u_S0f w = -fderiv ℝ u_S0 w :=
              ((hmg_S0.smooth w hw).differentiableAt (by simp)).hasFDerivAt.neg.fderiv
            rw [hfd]; simpa [neg_sq] using hmg_S0.gradient w hw
          curvature := fun w hw => by rw [hκ_f]; exact hmg_S0.curvature w hw }
      obtain ⟨α_S, u_Sf, h1, h2, h3, _, h5⟩ :=
        hPrimary_S M Y_pf hYpf_emb hYpf_reg hYpf_min R_sec hRsec_pos hRsec_trans_f
          U_sec hUsec_open ⟨D_sec, hDsec⟩ hUsec_maps_f hUsec_fr_f Ψ_S0 u_S0f r₀_S r_S0_in r_S0_out ε_in_S
          hr₀S_pos hrS0_pos (by dsimp [r₀_S]; linarith only [hrS0_pos])
          (by dsimp [r₀_S, ω_S] at hrS0_ω ⊢; nlinarith only [hrS0_ω, hω_in_S, hc_r1_S, hrS0_pos])
          hΩ_req_le hε_in_S_pos le_rfl hmg_S0f (fun w hw => hUloc_sub_Usec (hΨS0_loc w hw))
          hΨS0_inj (fun w hw hw' => by dsimp [u_S0f]; linarith only [hinc_S0 w hw hw'])
          (fun w hw => by dsimp [u_S0f]; rw [abs_neg]; exact huS0_bdd w hw)
      refine ⟨α_S, fun w => -u_Sf w, h1, h2, fun w hw => ?_, fun w hw => ?_⟩
      · refine ⟨(h3 w hw).1.neg, ?_, ?_⟩
        · have hfd : fderiv ℝ (fun z => -u_Sf z) w = -fderiv ℝ u_Sf w :=
            ((h3 w hw).1.differentiableAt (by simp)).hasFDerivAt.neg.fderiv
          rw [hfd]; simpa only [FunLike.coe_neg, Pi.neg_apply, neg_sq, min_self] using (h3 w hw).2.2.1
        · intro m hm hEq
          apply (h3 w hw).2.2.2.1 m hm
          change (0 : Fin 3 → ℝ) + Lf (Y_p m) = logarithmicGraph u_Sf w
          rw [zero_add, hEq]; ext j; fin_cases j <;> simp [Lf, cm1VerticalFlipCLE, logarithmicGraph]
      · have hs := h5 w hw
        dsimp only [u_S0f] at hs
        exact Or.inr ⟨by linarith only [hs.2], by linarith only [hs.1]⟩
  -- 6. Close `False` via `cm1_thm03_p7_rerouting_loop_open`!
  set r_S_in : ℝ := c_r1_S * r₀_S
  set r_S_out : ℝ := R_sec / Ω_out_S
  have hrSin_pos : 0 < r_S_in := mul_pos (by linarith only [hc_r1_S]) hr₀S_pos
  set c₃ : ℝ := 96 * r_S_in / ζ
  have hc₃_pos : 0 < c₃ := div_pos (by positivity) hζ
  have hc₃_ge_min : c₃_min ≤ c₃ := by
    dsimp only [c₃, c₃_min, r_S_in, r₀_S]
    rw [le_div_iff₀ hζ]
    have h1 : 96 * (c_r1_S * (3 * r_S0_in)) = 288 * c_r1_S * r_S0_in := by ring
    have h2 : c_in_S * ((1 / 10 : ℝ) * ζ) < r_S0_in :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_left hRloc_Ioo.1 hc_in_S_pos) hrS0_lo
    have hcr1_pos : 0 < c_r1_S := by linarith only [hc_r1_S]
    have h3 : 288 * c_r1_S * (c_in_S * ((1 / 10 : ℝ) * ζ)) ≤ 288 * c_r1_S * r_S0_in :=
      mul_le_mul_of_nonneg_left h2.le (by positivity)
    have h4 : 28 * c_r1_S * c_in_S * ζ ≤ 288 * c_r1_S * (c_in_S * ((1 / 10 : ℝ) * ζ)) := by
      have : 0 < c_r1_S * c_in_S * ζ := by positivity
      linarith only [this]
    linarith only [h1, h3, h4]
  have hc₃_le1 : c₃ ≤ 1 := by
    dsimp only [c₃, r_S_in, r₀_S]
    rw [div_le_one hζ]
    have hω_gt : 160 * c_r1_S < ω_S := by dsimp [ω_S]; linarith only [hω_in_S, hc_r1_S]
    have h1 : 160 * c_r1_S * r_S0_in < r_S0_out :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right hω_gt hrS0_pos) hrS0_ω
    have h2 : r_S0_out < (2 / 100 : ℝ) * ζ := by linarith only [hrS0_hi, hRloc_Ioo.2, hζ]
    linarith only [h1, h2, hζ]
  have hτG_le_c3 : τ_G ≤ c₃ / 10 ^ 6 := by
    have h1 : τ_G ≤ c₃_min / 10 ^ 6 := hτG_le.trans ((min_le_left _ _).trans (min_le_left _ _))
    exact h1.trans (div_le_div_of_nonneg_right hc₃_ge_min (by norm_num))
  have hrSout_ge : (146 / 100 : ℝ) * ζ ≤ r_S_out := by
    dsimp only [r_S_out]
    have hΩS_pos : 0 < Ω_out_S := by linarith only [hΩ_out_S]
    rw [le_div_iff₀ hΩS_pos]
    have h4Ω : 4 * Ω_out_S ≤ Ω_p7 := (le_max_left _ _).trans (le_max_right _ _)
    have h1 : 4 * Ω_out_S * ζ < R₀ := by
      have hlt := (lt_div_iff₀ hΩ_p7_pos).mp hζ_lt
      nlinarith only [hlt, h4Ω, hζ]
    nlinarith only [h1, hRsec_Ioo.1, hΩS_pos, hζ]
  obtain ⟨θ_S, hθS_exp, hθS_lo, hθS_hi⟩ := cm1_thm03_p7_pick_opposite_angle φ₀ α_S
  let u_S_amb : ℂ → ℝ := fun w => u_S w + Y pstar 2
  have hS_amb_sm : ∀ w ∈ almostFlatLogRegion r_S_in r_S_out α_S 2, ContDiffAt ℝ ∞ u_S_amb w :=
    fun w hw => (hS_sm_gr_av w hw).1.add contDiffAt_const
  have hS_amb_gr : ∀ w ∈ almostFlatLogRegion r_S_in r_S_out α_S 2,
      fderiv ℝ u_S_amb w 1 ^ 2 + fderiv ℝ u_S_amb w I ^ 2 ≤ (1 / 10 ^ 6 : ℝ) ^ 2 * Real.exp (2 * w.re) := by
    intro w hw
    have hfd : fderiv ℝ u_S_amb w = fderiv ℝ u_S w := by
      have h1 := ((hS_sm_gr_av w hw).1.differentiableAt (by simp)).hasFDerivAt.add_const (Y pstar 2)
      exact h1.fderiv
    rw [hfd]
    exact (hS_sm_gr_av w hw).2.1
  have havoid_S_amb : ∀ w ∈ almostFlatLogRegion r_S_in r_S_out α_S 2, ∀ q ∈ U_sec,
      Y q ≠ ![z'.re, z'.im, 0] + logarithmicGraph u_S_amb w := by
    intro w hw q hq hEq
    apply (hS_sm_gr_av w hw).2.2 q hq
    ext j; fin_cases j
    · change Y q 0 - Y pstar 0 = (Complex.exp w).re
      have h0 : Y q 0 = z'.re + (Complex.exp w).re := congrFun hEq 0
      have hre : z'.re = Y pstar 0 := by rw [← hp_proj]; simp [spatialGraphProjection]
      linarith only [h0, hre]
    · change Y q 1 - Y pstar 1 = (Complex.exp w).im
      have h1 : Y q 1 = z'.im + (Complex.exp w).im := congrFun hEq 1
      have him : z'.im = Y pstar 1 := by rw [← hp_proj]; simp [spatialGraphProjection]
      linarith only [h1, him]
    · change Y q 2 - Y pstar 2 = u_S w
      have h2 : Y q 2 = 0 + (u_S w + Y pstar 2) := congrFun hEq 2
      linarith only [h2]
  -- Evaluate at `p = (ζ - c₃ * ζ / 24) * exp (φ₀ * I)` using `Ψ_S0 w_p, Ψ_S0 (w_p + 2πi) ∈ U_loc`.
  set p_pt : ℂ := ((ζ - c₃ * ζ / 24 : ℝ) : ℂ) * Complex.exp ((φ₀ : ℂ) * I)
  set w_p : ℂ := cm1SectorLog θ_S (p_pt - z')
  have hp_sub_z' : p_pt - z' = ((4 * r_S_in : ℝ) : ℂ) * (-Complex.exp ((φ₀ : ℂ) * I)) := by
    have hc3_val : c₃ * ζ / 24 = 4 * r_S_in := by dsimp only [c₃]; field_simp [hζ.ne']; ring
    dsimp only [p_pt]; rw [hz'_polar, hc3_val]; push_cast; ring
  have hwp_rot : (p_pt - z') * Complex.exp (-((θ_S : ℂ) * I)) = ((4 * r_S_in : ℝ) : ℂ) := by
    rw [hp_sub_z', Complex.exp_neg, hθS_exp, mul_assoc, mul_inv_cancel₀ (neg_ne_zero.mpr (Complex.exp_ne_zero _)), mul_one]
  have hwp_eq : w_p = (Real.log (4 * r_S_in) : ℂ) + (θ_S : ℂ) * I := by
    dsimp only [w_p]; unfold cm1SectorLog; rw [hwp_rot, ← Complex.ofReal_log (by positivity)]
  have hwp_ov : w_p ∈ almostFlatLogRegion r_S_in ((ω_in_S / 5) * r₀_S) α_S 2 := by
    rw [hwp_eq]
    have h4_lt : 4 * r_S_in < (ω_in_S / 5) * r₀_S := by
      dsimp only [r_S_in]; nlinarith only [hω_in_S, hc_r1_S, hr₀S_pos]
    exact ⟨by simp [Real.log_lt_log hrSin_pos (by linarith only [hrSin_pos] : r_S_in < 4 * r_S_in)],
      by simp [Real.log_lt_log (by positivity : 0 < 4 * r_S_in) h4_lt],
      by simp; linarith only [hθS_lo, hpi], by simp; linarith only [hθS_hi, hpi]⟩
  have hwp_S0 : w_p ∈ almostFlatLogRegion r_S0_in r_S0_out (-Real.pi) N_in_S := by
    rw [hwp_eq]
    have hlo : r_S0_in < 4 * r_S_in := by dsimp [r_S_in, r₀_S]; nlinarith only [hc_r1_S, hrS0_pos]
    have hhi : 4 * r_S_in < r_S0_out := by
      have h1 : 4 * r_S_in < (ω_in_S / 5) * r₀_S := by dsimp [r_S_in]; nlinarith only [hω_in_S, hc_r1_S, hr₀S_pos]
      have h2 : (ω_in_S / 5) * r₀_S < r_S0_out := by
        dsimp [r₀_S, ω_S] at hrS0_ω ⊢; nlinarith only [hrS0_ω, hω_in_S, hc_r1_S, hrS0_pos]
      linarith only [h1, h2]
    have hNcast : ((N_in_S - 8 : ℕ) : ℝ) + 8 = (N_in_S : ℝ) := by exact_mod_cast (Nat.sub_add_cancel (by omega))
    have h2cast : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2cast] at hαS_hi hθS_hi
    exact ⟨by simp [Real.log_lt_log hrS0_pos hlo], by simp [Real.log_lt_log (by positivity : 0 < 4 * r_S_in) hhi],
      by simp; linarith only [hαS_lo, hθS_lo, hpi],
      by simp; nlinarith only [hθS_hi, hαS_hi, hNcast, hpi]⟩
  have hwp2_S0 : w_p + logarithmicGraphStep ∈ almostFlatLogRegion r_S0_in r_S0_out (-Real.pi) N_in_S := by
    have hNcast : ((N_in_S - 8 : ℕ) : ℝ) + 8 = (N_in_S : ℝ) := by exact_mod_cast (Nat.sub_add_cancel (by omega))
    have h2cast : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2cast] at hαS_hi hθS_hi
    exact ⟨by simpa [logarithmicGraphStep] using hwp_S0.1,
      by simpa [logarithmicGraphStep] using hwp_S0.2.1,
      by simp [logarithmicGraphStep]; rw [hwp_eq]; simp; linarith only [hαS_lo, hθS_lo, hpi],
      by simp [logarithmicGraphStep]; rw [hwp_eq]; simp; nlinarith only [hθS_hi, hαS_hi, hNcast, hpi]⟩
  have hwp_exp : Complex.exp w_p = p_pt - z' :=
    cm1_sectorLog_exp (by rw [hwp_rot, ofReal_re]; positivity)
  set q_a : M := Ψ_S0 w_p
  set q_b : M := Ψ_S0 (w_p + logarithmicGraphStep)
  have hqa_loc : q_a ∈ U_loc := hΨS0_loc w_p hwp_S0
  have hqb_loc : q_b ∈ U_loc := hΨS0_loc (w_p + logarithmicGraphStep) hwp2_S0
  have hqa_proj : spatialGraphProjection 0 1 (Y q_a) = p_pt := by
    have hgr : Y_p q_a = logarithmicGraph u_S0 w_p := hmg_S0.graph w_p hwp_S0
    have h1 : spatialGraphProjection 0 1 (Y_p q_a) = p_pt - z' := by
      rw [hgr, ← hwp_exp]; apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
    have hsub : spatialGraphProjection 0 1 (Y_p q_a) = spatialGraphProjection 0 1 (Y q_a) - z' := by
      change spatialGraphProjection 0 1 (Y q_a - Y pstar) = _; rw [map_sub, hp_proj]
    rw [hsub] at h1; exact sub_left_inj.mp h1
  have hqb_proj : spatialGraphProjection 0 1 (Y q_b) = p_pt := by
    have hgr : Y_p q_b = logarithmicGraph u_S0 (w_p + logarithmicGraphStep) := hmg_S0.graph _ hwp2_S0
    have hexp2 : Complex.exp (w_p + logarithmicGraphStep) = p_pt - z' := by
      rw [Complex.exp_add, show Complex.exp logarithmicGraphStep = 1 by simp [logarithmicGraphStep], mul_one, hwp_exp]
    have h1 : spatialGraphProjection 0 1 (Y_p q_b) = p_pt - z' := by
      rw [hgr, ← hexp2]; apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
    have hsub : spatialGraphProjection 0 1 (Y_p q_b) = spatialGraphProjection 0 1 (Y q_b) - z' := by
      change spatialGraphProjection 0 1 (Y q_b - Y pstar) = _; rw [map_sub, hp_proj]
    rw [hsub] at h1; exact sub_left_inj.mp h1
  have hqa_y2 : Y q_a 2 = u_S0 w_p + Y pstar 2 := by
    have h2 : Y q_a 2 - Y pstar 2 = u_S0 w_p := congrFun (hmg_S0.graph w_p hwp_S0) 2
    linarith only [h2]
  have hqb_y2 : Y q_b 2 = u_S0 (w_p + logarithmicGraphStep) + Y pstar 2 := by
    have h2 : Y q_b 2 - Y pstar 2 = u_S0 (w_p + logarithmicGraphStep) := congrFun (hmg_S0.graph _ hwp2_S0) 2
    linarith only [h2]
  obtain ⟨q_top, q_bot, hqtop_loc, hqbot_loc, hqtop_proj, hqbot_proj, hbot_lt_S, hS_lt_top⟩ :
      ∃ q_top q_bot : M, q_top ∈ U_loc ∧ q_bot ∈ U_loc ∧
        spatialGraphProjection 0 1 (Y q_top) = p_pt ∧
        spatialGraphProjection 0 1 (Y q_bot) = p_pt ∧
        Y q_bot 2 < u_S_amb w_p ∧ u_S_amb w_p < Y q_top 2 := by
    rcases hS_sand w_p hwp_ov with hsand | hsand
    · exact ⟨q_a, q_b, hqa_loc, hqb_loc, hqa_proj, hqb_proj,
        by dsimp only [u_S_amb]; linarith only [hqb_y2, hsand.1],
        by dsimp only [u_S_amb]; linarith only [hqa_y2, hsand.2]⟩
    · exact ⟨q_b, q_a, hqb_loc, hqa_loc, hqb_proj, hqa_proj,
        by dsimp only [u_S_amb]; linarith only [hqa_y2, hsand.1],
        by dsimp only [u_S_amb]; linarith only [hqb_y2, hsand.2]⟩
  have hconf_top := hUloc_conf q_top hqtop_loc
  have hconf_bot := hUloc_conf q_bot hqbot_loc
  rw [hqtop_proj] at hconf_top
  rw [hqbot_proj] at hconf_bot
  have hc0_ht : |u_S_amb w_p - Y pstar 2| ≤ ζ / 2 := by
    have h1 := (abs_le.mp hconf_bot.2.2).1
    have h2 := (abs_le.mp hconf_top.2.2).2
    exact abs_le.mpr ⟨by nlinarith only [h1, hbot_lt_S, hτG_1e6, hζ],
      by nlinarith only [h2, hS_lt_top, hτG_1e6, hζ]⟩
  exact cm1_thm03_p7_rerouting_loop_open embedded.continuous regular minimal hUsec_open hUsec_comp
    (c₃ := c₃) (ζ := ζ) (φ₀ := φ₀) (d₃ := r_G_in / 5) (r₀ := 1)
    (r_G_in := r_G_in) (r_G_out := r_G_out) (α_G := α_G) (τ_G := τ_G) (θ_top := φ₀)
    (r_S_in := r_S_in) (r_S_out := r_S_out) (α_S := α_S) (τ_S := 1 / 10 ^ 6) (θ_S := θ_S)
    (R_sec := R_sec) (c₀ := Y pstar)
    hc₃_pos hc₃_le1 hζ (by linarith only [hrGin]) (by linarith only [h3rGin])
    hrGin (by ring_nf; exact le_rfl) (by linarith only [h12rGout, hζ])
    hτG0 hτG_le_c3 hG_sm hG_gr rfl hα_lo hα_hi
    hrSin_pos (by dsimp [c₃]; field_simp [hζ.ne']; linarith) hrSout_ge
    (by norm_num) le_rfl hS_amb_sm hS_amb_gr hθS_exp hθS_lo hθS_hi
    (by rw [hp_proj, hz'_polar])
    (by linarith only [hRsec_Ioo.1, h20ζ_lt_R₀, hζ])
    (fun m hm => by
      have hs := mem_sphere_zero_iff_norm.mp (hUsec_fr m hm)
      exact hs.ge)
    (by dsimp only; rw [← hz'_polar]; exact hc0_ht)
    (fun w hw m hm => hG_avoid w hw m (hUsec_sub_U hm))
    (fun w hw m hm => by dsimp only; rw [← hz'_polar]; exact havoid_S_amb w hw m hm)
    (by dsimp only; rw [← hz'_polar]
        exact ⟨by linarith only [hconf_bot.1, hbot_lt_S],
          by linarith only [hconf_top.2.1, hS_lt_top]⟩)
    (by dsimp only; rw [← hz'_polar]
        exact ⟨q_top, hUloc_sub_Usec hqtop_loc, hqtop_proj,
          by linarith only [hS_lt_top], hconf_top.2.1⟩)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_thm03_p7_band_nonvertical
