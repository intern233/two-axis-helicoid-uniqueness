import TwoAxisHelicoid.CM1PushoffNodalCore

/-!
# No Nodal Cycle for Harmonic Level Sets on a Planar Disk

Proves `cm1_harmonic_branches_disjoint`: at any regular zero `x ∈ interior D` of a harmonic
function `f : ℂ → ℝ` on `ball (0 : ℂ) 1`, removing a small conformal regular chart box `B_x`
around `x`, the two exit points `p_x± = e.symm (0, (e x).2 ± δ)` lie in **distinct** connected
components of `Z \ B_x` (proved via the Möbius quotient `(L_C - q_ε⁺) / (L_C - q_ε⁻)` of
circle degree `+1` vs `0 - 0 = 0`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- Local Möbius quotient approximation near a conformal regular zero point `x`. -/
private lemma cm1_mobius_near_approx
    {e : OpenPartialHomeomorph ℂ (ℝ × ℝ)} {x g : ℂ} {y₀ r₁ ε s : ℝ}
    (hg : g ≠ 0) (hε_pos : 0 < ε) (hε_le : ε ≤ r₁) (hs_abs : |s| ≤ r₁)
    (hr₁_approx : ∀ p : ℝ × ℝ, ‖p‖ ≤ r₁ →
      ‖e.symm (p.1, y₀ + p.2) - x - cm1ConformalInvCLM g p‖ ≤ (1 / (200 * ‖g‖)) * ‖p‖) :
    let q_pos : ℂ := e.symm (ε, y₀)
    let q_neg : ℂ := e.symm (-ε, y₀)
    let M : ℂ := (-(ε : ℂ) - (s : ℂ) * I) / ((ε : ℂ) - (s : ℂ) * I)
    ‖(e.symm (0, y₀ + s) - q_pos) / (e.symm (0, y₀ + s) - q_neg) - M‖ < 1 / 10 := by
  intro q_pos q_neg M
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hps_norm : ‖((0 : ℝ), s)‖ ≤ r₁ := by
    rw [Prod.norm_def, norm_zero, Real.norm_eq_abs, max_eq_right (abs_nonneg s)]
    exact hs_abs
  have hpe_norm : ‖(ε, (0 : ℝ))‖ ≤ r₁ := by
    rw [Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_of_pos hε_pos, max_eq_left hε_pos.le]
    exact hε_le
  have hne_norm : ‖(-ε, (0 : ℝ))‖ ≤ r₁ := by
    rw [Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_neg, abs_of_pos hε_pos, max_eq_left hε_pos.le]
    exact hε_le
  have ha_app := hr₁_approx (0, s) hps_norm
  have hb_app := hr₁_approx (ε, 0) hpe_norm
  have hc_app := hr₁_approx (-ε, 0) hne_norm
  simp only [add_zero] at hb_app hc_app
  set a₀ : ℂ := cm1ConformalInvCLM g (-ε, s)
  set b₀ : ℂ := cm1ConformalInvCLM g (ε, s)
  have hM_eq : a₀ / b₀ = M := by
    dsimp only [a₀, b₀, M]
    rw [cm1ConformalInvCLM_apply, cm1ConformalInvCLM_apply]
    have hc_ne : g / ((‖g‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      div_ne_zero hg (Complex.ofReal_ne_zero.mpr (by positivity))
    rw [mul_div_mul_left _ _ hc_ne]
    push_cast; rfl
  have hnorm_a₀ : ‖a₀‖ = Real.sqrt (ε ^ 2 + s ^ 2) / ‖g‖ := by
    dsimp only [a₀]; rw [cm1ConformalInvCLM_norm hg, neg_sq]
  have hnorm_b₀ : ‖b₀‖ = Real.sqrt (ε ^ 2 + s ^ 2) / ‖g‖ := by
    dsimp only [b₀]; rw [cm1ConformalInvCLM_norm hg]
  have hsqrt_ge : max |s| ε ≤ Real.sqrt (ε ^ 2 + s ^ 2) := by
    apply max_le
    · conv_lhs => rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
    · conv_lhs => rw [← Real.sqrt_sq hε_pos.le]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s])
  have h1_sum : ‖((0 : ℝ), s)‖ + ‖(ε, (0 : ℝ))‖ ≤ 2 * Real.sqrt (ε ^ 2 + s ^ 2) := by
    rw [Prod.norm_def, Prod.norm_def, norm_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      max_eq_right (abs_nonneg s), abs_of_pos hε_pos, max_eq_left hε_pos.le]
    have h1 := le_max_left |s| ε
    have h2 := le_max_right |s| ε
    linarith
  have h2_sum : ‖((0 : ℝ), s)‖ + ‖(-ε, (0 : ℝ))‖ ≤ 2 * Real.sqrt (ε ^ 2 + s ^ 2) := by
    rw [Prod.norm_def, Prod.norm_def, norm_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      max_eq_right (abs_nonneg s), abs_neg, abs_of_pos hε_pos, max_eq_left hε_pos.le]
    have h1 := le_max_left |s| ε
    have h2 := le_max_right |s| ε
    linarith
  have hlin_a : cm1ConformalInvCLM g (0, s) - cm1ConformalInvCLM g (ε, 0) = a₀ := by
    rw [← map_sub]; congr 1; ext <;> simp
  have hlin_b : cm1ConformalInvCLM g (0, s) - cm1ConformalInvCLM g (-ε, 0) = b₀ := by
    rw [← map_sub]; congr 1; ext <;> simp
  have herr_a : ‖(e.symm (0, y₀ + s) - q_pos) - a₀‖ ≤ (1 / 50 : ℝ) * ‖a₀‖ := by
    have hrew : (e.symm (0, y₀ + s) - q_pos) - a₀ =
        (e.symm (0, y₀ + s) - x - cm1ConformalInvCLM g (0, s)) -
        (q_pos - x - cm1ConformalInvCLM g (ε, 0)) := by rw [← hlin_a]; ring
    rw [hrew]
    calc ‖(e.symm (0, y₀ + s) - x - cm1ConformalInvCLM g (0, s)) -
            (q_pos - x - cm1ConformalInvCLM g (ε, 0))‖
        ≤ ‖e.symm (0, y₀ + s) - x - cm1ConformalInvCLM g (0, s)‖ +
          ‖q_pos - x - cm1ConformalInvCLM g (ε, 0)‖ := norm_sub_le _ _
      _ ≤ (1 / (200 * ‖g‖)) * ‖((0 : ℝ), s)‖ + (1 / (200 * ‖g‖)) * ‖(ε, (0 : ℝ))‖ :=
          add_le_add ha_app hb_app
      _ = (1 / (200 * ‖g‖)) * (‖((0 : ℝ), s)‖ + ‖(ε, (0 : ℝ))‖) := by ring
      _ ≤ (1 / (200 * ‖g‖)) * (2 * Real.sqrt (ε ^ 2 + s ^ 2)) :=
          mul_le_mul_of_nonneg_left h1_sum (by positivity)
      _ ≤ (1 / 50 : ℝ) * ‖a₀‖ := by
          rw [hnorm_a₀]
          have hsq0 : 0 ≤ Real.sqrt (ε ^ 2 + s ^ 2) := Real.sqrt_nonneg _
          have hrew2 : (1 / (200 * ‖g‖)) * (2 * Real.sqrt (ε ^ 2 + s ^ 2)) =
              (1 / 100 : ℝ) * (Real.sqrt (ε ^ 2 + s ^ 2) / ‖g‖) := by field_simp [hgn.ne']; ring
          rw [hrew2]; nlinarith [div_nonneg hsq0 hgn.le]
  have herr_b : ‖(e.symm (0, y₀ + s) - q_neg) - b₀‖ ≤ (1 / 50 : ℝ) * ‖b₀‖ := by
    have hrew : (e.symm (0, y₀ + s) - q_neg) - b₀ =
        (e.symm (0, y₀ + s) - x - cm1ConformalInvCLM g (0, s)) -
        (q_neg - x - cm1ConformalInvCLM g (-ε, 0)) := by rw [← hlin_b]; ring
    rw [hrew]
    calc ‖(e.symm (0, y₀ + s) - x - cm1ConformalInvCLM g (0, s)) -
            (q_neg - x - cm1ConformalInvCLM g (-ε, 0))‖
        ≤ ‖e.symm (0, y₀ + s) - x - cm1ConformalInvCLM g (0, s)‖ +
          ‖q_neg - x - cm1ConformalInvCLM g (-ε, 0)‖ := norm_sub_le _ _
      _ ≤ (1 / (200 * ‖g‖)) * ‖((0 : ℝ), s)‖ + (1 / (200 * ‖g‖)) * ‖(-ε, (0 : ℝ))‖ :=
          add_le_add ha_app hc_app
      _ = (1 / (200 * ‖g‖)) * (‖((0 : ℝ), s)‖ + ‖(-ε, (0 : ℝ))‖) := by ring
      _ ≤ (1 / (200 * ‖g‖)) * (2 * Real.sqrt (ε ^ 2 + s ^ 2)) :=
          mul_le_mul_of_nonneg_left h2_sum (by positivity)
      _ ≤ (1 / 50 : ℝ) * ‖b₀‖ := by
          rw [hnorm_b₀]
          have hsq0 : 0 ≤ Real.sqrt (ε ^ 2 + s ^ 2) := Real.sqrt_nonneg _
          have hrew2 : (1 / (200 * ‖g‖)) * (2 * Real.sqrt (ε ^ 2 + s ^ 2)) =
              (1 / 100 : ℝ) * (Real.sqrt (ε ^ 2 + s ^ 2) / ‖g‖) := by field_simp [hgn.ne']; ring
          rw [hrew2]; nlinarith [div_nonneg hsq0 hgn.le]
  rw [← hM_eq]
  exact cm1_quotient_perturbation
    (by rw [hnorm_b₀]; exact div_pos (Real.sqrt_pos.mpr (by positivity)) hgn)
    (hnorm_a₀.trans hnorm_b₀.symm) herr_a herr_b

/-- Elementary real/imaginary sign checks for any `z : ℂ` within `1/10` of the ideal Möbius ratio
`(-ε - s * I) / (ε - s * I)`. Factored out so `nlinarith` runs on a 4-hypothesis context. -/
private lemma cm1_mobius_approx_signs {ε s : ℝ} {z : ℂ} (hε : 0 < ε)
    (hM : ‖z - (-(ε : ℂ) - (s : ℂ) * I) / ((ε : ℂ) - (s : ℂ) * I)‖ < 1 / 10) :
    (|s| ≤ ε / 2 → z.re ≤ 0 ∧ z ≠ 0) ∧
    (s = -(ε / 2) → 0 < z.im) ∧
    (s = ε / 2 → z.im < 0) ∧
    (ε / 2 ≤ |s| → z ∈ Complex.slitPlane) := by
  set M : ℂ := (-(ε : ℂ) - (s : ℂ) * I) / ((ε : ℂ) - (s : ℂ) * I)
  have hre_diff : |z.re - M.re| < 1 / 10 := (Complex.abs_re_le_norm (z - M)).trans_lt hM
  have him_diff : |z.im - M.im| < 1 / 10 := (Complex.abs_im_le_norm (z - M)).trans_lt hM
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hs_le
    have hMre : M.re ≤ -(3 / 5 : ℝ) := by
      rw [(cm1_mobius_ideal_props (s := s) hε).1, div_le_iff₀ (by positivity)]
      have hsq : s ^ 2 ≤ (ε / 2) ^ 2 := by nlinarith only [abs_le.mp hs_le]
      nlinarith only [hsq, hε]
    have hre_lt : z.re < -(1 / 2 : ℝ) := by linarith only [(abs_lt.mp hre_diff).2, hMre]
    exact ⟨by linarith only [hre_lt], fun h0 => by rw [h0] at hre_lt; norm_num at hre_lt⟩
  · intro hs_eq
    have hMim : M.im = 4 / 5 := by
      rw [(cm1_mobius_ideal_props (s := s) hε).2, hs_eq]; field_simp [hε.ne']; ring
    linarith only [(abs_lt.mp him_diff).1, hMim]
  · intro hs_eq
    have hMim : M.im = -(4 / 5) := by
      rw [(cm1_mobius_ideal_props (s := s) hε).2, hs_eq]; field_simp [hε.ne']; ring
    linarith only [(abs_lt.mp him_diff).2, hMim]
  · intro hs_ge
    rw [Complex.mem_slitPlane_iff]
    by_cases hs2 : 2 * ε ≤ |s|
    · left
      have hMre : 3 / 5 ≤ M.re := by
        rw [(cm1_mobius_ideal_props (s := s) hε).1, le_div_iff₀ (by positivity)]
        have hsq : (2 * ε) ^ 2 ≤ s ^ 2 := by rw [← sq_abs s]; nlinarith only [hs2, hε]
        nlinarith only [hsq, hε]
      linarith only [(abs_lt.mp hre_diff).1, hMre]
    · right
      push Not at hs2
      have hMim_abs : 4 / 5 ≤ |M.im| := by
        rw [(cm1_mobius_ideal_props (s := s) hε).2, abs_div, abs_neg,
          abs_of_pos (by positivity : 0 < s ^ 2 + ε ^ 2), le_div_iff₀ (by positivity)]
        have h1 : |2 * ε * s| = 2 * ε * |s| := by rw [abs_mul, abs_of_pos (by positivity)]
        rw [h1]
        have hprod : (|s| - ε / 2) * (2 * ε - |s|) ≥ 0 :=
          mul_nonneg (by linarith only [hs_ge]) (by linarith only [hs2])
        have hsq : |s| ^ 2 = s ^ 2 := sq_abs s
        nlinarith only [hprod, hsq, hε]
      intro h0
      rw [h0, zero_sub, abs_neg] at him_diff
      linarith only [him_diff, hMim_abs]

/-! ## 5. Lemma 2: No nodal cycle (`Disjoint C_x⁺ C_x⁻`) -/

/-- **No nodal cycle at a regular zero point `x ∈ interior D`.**
In a small conformal chart box `B_x` around `x`, the two exit points `p_x± = e.symm (0, y₀ ± δ)`
lie in **distinct** connected components of `Z \ B_x`. -/
theorem cm1_harmonic_branches_disjoint
    {f : ℂ → ℝ} (hf : HarmonicOnNhd f (ball (0 : ℂ) 1))
    {D : Set ℂ} (hDcomp : IsCompact D) (hDsub : D ⊆ ball (0 : ℂ) 1) (hDc : IsPreconnected Dᶜ)
    (H : closedBall (0 : ℂ) 1 ≃ₜ D)
    (hH : ∀ z : closedBall (0 : ℂ) 1, z.1 ∈ ball (0 : ℂ) 1 ↔ (H z).1 ∈ interior D)
    {x : ℂ} (hx : x ∈ interior D) (hfx : f x = 0) (hnc : fderiv ℝ f x ≠ 0)
    {e : OpenPartialHomeomorph ℂ (ℝ × ℝ)} {g : ℂ} (hg : g ≠ 0)
    (hxe : x ∈ e.source) (he1 : ∀ w, (e w).1 = f w)
    (heinv : HasFDerivAt e.symm (cm1ConformalInvCLM g) (e x))
    {δ : ℝ} (hδ : 0 < δ)
    (hbox_sub : Icc (-δ) δ ×ˢ Icc ((e x).2 - δ) ((e x).2 + δ) ⊆ e.target)
    (hbox_int : e.symm '' (Icc (-δ) δ ×ˢ Icc ((e x).2 - δ) ((e x).2 + δ)) ⊆ interior D) :
    let Z : Set ℂ := {z ∈ D | f z = 0}
    let B_x : Set ℂ := e.symm '' (Ioo (-δ) δ ×ˢ Ioo ((e x).2 - δ) ((e x).2 + δ))
    let p_pos : ℂ := e.symm (0, (e x).2 + δ)
    let p_neg : ℂ := e.symm (0, (e x).2 - δ)
    Disjoint (connectedComponentIn (Z \ B_x) p_pos) (connectedComponentIn (Z \ B_x) p_neg) := by
  intro Z B_x p_pos p_neg
  set y₀ : ℝ := (e x).2
  have hex_eq : e x = (0, y₀) := Prod.ext (by rw [he1 x, hfx]) rfl
  have hB_open : IsOpen B_x := by
    have hEq : B_x = e.source ∩ e ⁻¹' (Ioo (-δ) δ ×ˢ Ioo (y₀ - δ) (y₀ + δ)) := by
      ext w; constructor
      · rintro ⟨q, hq, rfl⟩
        have hqt : q ∈ e.target := hbox_sub ⟨⟨hq.1.1.le, hq.1.2.le⟩, ⟨hq.2.1.le, hq.2.2.le⟩⟩
        exact ⟨e.map_target hqt,
          by show e (e.symm q) ∈ Ioo (-δ) δ ×ˢ Ioo (y₀ - δ) (y₀ + δ); rw [e.right_inv hqt]; exact hq⟩
      · rintro ⟨hws, hwe⟩
        exact ⟨e w, hwe, e.left_inv hws⟩
    rw [hEq]
    exact e.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_Ioo)
  -- Suppose for contradiction that `C_pos` and `C_neg` intersect, so they are equal (`C'`).
  rw [Set.disjoint_left]
  intro w_common hw_pos hw_neg
  have hC_eq : connectedComponentIn (Z \ B_x) p_pos = connectedComponentIn (Z \ B_x) p_neg :=
    (connectedComponentIn_eq hw_pos).trans (connectedComponentIn_eq hw_neg).symm
  let C' : Set ℂ := connectedComponentIn (Z \ B_x) p_pos
  have hp_pos_mem : p_pos ∈ C' :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨w_common, hw_pos⟩)
  have hp_neg_mem : p_neg ∈ C' := by
    dsimp only [C']; rw [hC_eq]
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨w_common, hw_neg⟩)
  have hC'_sub : C' ⊆ Z \ B_x := connectedComponentIn_subset _ _
  -- Step 1: Build paths `P_pos` (from `e.symm (δ/2, y₀)` to `2`) and `P_neg` (from `e.symm (-δ/2, y₀)` to `2`) in `Zᶜ`.
  have hq_box : ∀ t ∈ Icc (-δ / 2) (δ / 2), (t, y₀) ∈ Icc (-δ) δ ×ˢ Icc (y₀ - δ) (y₀ + δ) :=
    fun t ht => ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ⟨by linarith, by linarith⟩⟩
  have hq_pos_int : e.symm (δ / 2, y₀) ∈ interior D :=
    hbox_int ⟨(δ / 2, y₀), hq_box (δ / 2) ⟨by linarith, le_rfl⟩, rfl⟩
  have hq_neg_int : e.symm (-δ / 2, y₀) ∈ interior D :=
    hbox_int ⟨(-δ / 2, y₀), hq_box (-δ / 2) ⟨le_rfl, by linarith⟩, rfl⟩
  have hfq_pos : f (e.symm (δ / 2, y₀)) = δ / 2 := by
    rw [← he1, e.right_inv (hbox_sub (hq_box (δ / 2) ⟨by linarith, le_rfl⟩))]
  have hfq_neg : f (e.symm (-δ / 2, y₀)) = -δ / 2 := by
    rw [← he1, e.right_inv (hbox_sub (hq_box (-δ / 2) ⟨le_rfl, by linarith⟩))]
  obtain ⟨P_pos, hPpos_sub⟩ := cm1_harmonic_sign_path_to_ext hf (interior_subset hx |> hDsub) hnc
    hDcomp hDsub hDc H hH hq_pos_int (by rw [hfq_pos]; positivity)
  obtain ⟨P_neg, hPneg_sub⟩ := cm1_harmonic_sign_path_to_ext hf (interior_subset hx |> hDsub) hnc
    hDcomp hDsub hDc H hH hq_neg_int (by rw [hfq_neg]; linarith)
  -- Compact set `K_avoid` disjoint from `C'`: `range P_pos ∪ range P_neg ∪ horiz_seg ∪ {‖z‖ ≥ 3/2}`.
  let horiz_seg : Set ℂ := e.symm '' (Icc (-δ / 2) (δ / 2) ×ˢ {y₀})
  have hhoriz_comp : IsCompact horiz_seg :=
    (isCompact_Icc.prod isCompact_singleton).image_of_continuousOn
      (e.continuousOn_symm.mono fun q hq => hbox_sub (hq_box q.1 hq.1 |> fun h => by
        rw [show q = (q.1, y₀) from Prod.ext rfl hq.2]; exact h))
  let K_avoid : Set ℂ := range P_pos ∪ range P_neg ∪ horiz_seg ∪ {z : ℂ | 3 / 2 ≤ ‖z‖}
  have hK_closed : IsClosed K_avoid :=
    (((isCompact_range P_pos.continuous).isClosed.union
      (isCompact_range P_neg.continuous).isClosed).union hhoriz_comp.isClosed).union
      (isClosed_le continuous_const continuous_norm)
  have hC'_sub_open : C' ⊆ K_avoidᶜ := by
    intro w hwC hmem
    have hwZB := hC'_sub hwC
    rcases hmem with ((hP1 | hP2) | hHseg) | hFar
    · obtain ⟨t, rfl⟩ := hP1; exact hPpos_sub t hwZB.1
    · obtain ⟨t, rfl⟩ := hP2; exact hPneg_sub t hwZB.1
    · obtain ⟨q, ⟨hq1, hq2⟩, rfl⟩ := hHseg
      have hq_in : q ∈ Ioo (-δ) δ ×ˢ Ioo (y₀ - δ) (y₀ + δ) :=
        ⟨⟨by linarith [hq1.1], by linarith [hq1.2]⟩, ⟨by rw [hq2]; linarith, by rw [hq2]; linarith⟩⟩
      exact hwZB.2 ⟨q, hq_in, rfl⟩
    · have hwlt : ‖w‖ < 1 := by simpa [mem_ball, dist_zero_right] using hDsub hwZB.1.1
      have hwge : (3 / 2 : ℝ) ≤ ‖w‖ := hFar
      linarith
  -- Connected open neighborhood `O_C₀` of `C'` inside `K_avoidᶜ`, giving a path `γ_C` from `p_pos` to `p_neg`.
  let O_C₀ : Set ℂ := connectedComponentIn K_avoidᶜ p_pos
  have hOC_open : IsOpen O_C₀ := hK_closed.isOpen_compl.connectedComponentIn
  have hC'_in_OC : C' ⊆ O_C₀ :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn hp_pos_mem hC'_sub_open
  have hOC_path : IsPathConnected O_C₀ :=
    hOC_open.isConnected_iff_isPathConnected.mp
      ⟨⟨p_pos, hC'_in_OC hp_pos_mem⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨γ_C, hγC_sub⟩ := hOC_path.joinedIn p_pos (hC'_in_OC hp_pos_mem) p_neg (hC'_in_OC hp_neg_mem)
  have hγC_avoid : ∀ t : unitInterval, γ_C t ∉ K_avoid := fun t =>
    connectedComponentIn_subset K_avoidᶜ p_pos (hγC_sub t)
  -- Step 2: Build the closed `1`-periodic loop `L_raw : ℝ → ℂ` (along `S_t` on `[0, 1/2]` and `γ_C` on `[1/2, 1]`).
  let L0 : ℝ → ℂ := fun t =>
    if t ≤ 1 / 2 then e.symm (0, y₀ + (4 * t - 1) * δ)
    else γ_C ⟨min 1 (max 0 (2 * t - 1)), ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩
  have hL0_left : ∀ t ∈ Icc (0 : ℝ) (1 / 2), L0 t = e.symm (0, y₀ + (4 * t - 1) * δ) :=
    fun t ht => by simp only [L0, ht.2, ↓reduceIte]
  have hL0_right : ∀ t ∈ Icc (1 / 2 : ℝ) 1,
      L0 t = γ_C ⟨min 1 (max 0 (2 * t - 1)), ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩ := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | hlt
    · simp only [L0, le_refl, ↓reduceIte]
      have harg : (⟨min 1 (max 0 (2 * (1 / 2 : ℝ) - 1)),
          ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩ : unitInterval) = 0 := by
        apply Subtype.ext; norm_num
      rw [harg, γ_C.source]
      show e.symm (0, y₀ + (4 * (1 / 2 : ℝ) - 1) * δ) = e.symm (0, y₀ + δ)
      congr 2; ring
    · simp only [L0, not_le.mpr hlt, ↓reduceIte]
  have hL0_cont : ContinuousOn L0 (Icc (0 : ℝ) 1) := by
    rw [show Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 from
      (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · refine ContinuousOn.congr (f := fun t : ℝ => e.symm (0, y₀ + (4 * t - 1) * δ)) ?_ hL0_left
      refine e.continuousOn_symm.comp
        (continuous_const.prodMk (continuous_const.add ((continuous_const.mul continuous_id |>.sub
          continuous_const).mul continuous_const))).continuousOn ?_
      intro t ht
      exact hbox_sub ⟨⟨by linarith, by linarith⟩, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩⟩
    · refine ContinuousOn.congr ?_ hL0_right
      exact (γ_C.continuous.comp (Continuous.subtype_mk
        (continuous_const.min (continuous_const.max ((continuous_const.mul continuous_id).sub
          continuous_const))) _)).continuousOn
  have hL0_end : L0 0 = L0 1 := by
    rw [hL0_left 0 ⟨le_rfl, by norm_num⟩, hL0_right 1 ⟨by norm_num, le_rfl⟩]
    have harg : (⟨min 1 (max 0 (2 * (1 : ℝ) - 1)),
        ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩ : unitInterval) = 1 := by
      apply Subtype.ext; norm_num
    rw [harg, γ_C.target]
    show e.symm (0, y₀ + (4 * (0 : ℝ) - 1) * δ) = e.symm (0, y₀ - δ)
    congr 2; ring
  -- Lift `L0` to `L_C : OrientationCircle → ℂ` via `AddCircle.liftIco`.
  let L_C : OrientationCircle → ℂ := AddCircle.liftIco 1 0 L0
  have hLC_cont : Continuous L_C := AddCircle.liftIco_zero_continuous hL0_end hL0_cont
  have hLC_eq : ∀ t ∈ Icc (0 : ℝ) 1, L_C (t : OrientationCircle) = L0 t := by
    intro t ht
    rcases ht.2.lt_or_eq with hlt | rfl
    · exact AddCircle.liftIco_coe_apply (by simp [ht.1, hlt])
    · have h10 : ((1 : ℝ) : OrientationCircle) = ((0 : ℝ) : OrientationCircle) := by
        have h := AddCircle.coe_add_period (1 : ℝ) (0 : ℝ)
        simpa only [zero_add] using h
      dsimp only [L_C]
      rw [h10, AddCircle.liftIco_coe_apply (by simp : (0 : ℝ) ∈ Ico 0 (0 + 1)), hL0_end]
  -- Every point on `range L_C` has `‖z‖ < 3/2`, misses `range P_pos`, misses `range P_neg`,
  -- and misses `e.symm (u, y₀)` for all `u ∈ [-δ/2, δ/2] \ {0}`.
  have hLC_mem : ∀ a : OrientationCircle,
      (∃ t ∈ Icc (0 : ℝ) (1 / 2), L_C a = e.symm (0, y₀ + (4 * t - 1) * δ)) ∨
      (∃ s : unitInterval, L_C a = γ_C s) := by
    intro a
    let u := AddCircle.equivIco (1 : ℝ) 0 a
    have hu_mem : u.1 ∈ Icc (0 : ℝ) 1 := ⟨u.2.1, by linarith [u.2.2]⟩
    have ha_eq : ((u.1 : ℝ) : OrientationCircle) = a := AddCircle.coe_equivIco
    rw [← ha_eq, hLC_eq u.1 hu_mem]
    by_cases hle : u.1 ≤ 1 / 2
    · left; exact ⟨u.1, ⟨hu_mem.1, hle⟩, hL0_left u.1 ⟨hu_mem.1, hle⟩⟩
    · right; exact ⟨_, hL0_right u.1 ⟨le_of_not_ge hle, hu_mem.2⟩⟩
  have hLC_norm_lt : ∀ a : OrientationCircle, ‖L_C a‖ < 3 / 2 := by
    intro a
    rcases hLC_mem a with ⟨t, ht, hEq⟩ | ⟨s, hEq⟩
    · rw [hEq]
      have hbox_t : (0, y₀ + (4 * t - 1) * δ) ∈ Icc (-δ) δ ×ˢ Icc (y₀ - δ) (y₀ + δ) :=
        ⟨⟨by linarith, by linarith⟩, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩⟩
      have hlt1 : ‖e.symm (0, y₀ + (4 * t - 1) * δ)‖ < 1 := by
        simpa [mem_ball, dist_zero_right] using hDsub (interior_subset (hbox_int ⟨_, hbox_t, rfl⟩))
      linarith
    · rw [hEq]
      by_contra hge; push Not at hge
      exact hγC_avoid s (Or.inr hge)
  have hLC_miss_P : ∀ (P : Path (e.symm (δ / 2, y₀)) (2 : ℂ))
      (hP : ∀ s, P s ∉ Z) (hPinK : range P ⊆ K_avoid),
      ∀ a : OrientationCircle, ∀ s : unitInterval, L_C a ≠ P s := by
    intro P hP hPinK a s heq
    rcases hLC_mem a with ⟨t, ht, hEq⟩ | ⟨u, hEq⟩
    · have hbox_t : (0, y₀ + (4 * t - 1) * δ) ∈ Icc (-δ) δ ×ˢ Icc (y₀ - δ) (y₀ + δ) :=
        ⟨⟨by linarith, by linarith⟩, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩⟩
      have hinZ : L_C a ∈ Z := by
        rw [hEq]
        refine ⟨interior_subset (hbox_int ⟨_, hbox_t, rfl⟩), ?_⟩
        rw [← he1, e.right_inv (hbox_sub hbox_t)]
      exact hP s (heq ▸ hinZ)
    · exact hγC_avoid u (hPinK ⟨s, heq.symm.trans hEq⟩)
  have hLC_miss_Pneg : ∀ a : OrientationCircle, ∀ s : unitInterval, L_C a ≠ P_neg s := by
    intro a s heq
    rcases hLC_mem a with ⟨t, ht, hEq⟩ | ⟨u, hEq⟩
    · have hbox_t : (0, y₀ + (4 * t - 1) * δ) ∈ Icc (-δ) δ ×ˢ Icc (y₀ - δ) (y₀ + δ) :=
        ⟨⟨by linarith, by linarith⟩, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩⟩
      have hinZ : L_C a ∈ Z := by
        rw [hEq]
        refine ⟨interior_subset (hbox_int ⟨_, hbox_t, rfl⟩), ?_⟩
        rw [← he1, e.right_inv (hbox_sub hbox_t)]
      exact hPneg_sub s (heq ▸ hinZ)
    · exact hγC_avoid u (Or.inl (Or.inl (Or.inr ⟨s, heq.symm.trans hEq⟩)))
  have hLC_miss_horiz : ∀ u ∈ Icc (-δ / 2) (δ / 2), u ≠ 0 →
      ∀ a : OrientationCircle, L_C a ≠ e.symm (u, y₀) := by
    intro u hu hune a heq
    rcases hLC_mem a with ⟨t, ht, hEq⟩ | ⟨s, hEq⟩
    · have hbox_t : (0, y₀ + (4 * t - 1) * δ) ∈ Icc (-δ) δ ×ˢ Icc (y₀ - δ) (y₀ + δ) :=
        ⟨⟨by linarith, by linarith⟩, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩⟩
      have h1 := congrArg e (hEq.symm.trans heq)
      rw [e.right_inv (hbox_sub hbox_t), e.right_inv (hbox_sub (hq_box u hu))] at h1
      exact hune (congrArg Prod.fst h1).symm
    · exact hγC_avoid s (Or.inl (Or.inr ⟨(u, y₀), ⟨hu, rfl⟩, heq.symm.trans hEq⟩))
  -- Step 3: For EVERY `ε ∈ (0, δ/2)`, `deg (L_C - e.symm (±ε, y₀)) = 0`.
  have hdeg_zero_ext : HasOrientationCircleDegree
      (fun a => planeOrientationDirection (L_C a - (2 : ℂ))) 0 := by
    refine cm1_degree_zero_of_re_neg (hLC_cont.sub continuous_const) fun a => ?_
    have h1 : (L_C a).re ≤ ‖L_C a‖ := Complex.re_le_norm (L_C a)
    have h2 := hLC_norm_lt a
    simp only [Complex.sub_re, Complex.re_ofNat]
    linarith
  have hdeg_zero_pos : ∀ ε : ℝ, 0 < ε → ε ≤ δ / 2 →
      HasOrientationCircleDegree (fun a => planeOrientationDirection (L_C a - e.symm (ε, y₀))) 0 := by
    intro ε hε hε_le
    -- First homotope from `2` to `e.symm (δ/2, y₀)` along `P_pos`, then from `δ/2` to `ε` along `horiz_seg`.
    let K1 : ℝ × OrientationCircle → ℂ := fun p =>
      L_C p.2 - P_pos ⟨orientationBlend p.1, orientationBlend_mem p.1⟩
    have hK1_ne : ∀ p, K1 p ≠ 0 := fun p h0 =>
      hLC_miss_P P_pos hPpos_sub (fun _ h => Or.inl (Or.inl (Or.inl h))) p.2 _ (sub_eq_zero.mp h0)
    have hK1_dir : Continuous (fun p => planeOrientationDirection (K1 p)) :=
      continuous_iff_continuousAt.mpr fun p =>
        (planeOrientationDirection_continuousAt (hK1_ne p)).comp
          ((hLC_cont.comp continuous_snd).sub
            (P_pos.continuous.comp (orientationBlend_continuous.comp continuous_fst |>.subtype_mk _))).continuousAt
    have hdeg_1 : HasOrientationCircleDegree (fun a => planeOrientationDirection (K1 (1, a))) 0 := by
      have hEq : (fun a => planeOrientationDirection (K1 (1, a))) =
          fun a => planeOrientationDirection (L_C a - (2 : ℂ)) := by
        funext a; simp [K1, orientationBlend_one]
      rw [hEq]; exact hdeg_zero_ext
    have hdeg_half : HasOrientationCircleDegree
        (fun a => planeOrientationDirection (L_C a - e.symm (δ / 2, y₀))) 0 := by
      have h0 := hdeg_1.family (t := 0) hK1_dir
      have hEq : (fun a => planeOrientationDirection (K1 (0, a))) =
          fun a => planeOrientationDirection (L_C a - e.symm (δ / 2, y₀)) := by
        funext a; simp [K1, orientationBlend_zero]
      rwa [hEq] at h0
    let K2 : ℝ × OrientationCircle → ℂ := fun p =>
      L_C p.2 - e.symm ((1 - orientationBlend p.1) * ε + orientationBlend p.1 * (δ / 2), y₀)
    have hK2_u : ∀ t : ℝ, (1 - orientationBlend t) * ε + orientationBlend t * (δ / 2) ∈
        Icc (-δ / 2) (δ / 2) ∧ (1 - orientationBlend t) * ε + orientationBlend t * (δ / 2) ≠ 0 := by
      intro t
      have h01 := orientationBlend_mem t
      have hb0 := h01.1; have hb1 := h01.2
      have hpos : 0 < (1 - orientationBlend t) * ε + orientationBlend t * (δ / 2) := by
        rcases eq_or_lt_of_le hb0 with h0 | hp
        · rw [← h0]; linarith
        · nlinarith
      exact ⟨⟨by linarith, by nlinarith⟩, hpos.ne'⟩
    have hK2_ne : ∀ p, K2 p ≠ 0 := fun p h0 =>
      hLC_miss_horiz _ (hK2_u p.1).1 (hK2_u p.1).2 p.2 (sub_eq_zero.mp h0)
    have hK2_cont : Continuous K2 := by
      refine (hLC_cont.comp continuous_snd).sub ?_
      refine e.continuousOn_symm.comp_continuous
        (((continuous_const.sub (orientationBlend_continuous.comp continuous_fst)).mul continuous_const).add
          ((orientationBlend_continuous.comp continuous_fst).mul continuous_const) |>.prodMk
          continuous_const) fun p => hbox_sub (hq_box _ (hK2_u p.1).1)
    have hK2_dir : Continuous (fun p => planeOrientationDirection (K2 p)) :=
      continuous_iff_continuousAt.mpr fun p =>
        (planeOrientationDirection_continuousAt (hK2_ne p)).comp hK2_cont.continuousAt
    have hdeg_K2_1 : HasOrientationCircleDegree (fun a => planeOrientationDirection (K2 (1, a))) 0 := by
      have hEq : (fun a => planeOrientationDirection (K2 (1, a))) =
          fun a => planeOrientationDirection (L_C a - e.symm (δ / 2, y₀)) := by
        funext a; simp [K2, orientationBlend_one]
      rw [hEq]; exact hdeg_half
    have hdeg_K2_0 := hdeg_K2_1.family (t := 0) hK2_dir
    have hEq0 : (fun a => planeOrientationDirection (K2 (0, a))) =
        fun a => planeOrientationDirection (L_C a - e.symm (ε, y₀)) := by
      funext a; simp [K2, orientationBlend_zero]
    rwa [hEq0] at hdeg_K2_0
  have hdeg_zero_neg : ∀ ε : ℝ, 0 < ε → ε ≤ δ / 2 →
      HasOrientationCircleDegree (fun a => planeOrientationDirection (L_C a - e.symm (-ε, y₀))) 0 := by
    intro ε hε hε_le
    let K1 : ℝ × OrientationCircle → ℂ := fun p =>
      L_C p.2 - P_neg ⟨orientationBlend p.1, orientationBlend_mem p.1⟩
    have hK1_ne : ∀ p, K1 p ≠ 0 := fun p h0 =>
      hLC_miss_Pneg p.2 _ (sub_eq_zero.mp h0)
    have hK1_dir : Continuous (fun p => planeOrientationDirection (K1 p)) :=
      continuous_iff_continuousAt.mpr fun p =>
        (planeOrientationDirection_continuousAt (hK1_ne p)).comp
          ((hLC_cont.comp continuous_snd).sub
            (P_neg.continuous.comp (orientationBlend_continuous.comp continuous_fst |>.subtype_mk _))).continuousAt
    have hdeg_1 : HasOrientationCircleDegree (fun a => planeOrientationDirection (K1 (1, a))) 0 := by
      have hEq : (fun a => planeOrientationDirection (K1 (1, a))) =
          fun a => planeOrientationDirection (L_C a - (2 : ℂ)) := by
        funext a; simp [K1, orientationBlend_one]
      rw [hEq]; exact hdeg_zero_ext
    have hdeg_half : HasOrientationCircleDegree
        (fun a => planeOrientationDirection (L_C a - e.symm (-δ / 2, y₀))) 0 := by
      have h0 := hdeg_1.family (t := 0) hK1_dir
      have hEq : (fun a => planeOrientationDirection (K1 (0, a))) =
          fun a => planeOrientationDirection (L_C a - e.symm (-δ / 2, y₀)) := by
        funext a; simp [K1, orientationBlend_zero]
      rwa [hEq] at h0
    let K2 : ℝ × OrientationCircle → ℂ := fun p =>
      L_C p.2 - e.symm ((1 - orientationBlend p.1) * (-ε) + orientationBlend p.1 * (-δ / 2), y₀)
    have hK2_u : ∀ t : ℝ, (1 - orientationBlend t) * (-ε) + orientationBlend t * (-δ / 2) ∈
        Icc (-δ / 2) (δ / 2) ∧
        (1 - orientationBlend t) * (-ε) + orientationBlend t * (-δ / 2) ≠ 0 := by
      intro t
      have h01 := orientationBlend_mem t
      have hb0 := h01.1; have hb1 := h01.2
      have hneg : (1 - orientationBlend t) * (-ε) + orientationBlend t * (-δ / 2) < 0 := by
        rcases eq_or_lt_of_le hb0 with h0 | hp
        · rw [← h0]; linarith
        · nlinarith
      exact ⟨⟨by nlinarith, by linarith⟩, hneg.ne⟩
    have hK2_ne : ∀ p, K2 p ≠ 0 := fun p h0 =>
      hLC_miss_horiz _ (hK2_u p.1).1 (hK2_u p.1).2 p.2 (sub_eq_zero.mp h0)
    have hK2_cont : Continuous K2 := by
      refine (hLC_cont.comp continuous_snd).sub ?_
      refine e.continuousOn_symm.comp_continuous
        (((continuous_const.sub (orientationBlend_continuous.comp continuous_fst)).mul continuous_const).add
          ((orientationBlend_continuous.comp continuous_fst).mul continuous_const) |>.prodMk
          continuous_const) fun p => hbox_sub (hq_box _ (hK2_u p.1).1)
    have hK2_dir : Continuous (fun p => planeOrientationDirection (K2 p)) :=
      continuous_iff_continuousAt.mpr fun p =>
        (planeOrientationDirection_continuousAt (hK2_ne p)).comp hK2_cont.continuousAt
    have hdeg_K2_1 : HasOrientationCircleDegree (fun a => planeOrientationDirection (K2 (1, a))) 0 := by
      have hEq : (fun a => planeOrientationDirection (K2 (1, a))) =
          fun a => planeOrientationDirection (L_C a - e.symm (-δ / 2, y₀)) := by
        funext a; simp [K2, orientationBlend_one]
      rw [hEq]; exact hdeg_half
    have hdeg_K2_0 := hdeg_K2_1.family (t := 0) hK2_dir
    have hEq0 : (fun a => planeOrientationDirection (K2 (0, a))) =
        fun a => planeOrientationDirection (L_C a - e.symm (-ε, y₀)) := by
      funext a; simp [K2, orientationBlend_zero]
    rwa [hEq0] at hdeg_K2_0
  -- Step 4: Choose `r₁ > 0` for the linear approximation of `e.symm` at `(0, y₀)`, then tiny `ε > 0`,
  -- and show `h_ε(t) = (L_C t - q_ε⁺) / (L_C t - q_ε⁻)` has degree `+1` vs `0`.
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hl_approx : ∃ r₁ > 0, r₁ ≤ δ / 2 ∧
      ∀ p : ℝ × ℝ, ‖p‖ ≤ r₁ →
        ‖e.symm (p.1, y₀ + p.2) - x - cm1ConformalInvCLM g p‖ ≤
          (1 / (200 * ‖g‖)) * ‖p‖ := by
    have hlo := (heinv.isLittleO.bound (show (0 : ℝ) < 1 / (200 * ‖g‖) by positivity))
    obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp hlo
    refine ⟨min (r₀ / 2) (δ / 2), lt_min (half_pos hr₀_pos) (half_pos hδ), min_le_right _ _, ?_⟩
    intro p hp
    have hp_lt : dist (p.1, y₀ + p.2) (e x) < r₀ := by
      rw [hex_eq, dist_eq_norm]
      have hsub : (p.1, y₀ + p.2) - (0, y₀) = p := by ext <;> simp
      rw [hsub]
      exact hp.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₀_pos))
    have h1 := hr₀ hp_lt
    have hsub : (p.1, y₀ + p.2) - e x = p := by rw [hex_eq]; ext <;> simp
    rw [hsub, e.left_inv hxe] at h1
    exact h1
  obtain ⟨r₁, hr₁_pos, hr₁_le, hr₁_approx⟩ := hl_approx
  -- Positive distance `r_out > 0` from `x` to the outer portion of `L_C` (outside `t ∈ [1/4 - r₁/(4δ), 1/4 + r₁/(4δ)]`).
  let I_out : Set ℝ := Icc 0 (1 / 4 - r₁ / (4 * δ)) ∪ Icc (1 / 4 + r₁ / (4 * δ)) 1
  have hIout_comp : IsCompact I_out := isCompact_Icc.union isCompact_Icc
  have hIout_sub : I_out ⊆ Icc (0 : ℝ) 1 := by
    intro t ht
    have hr4 : 0 < r₁ / (4 * δ) := by positivity
    rcases ht with h | h
    · exact ⟨h.1, h.2.trans (by linarith)⟩
    · exact ⟨(by linarith : (0 : ℝ) ≤ 1 / 4 + r₁ / (4 * δ)).trans h.1, h.2⟩
  have hx_not_Iout : ∀ t ∈ I_out, L0 t ≠ x := by
    intro t ht heq
    by_cases hle : t ≤ 1 / 2
    · rw [hL0_left t ⟨(hIout_sub ht).1, hle⟩] at heq
      have hbox_t : (0, y₀ + (4 * t - 1) * δ) ∈ Icc (-δ) δ ×ˢ Icc (y₀ - δ) (y₀ + δ) :=
        ⟨⟨by linarith, by linarith⟩, ⟨by nlinarith [(hIout_sub ht).1], by nlinarith⟩⟩
      have h1 := congrArg e heq
      rw [e.right_inv (hbox_sub hbox_t), hex_eq] at h1
      have h2 : (4 * t - 1) * δ = 0 := by linarith [congrArg Prod.snd h1]
      have ht4 : t = 1 / 4 := by
        have := (mul_eq_zero.mp h2).resolve_right hδ.ne'; linarith
      have hr4 : 0 < r₁ / (4 * δ) := by positivity
      rcases ht with h | h <;> linarith [h.1, h.2]
    · push Not at hle
      rw [hL0_right t ⟨hle.le, (hIout_sub ht).2⟩] at heq
      exact hγC_avoid _ (Or.inl (Or.inr ⟨(0, y₀), ⟨⟨by linarith, by linarith⟩, rfl⟩,
        by rw [← hex_eq, e.left_inv hxe, heq]⟩))
  have h0_in_Iout : (0 : ℝ) ∈ I_out := by
    left; refine ⟨le_rfl, ?_⟩
    have h1 : r₁ / (4 * δ) ≤ 1 / 8 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hdist_cont : ContinuousOn (fun t : ℝ => dist (L0 t) x) I_out :=
    continuous_dist.comp_continuousOn ((hL0_cont.mono hIout_sub).prodMk continuousOn_const)
  obtain ⟨t_min, ht_min, hmin_out⟩ := hIout_comp.exists_isMinOn ⟨0, h0_in_Iout⟩ hdist_cont
  let r_out : ℝ := dist (L0 t_min) x
  have hr_out_pos : 0 < r_out := dist_pos.mpr (hx_not_Iout t_min ht_min)
  -- Pick `ε > 0` small enough for both `r₁ / 10` and `r_out`.
  have hcont_at_x : ContinuousAt (fun u : ℝ => e.symm (u, y₀)) 0 := by
    have h1 : ContinuousAt (fun u : ℝ => (u, y₀)) 0 := continuousAt_id.prodMk continuousAt_const
    have h2 : ContinuousAt e.symm (0, y₀) := e.symm.continuousAt (hex_eq ▸ e.map_source hxe)
    exact h2.comp (f := fun u : ℝ => (u, y₀)) h1
  have hclose_x : ∀ᶠ u in 𝓝 (0 : ℝ), dist (e.symm (u, y₀)) x < r_out / 5 := by
    have h0 : e.symm (0, y₀) = x := by rw [← hex_eq, e.left_inv hxe]
    have hmem : {z : ℂ | dist z x < r_out / 5} ∈ 𝓝 (e.symm (0, y₀)) := by
      rw [h0]; exact Metric.ball_mem_nhds x (by positivity)
    exact hcont_at_x.eventually hmem
  obtain ⟨ε_c, hε_c_pos, hε_c⟩ := Metric.eventually_nhds_iff.mp hclose_x
  let ε : ℝ := min (r₁ / 10) (ε_c / 2)
  have hε_pos : 0 < ε := lt_min (by positivity) (half_pos hε_c_pos)
  have hε_le_r1 : ε ≤ r₁ / 10 := min_le_left _ _
  have hε_le_half : ε ≤ δ / 2 := hε_le_r1.trans (by linarith)
  have hq_dist_pos : dist (e.symm (ε, y₀)) x < r_out / 5 :=
    hε_c (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact (min_le_right _ _).trans_lt (half_lt_self hε_c_pos))
  have hq_dist_neg : dist (e.symm (-ε, y₀)) x < r_out / 5 :=
    hε_c (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hε_pos]; exact (min_le_right _ _).trans_lt (half_lt_self hε_c_pos))
  -- Define `q_pos := e.symm (ε, y₀)`, `q_neg := e.symm (-ε, y₀)`, and `h_loop : OrientationCircle → ℂ`.
  let q_pos : ℂ := e.symm (ε, y₀)
  let q_neg : ℂ := e.symm (-ε, y₀)
  let h_loop : OrientationCircle → ℂ := fun a => (L_C a - q_pos) / (L_C a - q_neg)
  have hdeg_h_zero : HasOrientationCircleDegree (fun a => planeOrientationDirection (h_loop a)) 0 := by
    have h1 := cm1_direction_div_degree
      (fun a => sub_ne_zero.mpr (hLC_miss_horiz ε ⟨by linarith, hε_le_half⟩ hε_pos.ne' a))
      (fun a => sub_ne_zero.mpr (hLC_miss_horiz (-ε) ⟨by linarith, by linarith⟩ (neg_ne_zero.mpr hε_pos.ne') a))
      (hdeg_zero_pos ε hε_pos hε_le_half) (hdeg_zero_neg ε hε_pos hε_le_half)
    simpa only [sub_self] using h1
  -- Show `h_loop` has degree `+1` via `cm1_slit_halfplane_loop_degree_pos_one`!
  let γ_h : ℝ → ℂ := fun t => h_loop (t : OrientationCircle)
  have hγh_cont : Continuous γ_h :=
    ((hLC_cont.sub continuous_const).div (hLC_cont.sub continuous_const)
      (fun a => sub_ne_zero.mpr (hLC_miss_horiz (-ε) ⟨by linarith, by linarith⟩ (neg_ne_zero.mpr hε_pos.ne') a))).comp
      QuotientAddGroup.continuous_mk
  have hγh_per : ∀ t : ℝ, γ_h (t + 1) = γ_h t := fun t => by
    dsimp only [γ_h]; rw [AddCircle.coe_add_period]
  let t₀ : ℝ := 1 / 4 - ε / (8 * δ)
  let t₁ : ℝ := 1 / 4 + ε / (8 * δ)
  have ht01 : t₀ < t₁ := by
    dsimp [t₀, t₁]
    have hpos : 0 < ε / (8 * δ) := by positivity
    linarith
  have ht10 : t₁ < t₀ + 1 := by
    dsimp [t₀, t₁]
    have : ε / (8 * δ) ≤ 1 / 16 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  -- Key approximation for `t ∈ [1/4 - r₁/(4δ), 1/4 + r₁/(4δ)]`: `‖γ_h t - M(s, ε)‖ < 1/10` where `s = (4t - 1) δ`.
  have hnear_M : ∀ t ∈ Icc (1 / 4 - r₁ / (4 * δ)) (1 / 4 + r₁ / (4 * δ)),
      let s : ℝ := (4 * t - 1) * δ
      let M : ℂ := (-(ε : ℂ) - (s : ℂ) * I) / ((ε : ℂ) - (s : ℂ) * I)
      ‖γ_h t - M‖ < 1 / 10 := by
    intro t ht s M
    have ht_01 : t ∈ Icc (0 : ℝ) 1 := by
      have : r₁ / (4 * δ) ≤ 1 / 8 := by rw [div_le_iff₀ (by positivity)]; linarith
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht_half : t ≤ 1 / 2 := by
      have : r₁ / (4 * δ) ≤ 1 / 8 := by rw [div_le_iff₀ (by positivity)]; linarith
      linarith [ht.2]
    have hγ_eq : γ_h t = (e.symm (0, y₀ + s) - q_pos) / (e.symm (0, y₀ + s) - q_neg) := by
      dsimp only [γ_h, h_loop]
      rw [hLC_eq t ht_01, hL0_left t ⟨ht_01.1, ht_half⟩]
    have hs_abs : |s| ≤ r₁ := by
      dsimp only [s]
      have h1 : -(r₁ / (4 * δ)) ≤ t - 1 / 4 := by linarith [ht.1]
      have h2 : t - 1 / 4 ≤ r₁ / (4 * δ) := by linarith [ht.2]
      rw [abs_le]
      have hmul1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * δ)).mp h2
      have hmul2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * δ)).mp (by linarith : -(t - 1 / 4) ≤ r₁ / (4 * δ))
      exact ⟨by linarith, by linarith⟩
    rw [hγ_eq]
    exact cm1_mobius_near_approx hg hε_pos (by linarith) hs_abs hr₁_approx
  -- Check the 4 hypotheses of `cm1_slit_halfplane_loop_degree_pos_one`.
  have ht_in_near : ∀ t ∈ Icc t₀ t₁, t ∈ Icc (1 / 4 - r₁ / (4 * δ)) (1 / 4 + r₁ / (4 * δ)) := by
    intro t ht
    have h1 : ε / (8 * δ) ≤ r₁ / (4 * δ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    exact ⟨by dsimp [t₀] at ht; linarith [ht.1], by dsimp [t₁] at ht; linarith [ht.2]⟩
  have hleft : ∀ t ∈ Icc t₀ t₁, (γ_h t).re ≤ 0 ∧ γ_h t ≠ 0 := by
    intro t ht
    have hM := hnear_M t (ht_in_near t ht)
    have hs_le : |(4 * t - 1) * δ| ≤ ε / 2 := by
      rw [abs_le]
      have h1 : t₀ ≤ t := ht.1; have h2 : t ≤ t₁ := ht.2
      dsimp only [t₀, t₁] at h1 h2
      have hmul1 : (t - 1 / 4) * (8 * δ) ≤ ε := (le_div_iff₀ (by positivity)).mp (by linarith only [h2])
      have hmul2 : -(t - 1 / 4) * (8 * δ) ≤ ε := (le_div_iff₀ (by positivity)).mp (by linarith only [h1])
      exact ⟨by linarith only [hmul2], by linarith only [hmul1]⟩
    exact (cm1_mobius_approx_signs hε_pos hM).1 hs_le
  have hup : 0 < (γ_h t₀).im :=
    (cm1_mobius_approx_signs hε_pos (hnear_M t₀ (ht_in_near t₀ ⟨le_rfl, ht01.le⟩))).2.1
      (by dsimp only [t₀]; field_simp [hδ.ne']; ring)
  have hdown : (γ_h t₁).im < 0 :=
    (cm1_mobius_approx_signs hε_pos (hnear_M t₁ (ht_in_near t₁ ⟨ht01.le, le_rfl⟩))).2.2.1
      (by dsimp only [t₁]; field_simp [hδ.ne']; ring)
  have hslit : ∀ t ∈ Icc t₁ (t₀ + 1), γ_h t ∈ Complex.slitPlane := by
    intro t ht
    let u : ℝ := if t ≤ 1 then t else t - 1
    have hu_eq : γ_h t = γ_h u := by
      dsimp only [u]; split_ifs with h1
      · rfl
      · have ht1 : t = (t - 1) + 1 := by ring
        conv_lhs => rw [ht1]
        exact hγh_per (t - 1)
    rw [hu_eq]
    have hu_01 : u ∈ Icc (0 : ℝ) 1 := by
      dsimp only [u]; split_ifs with h1
      · have hpos : 0 < ε / (8 * δ) := by positivity
        have ht1 : t₁ ≤ t := ht.1; dsimp only [t₁] at ht1
        exact ⟨by linarith only [hpos, ht1], h1⟩
      · push Not at h1
        have hpos : 0 < ε / (8 * δ) := by positivity
        have ht2 : t ≤ t₀ + 1 := ht.2; dsimp only [t₀] at ht2
        exact ⟨by linarith only [h1], by linarith only [hpos, ht2]⟩
    have hu_outside : u ≤ t₀ ∨ t₁ ≤ u := by
      dsimp only [u]; split_ifs with h1
      · right; exact ht.1
      · left; linarith only [ht.2]
    by_cases hnear : u ∈ Icc (1 / 4 - r₁ / (4 * δ)) (1 / 4 + r₁ / (4 * δ))
    · have hs_ge : ε / 2 ≤ |(4 * u - 1) * δ| := by
        rcases hu_outside with hle | hge
        · dsimp only [t₀] at hle
          have h1 : ε ≤ -(u - 1 / 4) * (8 * δ) :=
            (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * δ)).mp (by linarith only [hle])
          rw [abs_of_nonpos (by linarith only [h1, hε_pos])]
          linarith only [h1]
        · dsimp only [t₁] at hge
          have h1 : ε ≤ (u - 1 / 4) * (8 * δ) :=
            (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * δ)).mp (by linarith only [hge])
          rw [abs_of_nonneg (by linarith only [h1, hε_pos])]
          linarith only [h1]
      exact (cm1_mobius_approx_signs hε_pos (hnear_M u hnear)).2.2.2 hs_ge
    · -- Outer region: `u ∈ I_out`, so `dist (L0 u) x ≥ r_out`, hence `‖γ_h u - 1‖ < 1/2`.
      have hu_Iout : u ∈ I_out := by
        by_cases h1 : u ≤ 1 / 4 - r₁ / (4 * δ)
        · exact Or.inl ⟨hu_01.1, h1⟩
        · push Not at h1
          have h2 : 1 / 4 + r₁ / (4 * δ) ≤ u := by
            by_contra hlt; push Not at hlt; exact hnear ⟨h1.le, hlt.le⟩
          exact Or.inr ⟨h2, hu_01.2⟩
      have hdist_u : r_out ≤ dist (L0 u) x := isMinOn_iff.mp hmin_out u hu_Iout
      have hγ_u_eq : γ_h u = (L0 u - q_pos) / (L0 u - q_neg) := by
        dsimp only [γ_h, h_loop]; rw [hLC_eq u hu_01]
      have hden_ge : 4 * r_out / 5 < ‖L0 u - q_neg‖ := by
        have htri := dist_triangle (L0 u) q_neg x
        rw [dist_eq_norm (L0 u) q_neg] at htri
        linarith only [htri, hdist_u, hq_dist_neg]
      have hnum_lt : ‖q_neg - q_pos‖ < 2 * r_out / 5 := by
        have htri := dist_triangle q_neg x q_pos
        rw [dist_comm x q_pos, dist_eq_norm] at htri
        linarith only [htri, hq_dist_neg, hq_dist_pos]
      have hsub1 : γ_h u - 1 = (q_neg - q_pos) / (L0 u - q_neg) := by
        rw [hγ_u_eq]
        have hne : L0 u - q_neg ≠ 0 := norm_pos_iff.mp (by linarith only [hden_ge, hr_out_pos])
        field_simp [hne]; ring
      have hnorm_lt : ‖γ_h u - 1‖ < 1 / 2 := by
        rw [hsub1, norm_div, div_lt_iff₀ (by linarith only [hden_ge, hr_out_pos])]
        linarith only [hnum_lt, hden_ge]
      rw [Complex.mem_slitPlane_iff]
      left
      have hre_diff : |(γ_h u).re - 1| < 1 / 2 := by
        have := Complex.abs_re_le_norm (γ_h u - 1)
        simpa using this.trans_lt hnorm_lt
      linarith only [(abs_lt.mp hre_diff).1]
  have hdeg_h_one : HasOrientationCircleDegree (fun a => planeOrientationDirection (h_loop a)) 1 :=
    cm1_slit_halfplane_loop_degree_pos_one hγh_cont hγh_per ht01 ht10 hleft hslit hup hdown
      h_loop (fun _ => rfl)
  exact zero_ne_one (hdeg_h_zero.unique hdeg_h_one)


end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_harmonic_branches_disjoint
