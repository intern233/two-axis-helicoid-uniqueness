import TwoAxisHelicoid.OtherHalfThm14Setup

/-!
# Half-Space CM IV Theorem 1.4 — Explicit South-Cap Exit Lemma

Given an embedded minimal disk `S_D ⊂ B_{R_D}(0)` (`closure S_D ≃ₜ closedBall 0 1`,
`frontier S_D ⊂ ∂B_{R_D}(0)`) containing an `(N + 1)`-turn multivalued graph `u` over
`[r_in, r_out] × [φ_a, φ_b + 2π]` with `|u| ≤ M_u < R_D / 4`, radial Lipschitz constant `≤ 1 / 100`,
and strictly decreasing turns `u(ρ, φ + 2π) < u(ρ, φ)`, defines the explicit open southern cap
`D_south ⊂ ∂B_{R_D}(0)` below the bottom turn `γ_bot = P_u([φ_cut, φ_cut + 2π])`
(`φ_cut = φ_b - π / 4`) and proves that tracing `frontier S_D` from `P_u(φ_cut + 2π + π/8) ∈ D_south`
must first exit `D_south` through the open meridian segment `J_bot° ⊂ otherHalfBandSpace` at azimuth
`φ_cut`, staying inside `{x₃ ≤ M_u}` along the entire exit arc.

Zero Jordan Curve Theorem needed, zero `TraceData`, pure standard axioms.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Topology ContDiff RealInnerProductSpace Manifold

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Continuous angle lift on a compact interval -/

private lemma continuous_circle_lift_exists {A B : ℝ} (hAB : A < B)
    {γ : ℝ → ℂ} (hcont : ContinuousOn γ (Icc A B)) (hunit : ∀ x ∈ Icc A B, ‖γ x‖ = 1) :
    ∃ ϑ : ℝ → ℝ, ContinuousOn ϑ (Icc A B) ∧
      ∀ x ∈ Icc A B, circleMap (0 : ℂ) 1 (2 * Real.pi * ϑ x) = γ x := by
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc 1 zero_lt_one
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((B - A) / δ)
  have hN_pos : 0 < N := by
    by_contra h0; push Not at h0
    have hN0 : N = 0 := Nat.eq_zero_of_le_zero h0
    rw [hN0, Nat.cast_zero] at hN_gt
    exact not_lt_of_ge (div_nonneg (sub_nonneg.mpr hAB.le) hδ_pos.le) hN_gt
  let h : ℝ := (B - A) / (N : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hAB) (by exact_mod_cast hN_pos)
  have hh_lt : h < δ := by
    dsimp [h]; rw [div_lt_iff₀ (by exact_mod_cast hN_pos : (0 : ℝ) < N)]
    exact (div_lt_iff₀ hδ_pos).mp hN_gt |>.trans_eq (mul_comm _ _)
  let pt : ℕ → ℝ := fun k => A + (k : ℝ) * h
  have hpt_le : ∀ k ≤ N, pt k ∈ Icc A B := fun k hk => by
    have hk' : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    refine ⟨by dsimp [pt]; nlinarith [hk0, hh_pos], ?_⟩
    dsimp [pt, h]
    have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN_pos.ne'
    have h1 : (k : ℝ) * ((B - A) / (N : ℝ)) ≤ (N : ℝ) * ((B - A) / (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hk' (div_nonneg (sub_nonneg.mpr hAB.le) (Nat.cast_nonneg N))
    rw [mul_div_cancel₀ _ hNne] at h1
    linarith
  have hpt_N : pt N = B := by
    dsimp [pt, h]
    have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN_pos.ne'
    rw [mul_div_cancel₀ _ hNne]; ring
  have hstep_slit : ∀ u v : ℂ, ‖u‖ = 1 → ‖v‖ = 1 → ‖v - u‖ < 1 → v / u ∈ slitPlane := by
    intro u v hu hv hlt
    rw [Complex.mem_slitPlane_iff]; left
    have hnorm : ‖v / u - 1‖ < 1 := by
      have hu0 : u ≠ 0 := fun h0 => by rw [h0, norm_zero] at hu; norm_num at hu
      rw [show v / u - 1 = (v - u) / u by field_simp [hu0], norm_div, hu, div_one]; exact hlt
    have hre := (abs_lt.mp ((Complex.abs_re_le_norm (v / u - 1)).trans_lt hnorm)).1
    simp only [sub_re, one_re] at hre; linarith
  have hstep_exp : ∀ u v : ℂ, ‖u‖ = 1 → ‖v‖ = 1 →
      u * Complex.exp ((Complex.arg (v / u) : ℂ) * I) = v := by
    intro u v hu hv
    have hu0 : u ≠ 0 := fun h0 => by rw [h0, norm_zero] at hu; norm_num at hu
    have hnd : ‖v / u‖ = 1 := by rw [norm_div, hv, hu, div_one]
    have hpol := Complex.norm_mul_exp_arg_mul_I (v / u)
    rw [hnd, Complex.ofReal_one, one_mul] at hpol
    rw [hpol, mul_div_cancel₀ _ hu0]
  let inc : ℂ → ℂ → ℝ := fun u v => Complex.arg (v / u) / (2 * Real.pi)
  have hinc_self : ∀ u : ℂ, ‖u‖ = 1 → inc u u = 0 := fun u hu => by
    have hu0 : u ≠ 0 := fun h0 => by rw [h0, norm_zero] at hu; norm_num at hu
    simp [inc, div_self hu0]
  let base : ℕ → ℝ := fun k =>
    Nat.rec (Complex.arg (γ A) / (2 * Real.pi))
      (fun j acc => acc + inc (γ (pt j)) (γ (pt (j + 1)))) k
  have hbase_exp : ∀ k ≤ N, circleMap (0 : ℂ) 1 (2 * Real.pi * base k) = γ (pt k) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hb0 : base 0 = Complex.arg (γ A) / (2 * Real.pi) := rfl
      rw [hb0]
      simp only [pt, Nat.cast_zero, zero_mul, add_zero, circleMap, zero_add,
        Complex.ofReal_one, one_mul]
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hmul : 2 * Real.pi * (Complex.arg (γ A) / (2 * Real.pi)) = Complex.arg (γ A) :=
        mul_div_cancel₀ _ h2pi
      rw [hmul]
      have hpol := Complex.norm_mul_exp_arg_mul_I (γ A)
      rw [hunit A ⟨le_rfl, hAB.le⟩, Complex.ofReal_one, one_mul] at hpol
      exact hpol
    | succ j ih =>
      intro hj
      have hjN : j ≤ N := by omega
      have hprev := ih hjN
      simp only [circleMap, zero_add, Complex.ofReal_one, one_mul] at hprev ⊢
      have hbase_eq : base (j + 1) = base j + inc (γ (pt j)) (γ (pt (j + 1))) := rfl
      rw [hbase_eq, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add, hprev]
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hmul : 2 * Real.pi * inc (γ (pt j)) (γ (pt (j + 1))) =
          Complex.arg (γ (pt (j + 1)) / γ (pt j)) := mul_div_cancel₀ _ h2pi
      rw [hmul]
      exact hstep_exp _ _ (hunit _ (hpt_le j hjN)) (hunit _ (hpt_le (j + 1) hj))
  -- Build `ϑ` piece by piece on `[A, pt k]` by induction on `k ≤ N`!
  have hbuild : ∀ k ≤ N, ∃ ϑ : ℝ → ℝ, ContinuousOn ϑ (Icc A (pt k)) ∧
      ϑ (pt k) = base k ∧
      ∀ x ∈ Icc A (pt k), circleMap (0 : ℂ) 1 (2 * Real.pi * ϑ x) = γ x := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => base 0, continuousOn_const, rfl, fun x hx => ?_⟩
      have hxA : x = A := le_antisymm (by simpa [pt] using hx.2) hx.1
      subst hxA
      simpa [pt] using hbase_exp 0 (Nat.zero_le N)
    | succ j ih =>
      intro hj
      have hjN : j ≤ N := by omega
      obtain ⟨ϑ_j, hϑj_cont, hϑj_end, hϑj_exp⟩ := ih hjN
      let ϑ_seg : ℝ → ℝ := fun x => base j + inc (γ (pt j)) (γ x)
      let ϑ_new : ℝ → ℝ := fun x => if x ≤ pt j then ϑ_j x else ϑ_seg x
      have hseg_sub : Icc (pt j) (pt (j + 1)) ⊆ Icc A B := fun x hx =>
        ⟨(hpt_le j hjN).1.trans hx.1, hx.2.trans (hpt_le (j + 1) hj).2⟩
      have hseg_close : ∀ x ∈ Icc (pt j) (pt (j + 1)), ‖γ x - γ (pt j)‖ < 1 := by
        intro x hx
        have hdist : dist x (pt j) < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
          have hstep : pt (j + 1) - pt j = h := by dsimp [pt]; push_cast; ring
          linarith [hx.2, hstep, hh_lt]
        simpa [dist_eq_norm] using hδ x (hseg_sub hx) (pt j) (hpt_le j hjN) hdist
      have hseg_cont : ContinuousOn ϑ_seg (Icc (pt j) (pt (j + 1))) := by
        intro x hx
        have hdiv_cont : ContinuousWithinAt (fun t => γ t / γ (pt j)) (Icc (pt j) (pt (j + 1))) x :=
          (hcont.mono hseg_sub x hx).div_const _
        have hslit : γ x / γ (pt j) ∈ slitPlane :=
          hstep_slit _ _ (hunit _ (hpt_le j hjN)) (hunit _ (hseg_sub hx)) (hseg_close x hx)
        have harg : ContinuousWithinAt (fun t => Complex.arg (γ t / γ (pt j))) (Icc (pt j) (pt (j + 1))) x :=
          ContinuousAt.comp_continuousWithinAt (f := fun t => γ t / γ (pt j))
            (Complex.continuousAt_arg hslit) hdiv_cont
        exact continuousWithinAt_const.add (harg.div_const _)
      have hseg_left : ϑ_seg (pt j) = base j := by
        dsimp [ϑ_seg]; rw [hinc_self _ (hunit _ (hpt_le j hjN)), add_zero]
      have hseg_right : ϑ_seg (pt (j + 1)) = base (j + 1) := rfl
      have hpt_lt : pt j < pt (j + 1) := by dsimp [pt]; push_cast; linarith
      have hunion : Icc A (pt (j + 1)) = Icc A (pt j) ∪ Icc (pt j) (pt (j + 1)) :=
        (Icc_union_Icc_eq_Icc (hpt_le j hjN).1 hpt_lt.le).symm
      have hcont_left : ContinuousOn ϑ_new (Icc A (pt j)) :=
        hϑj_cont.congr fun x hx => by simp [ϑ_new, hx.2]
      have hcont_right : ContinuousOn ϑ_new (Icc (pt j) (pt (j + 1))) :=
        hseg_cont.congr fun x hx => by
          dsimp [ϑ_new]
          split_ifs with hle
          · have hxeq : x = pt j := le_antisymm hle hx.1
            rw [hxeq, hϑj_end, hseg_left]
          · rfl
      refine ⟨ϑ_new, ?_, ?_, ?_⟩
      · rw [hunion]
        exact hcont_left.union_of_isClosed hcont_right isClosed_Icc isClosed_Icc
      · dsimp [ϑ_new]; rw [ite_eq_right (not_le_of_gt hpt_lt)]
      · intro x hx
        by_cases hle : x ≤ pt j
        · simp only [ϑ_new, hle, ↓reduceIte]
          exact hϑj_exp x ⟨hx.1, hle⟩
        · simp only [ϑ_new, hle, ↓reduceIte]
          push Not at hle
          have hxseg : x ∈ Icc (pt j) (pt (j + 1)) := ⟨hle.le, hx.2⟩
          simp only [ϑ_seg, circleMap, zero_add, Complex.ofReal_one, one_mul]
          rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
          have hbase_j := hbase_exp j hjN
          simp only [circleMap, zero_add, Complex.ofReal_one, one_mul] at hbase_j
          rw [hbase_j]
          have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
          have hmul : 2 * Real.pi * inc (γ (pt j)) (γ x) = Complex.arg (γ x / γ (pt j)) :=
            mul_div_cancel₀ _ h2pi
          rw [hmul]
          exact hstep_exp _ _ (hunit _ (hpt_le j hjN)) (hunit _ (hseg_sub hxseg))
  obtain ⟨ϑ, hϑc, -, hϑe⟩ := hbuild N le_rfl
  rw [hpt_N] at hϑc hϑe
  exact ⟨ϑ, hϑc, hϑe⟩

/-! ### 2. Unique sphere intersection radius `ρ_u` and `199/200` contraction lemma -/

private lemma southCap_radius_contraction {R_D M_u ρ₁ ρ₂ z₁ z₂ : ℝ}
    (hR_pos : 0 < R_D) (hMu_lt : M_u < R_D / 4)
    (hρ₁ : R_D / 2 < ρ₁) (hρ₂ : R_D / 2 < ρ₂)
    (hz₁ : |z₁| ≤ M_u) (hz₂ : |z₂| ≤ M_u)
    (hsp₁ : ρ₁ ^ 2 + z₁ ^ 2 = R_D ^ 2) (hsp₂ : ρ₂ ^ 2 + z₂ ^ 2 = R_D ^ 2) :
    |ρ₂ - ρ₁| ≤ (1 / 2 : ℝ) * |z₂ - z₁| := by
  have hsum_pos : R_D < ρ₁ + ρ₂ := by linarith
  have hdiff_eq : (ρ₂ - ρ₁) * (ρ₁ + ρ₂) = -(z₂ - z₁) * (z₁ + z₂) := by nlinarith
  have habs_eq : |ρ₂ - ρ₁| * (ρ₁ + ρ₂) = |z₂ - z₁| * |z₁ + z₂| := by
    have h1 := congrArg abs hdiff_eq
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < ρ₁ + ρ₂)] at h1
    exact h1
  have hz_sum : |z₁ + z₂| ≤ R_D / 2 := by
    have := abs_add_le z₁ z₂; linarith
  have hle : |ρ₂ - ρ₁| * R_D ≤ ((1 / 2 : ℝ) * |z₂ - z₁|) * R_D := by
    have h1 : |ρ₂ - ρ₁| * R_D ≤ |ρ₂ - ρ₁| * (ρ₁ + ρ₂) :=
      mul_le_mul_of_nonneg_left hsum_pos.le (abs_nonneg _)
    have h2 : |z₂ - z₁| * |z₁ + z₂| ≤ |z₂ - z₁| * (R_D / 2) :=
      mul_le_mul_of_nonneg_left hz_sum (abs_nonneg _)
    linarith
  exact le_of_mul_le_mul_right hle hR_pos

private lemma southCap_turn_drop_iter {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ}
    (hu_decr : ∀ ρ ∈ Icc r_in r_out, ∀ φ ∈ Icc φ_a φ_b, u (ρ, φ + 2 * Real.pi) < u (ρ, φ))
    {ρ : ℝ} (hρ : ρ ∈ Icc r_in r_out) {φ₁ : ℝ} (hφ₁_lo : φ_a ≤ φ₁)
    {k : ℕ} (hk : 1 ≤ k) (hφ₂_hi : φ₁ + (k : ℝ) * (2 * Real.pi) ≤ φ_b + 2 * Real.pi) :
    u (ρ, φ₁ + (k : ℝ) * (2 * Real.pi)) < u (ρ, φ₁) := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [zero_add, Nat.cast_one, one_mul] at hφ₂_hi ⊢
      exact hu_decr ρ hρ φ₁ ⟨hφ₁_lo, by linarith⟩
    · have hm_hi : φ₁ + (m : ℝ) * (2 * Real.pi) ≤ φ_b := by
        push_cast at hφ₂_hi; linarith
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have h1 : u (ρ, φ₁ + (m : ℝ) * (2 * Real.pi) + 2 * Real.pi) <
          u (ρ, φ₁ + (m : ℝ) * (2 * Real.pi)) :=
        hu_decr ρ hρ _ ⟨by nlinarith [hm0, Real.pi_pos, hφ₁_lo], hm_hi⟩
      have h2 := ih hm (by linarith [Real.pi_pos])
      have heq : φ₁ + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          φ₁ + (m : ℝ) * (2 * Real.pi) + 2 * Real.pi := by push_cast; ring
      rw [heq]; exact h1.trans h2

/-! ### 2b. Branch-cut argument estimate near the negative real axis -/

private lemma southCap_arg_near_neg_real {w : ℂ} {δθ : ℝ}
    (hδθ_pos : 0 < δθ) (hδθ_lt : δθ < Real.pi / 2)
    (hw_re : w.re < 0) (hw_im : |w.im| < (-w.re) * Real.tan δθ) :
    Real.pi - δθ < Complex.arg w ∨ Complex.arg w < -Real.pi + δθ := by
  have hw0 : w ≠ 0 := fun h0 => by rw [h0, zero_re] at hw_re; linarith
  have hcos_neg : Real.cos (Complex.arg w) < 0 := by
    rw [Complex.cos_arg hw0]
    exact div_neg_of_neg_of_pos hw_re (norm_pos_iff.mpr hw0)
  have htan_lt : |Real.sin (Complex.arg w) / Real.cos (Complex.arg w)| < Real.tan δθ := by
    rw [Complex.sin_arg, Complex.cos_arg hw0, div_div_div_cancel_right₀ (norm_ne_zero_iff.mpr hw0),
      abs_div, abs_of_neg hw_re, div_lt_iff₀ (neg_pos.mpr hw_re)]
    linarith [hw_im]
  by_cases him_nn : 0 ≤ w.im
  · left
    have harg_nn : 0 ≤ Complex.arg w := Complex.arg_nonneg_iff.mpr him_nn
    by_contra hle; push Not at hle
    have hpi2 : Real.pi / 2 < Complex.arg w := by
      by_contra h2; push Not at h2
      linarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h2⟩]
    have hle_tan : Real.tan δθ ≤ Real.tan (Real.pi - Complex.arg w) :=
      Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [Real.pi_pos], hδθ_lt⟩
        ⟨by linarith [Real.pi_pos, Complex.arg_le_pi w], by linarith⟩
        (by linarith)
    have htan_abs : Real.tan (Real.pi - Complex.arg w) =
        |Real.sin (Complex.arg w) / Real.cos (Complex.arg w)| := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_pi_sub, Real.cos_pi_sub, abs_div,
        abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨harg_nn, Complex.arg_le_pi w⟩),
        abs_of_neg hcos_neg, div_neg]
    linarith
  · right
    push Not at him_nn
    have harg_neg : Complex.arg w < 0 := Complex.arg_neg_iff.mpr him_nn
    by_contra hge; push Not at hge
    have hpi2 : Complex.arg w < -(Real.pi / 2) := by
      by_contra h2; push Not at h2
      linarith [Real.cos_nonneg_of_mem_Icc ⟨h2, by linarith [Real.pi_pos]⟩]
    have hle_tan : Real.tan δθ ≤ Real.tan (Complex.arg w + Real.pi) :=
      Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [Real.pi_pos], hδθ_lt⟩
        ⟨by linarith [Real.pi_pos, Complex.neg_pi_lt_arg w], by linarith⟩
        (by linarith)
    have hsin_neg : Real.sin (Complex.arg w) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le harg_neg.le (Complex.neg_pi_lt_arg w).le
    have htan_abs : Real.tan (Complex.arg w + Real.pi) =
        |Real.sin (Complex.arg w) / Real.cos (Complex.arg w)| := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_add_pi, Real.cos_add_pi, abs_div,
        abs_of_nonpos hsin_neg, abs_of_neg hcos_neg]
    linarith

/-! ### 3. Main Explicit South-Cap Exit Theorem -/

set_option maxHeartbeats 800000 in
/-- **Explicit South-Cap First-Exit Arc on `frontier S_D`**:
Constructs a continuous arc `τ : [0, 1] → sphere 0 1 ⊆ closedBall 0 1` in the disk boundary
starting at `P_u(φ_b + 15π/8)` (just below the bottom turn `γ_bot = P_u([φ_b - π/4, φ_b + 7π/4])`)
and ending at an interior point of the open vertical meridian `J_bot° ⊂ otherHalfBandSpace` at
azimuth `φ_b - π/4`, such that EVERY point `(Db (τ t)).1` on the arc satisfies `Y · 2 ≤ M_u`. -/
theorem halfSpace_southCap_exit_arc
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    {S_D : Set M} {R_D : ℝ} (hSD_open : IsOpen S_D)
    (hSD_maps : ∀ q ∈ S_D, coordinateToEuclidean (Y q) ∈ ball (0:𝔼) R_D)
    (hSD_fr : ∀ q ∈ frontier S_D, coordinateToEuclidean (Y q) ∈ sphere (0:𝔼) R_D)
    (Db : closedBall (0:ℂ) 1 ≃ₜ closure S_D)
    (hDb : ∀ z : closedBall (0:ℂ) 1, z.1 ∈ ball (0:ℂ) 1 ↔ (Db z).1 ∈ S_D)
    {r_in r_out φ_a φ_b M_u : ℝ} {u : ℝ × ℝ → ℝ}
    (hr_in_pos : 0 < r_in) (hR_pos : 0 < R_D)
    (hr_in_lt : r_in < R_D / 4) (hR_lt_out : R_D < r_out)
    (hMu_nn : 0 ≤ M_u) (hMu_lt : M_u < R_D / 4)
    (hφ_span : φ_a + 8 * Real.pi ≤ φ_b)
    (hu_cont : ContinuousOn u (Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi)))
    (hu_bound : ∀ x ∈ Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi), |u x| ≤ M_u)
    (hu_lip_r : ∀ φ ∈ Icc φ_a (φ_b + 2 * Real.pi), ∀ ρ₁ ∈ Icc r_in r_out, ∀ ρ₂ ∈ Icc r_in r_out,
      |u (ρ₁, φ) - u (ρ₂, φ)| ≤ (1 / 100 : ℝ) * |ρ₁ - ρ₂|)
    (hu_decr : ∀ ρ ∈ Icc r_in r_out, ∀ φ ∈ Icc φ_a φ_b, u (ρ, φ + 2 * Real.pi) < u (ρ, φ))
    {αU : ℝ × ℝ → M}
    (hαU_cont : ContinuousOn αU (Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi)))
    (hαU_Y : ∀ x ∈ Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi),
      Y (αU x) = otherHalfBandMap (x.1, x.2, u x))
    (hαU_in_SD : ∀ x ∈ Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi),
      ‖coordinateToEuclidean (Y (αU x))‖ < R_D → αU x ∈ S_D) :
    ∃ (ρ_start ρ_exit z_exit : ℝ) (τ : ℝ → closedBall (0:ℂ) 1),
      ρ_start ∈ Ioo (R_D / 2) r_out ∧
      ρ_exit ∈ Ioo (R_D / 2) r_out ∧
      u (ρ_exit, φ_b - Real.pi / 4 + 2 * Real.pi) < z_exit ∧
      z_exit < u (ρ_exit, φ_b - Real.pi / 4) ∧
      ContinuousOn τ (Icc (0:ℝ) 1) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ‖(τ t).1‖ = 1) ∧
      (Db (τ 0)).1 = αU (ρ_start, φ_b + 15 * Real.pi / 8) ∧
      Y (Db (τ 1)).1 = otherHalfBandMap (ρ_exit, φ_b - Real.pi / 4, z_exit) ∧
      (∀ t ∈ Icc (0:ℝ) 1, Y (Db (τ t)).1 2 ≤ M_u) := by
  classical
  let Φ : Set ℝ := Icc φ_a (φ_b + 2 * Real.pi)
  let DomU : Set (ℝ × ℝ) := Icc r_in r_out ×ˢ Φ
  let X : M → 𝔼 := coordinateToEuclidean ∘ Y
  have hX_norm_sq : ∀ q : M, ‖X q‖ ^ 2 = (Y q 0) ^ 2 + (Y q 1) ^ 2 + (Y q 2) ^ 2 := fun q => by
    rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]; rfl
  have hBand_norm_sq : ∀ (ρ φ z : ℝ),
      ‖coordinateToEuclidean (otherHalfBandMap (ρ, φ, z))‖ ^ 2 = ρ ^ 2 + z ^ 2 := fun ρ φ z => by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, coordinateToEuclidean_apply,
      otherHalfBandMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hcs := Real.cos_sq_add_sin_sq φ
    nlinarith [hcs]
  -- Step 1: Unique continuous sphere radius `ρ_u : Φ → (R_D / 2, r_out)`.
  have hf_strict : ∀ φ ∈ Φ, StrictMonoOn (fun ρ => ρ ^ 2 + (u (ρ, φ)) ^ 2) (Icc (R_D / 2) r_out) := by
    intro φ hφ ρ₁ hρ₁ ρ₂ hρ₂ hlt
    have hρ₁_in : ρ₁ ∈ Icc r_in r_out := ⟨by linarith [hr_in_lt, hρ₁.1], hρ₁.2⟩
    have hρ₂_in : ρ₂ ∈ Icc r_in r_out := ⟨by linarith [hr_in_lt, hρ₂.1], hρ₂.2⟩
    have hlip := hu_lip_r φ hφ ρ₂ hρ₂_in ρ₁ hρ₁_in
    rw [abs_of_pos (sub_pos.mpr hlt)] at hlip
    have hb₁ := hu_bound (ρ₁, φ) ⟨hρ₁_in, hφ⟩
    have hb₂ := hu_bound (ρ₂, φ) ⟨hρ₂_in, hφ⟩
    have hsum_u : |u (ρ₂, φ) + u (ρ₁, φ)| ≤ R_D / 2 := by
      have := abs_add_le (u (ρ₂, φ)) (u (ρ₁, φ)); linarith
    have hprod_u : |(u (ρ₂, φ) - u (ρ₁, φ)) * (u (ρ₂, φ) + u (ρ₁, φ))| ≤
        (1 / 100 : ℝ) * (ρ₂ - ρ₁) * (R_D / 2) := by
      rw [abs_mul]
      exact mul_le_mul hlip hsum_u (abs_nonneg _) (by linarith)
    have hdiff_sq : (ρ₂ ^ 2 + u (ρ₂, φ) ^ 2) - (ρ₁ ^ 2 + u (ρ₁, φ) ^ 2) =
        (ρ₂ - ρ₁) * (ρ₂ + ρ₁) + (u (ρ₂, φ) - u (ρ₁, φ)) * (u (ρ₂, φ) + u (ρ₁, φ)) := by ring
    have hlb : (ρ₂ - ρ₁) * R_D ≤ (ρ₂ - ρ₁) * (ρ₂ + ρ₁) :=
      mul_le_mul_of_nonneg_left (by linarith [hρ₁.1, hρ₂.1]) (sub_nonneg.mpr hlt.le)
    have h1 := (abs_le.mp hprod_u).1
    nlinarith [hdiff_sq, hlb, h1, hlt, hR_pos]
  have hρ_ex : ∀ φ ∈ Φ, ∃ ρ ∈ Ioo (R_D / 2) r_out, ρ ^ 2 + u (ρ, φ) ^ 2 = R_D ^ 2 := by
    intro φ hφ
    let f : ℝ → ℝ := fun ρ => ρ ^ 2 + u (ρ, φ) ^ 2
    have hf_cont : ContinuousOn f (Icc (R_D / 2) r_out) := by
      have h1 : ContinuousOn (fun ρ => u (ρ, φ)) (Icc (R_D / 2) r_out) :=
        hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun ρ hρ => ⟨⟨by linarith [hr_in_lt, hρ.1], hρ.2⟩, hφ⟩
      exact (continuousOn_id.pow 2).add (h1.pow 2)
    have hlo : f (R_D / 2) < R_D ^ 2 := by
      have hb := abs_le.mp (hu_bound (R_D / 2, φ) ⟨⟨by linarith [hr_in_lt], by linarith [hR_lt_out]⟩, hφ⟩)
      dsimp [f]; nlinarith [hb.1, hb.2, hMu_lt, hMu_nn, hR_pos]
    have hhi : R_D ^ 2 < f r_out := by
      dsimp [f]; nlinarith [sq_nonneg (u (r_out, φ)), hR_lt_out, hR_pos]
    obtain ⟨ρ, hρ_Icc, hρ_eq⟩ := intermediate_value_Icc (by linarith [hR_lt_out, hR_pos]) hf_cont
      ⟨hlo.le, hhi.le⟩
    refine ⟨ρ, ⟨lt_of_le_of_ne hρ_Icc.1 (fun h => by rw [← h] at hρ_eq; linarith),
      lt_of_le_of_ne hρ_Icc.2 (fun h => by rw [h] at hρ_eq; linarith)⟩, hρ_eq⟩
  let ρ_u : ℝ → ℝ := fun φ => if hφ : φ ∈ Φ then Classical.choose (hρ_ex φ hφ) else R_D
  have hρu_mem : ∀ φ ∈ Φ, ρ_u φ ∈ Ioo (R_D / 2) r_out := fun φ hφ => by
    dsimp [ρ_u]; rw [dite_eq_left hφ]; exact (Classical.choose_spec (hρ_ex φ hφ)).1
  have hρu_eq : ∀ φ ∈ Φ, (ρ_u φ) ^ 2 + u (ρ_u φ, φ) ^ 2 = R_D ^ 2 := fun φ hφ => by
    dsimp [ρ_u]; rw [dite_eq_left hφ]; exact (Classical.choose_spec (hρ_ex φ hφ)).2
  have hρu_in_dom : ∀ φ ∈ Φ, (ρ_u φ, φ) ∈ DomU := fun φ hφ =>
    ⟨⟨by linarith [hr_in_lt, (hρu_mem φ hφ).1], (hρu_mem φ hφ).2.le⟩, hφ⟩
  have hρu_cont : ContinuousOn ρ_u Φ := by
    rw [Metric.continuousOn_iff]
    intro φ₀ hφ₀ ε hε
    let a : ℝ := max (R_D / 2) (ρ_u φ₀ - ε / 2)
    let b : ℝ := min r_out (ρ_u φ₀ + ε / 2)
    have ha_lt : a < ρ_u φ₀ := max_lt (hρu_mem φ₀ hφ₀).1 (by linarith)
    have hb_gt : ρ_u φ₀ < b := lt_min (hρu_mem φ₀ hφ₀).2 (by linarith)
    have ha_Icc : a ∈ Icc (R_D / 2) r_out := ⟨le_max_left _ _, ha_lt.le.trans (hρu_mem φ₀ hφ₀).2.le⟩
    have hb_Icc : b ∈ Icc (R_D / 2) r_out := ⟨(hρu_mem φ₀ hφ₀).1.le.trans hb_gt.le, min_le_left _ _⟩
    have hfa_lt : a ^ 2 + u (a, φ₀) ^ 2 < R_D ^ 2 := by
      rw [← hρu_eq φ₀ hφ₀]
      exact hf_strict φ₀ hφ₀ ha_Icc ⟨(hρu_mem φ₀ hφ₀).1.le, (hρu_mem φ₀ hφ₀).2.le⟩ ha_lt
    have hfb_gt : R_D ^ 2 < b ^ 2 + u (b, φ₀) ^ 2 := by
      rw [← hρu_eq φ₀ hφ₀]
      exact hf_strict φ₀ hφ₀ ⟨(hρu_mem φ₀ hφ₀).1.le, (hρu_mem φ₀ hφ₀).2.le⟩ hb_Icc hb_gt
    have hca : ContinuousWithinAt (fun φ => a ^ 2 + u (a, φ) ^ 2) Φ φ₀ :=
      continuousWithinAt_const.add
        (((hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun φ hφ => ⟨⟨by linarith [hr_in_lt, ha_Icc.1], ha_Icc.2⟩, hφ⟩) φ₀ hφ₀).pow 2)
    have hcb : ContinuousWithinAt (fun φ => b ^ 2 + u (b, φ) ^ 2) Φ φ₀ :=
      continuousWithinAt_const.add
        (((hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun φ hφ => ⟨⟨by linarith [hr_in_lt, hb_Icc.1], hb_Icc.2⟩, hφ⟩) φ₀ hφ₀).pow 2)
    have hev : ∀ᶠ φ in 𝓝[Φ] φ₀, a ^ 2 + u (a, φ) ^ 2 < R_D ^ 2 ∧ R_D ^ 2 < b ^ 2 + u (b, φ) ^ 2 :=
      (hca.eventually (gt_mem_nhds hfa_lt)).and (hcb.eventually (lt_mem_nhds hfb_gt))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev
    refine ⟨δ, hδ_pos, fun φ hφ hdist => ?_⟩
    obtain ⟨h1, h2⟩ := hδ ⟨hdist, hφ⟩
    have hρ_Icc : ρ_u φ ∈ Icc (R_D / 2) r_out := ⟨(hρu_mem φ hφ).1.le, (hρu_mem φ hφ).2.le⟩
    have ha_lt' : a < ρ_u φ := by
      by_contra hle; push Not at hle
      have := (hf_strict φ hφ).monotoneOn hρ_Icc ha_Icc hle
      linarith [hρu_eq φ hφ]
    have hb_gt' : ρ_u φ < b := by
      by_contra hge; push Not at hge
      have := (hf_strict φ hφ).monotoneOn hb_Icc hρ_Icc hge
      linarith [hρu_eq φ hφ]
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right (R_D / 2) (ρ_u φ₀ - ε / 2)],
           by linarith [min_le_right r_out (ρ_u φ₀ + ε / 2)]⟩
  -- Step 2: Boundary curve `P_u(φ) = αU (ρ_u φ, φ) ∈ frontier S_D`, continuous & injective.
  let P_u : ℝ → M := fun φ => αU (ρ_u φ, φ)
  have hPu_cont : ContinuousOn P_u Φ :=
    hαU_cont.comp (hρu_cont.prodMk continuousOn_id) hρu_in_dom
  have hPu_Y : ∀ φ ∈ Φ, Y (P_u φ) = otherHalfBandMap (ρ_u φ, φ, u (ρ_u φ, φ)) :=
    fun φ hφ => hαU_Y (ρ_u φ, φ) (hρu_in_dom φ hφ)
  have hPu_norm : ∀ φ ∈ Φ, ‖X (P_u φ)‖ = R_D := fun φ hφ => by
    apply (sq_eq_sq₀ (norm_nonneg _) hR_pos.le).mp
    change ‖coordinateToEuclidean (Y (P_u φ))‖ ^ 2 = R_D ^ 2
    rw [hPu_Y φ hφ, hBand_norm_sq, hρu_eq φ hφ]
  have hPu_cl : ∀ φ ∈ Φ, P_u φ ∈ closure S_D := by
    intro φ hφ
    let seq : ℕ → M := fun n => αU (ρ_u φ - (ρ_u φ - R_D / 2) / ((n : ℝ) + 2), φ)
    have hgap : 0 < ρ_u φ - R_D / 2 := sub_pos.mpr (hρu_mem φ hφ).1
    have hseq_dom : ∀ n : ℕ, (ρ_u φ - (ρ_u φ - R_D / 2) / ((n : ℝ) + 2), φ) ∈ DomU := fun n => by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
      have hdiv_pos : 0 < (ρ_u φ - R_D / 2) / ((n : ℝ) + 2) := div_pos hgap (by linarith)
      have hdiv_le : (ρ_u φ - R_D / 2) / ((n : ℝ) + 2) ≤ (ρ_u φ - R_D / 2) / 2 :=
        div_le_div_of_nonneg_left hgap.le (by norm_num) hn
      exact ⟨⟨by linarith [hr_in_lt, (hρu_mem φ hφ).1], by linarith [(hρu_mem φ hφ).2]⟩, hφ⟩
    have hseq_mem : ∀ n : ℕ, seq n ∈ S_D := fun n => by
      apply hαU_in_SD _ (hseq_dom n)
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hρn_lt : ρ_u φ - (ρ_u φ - R_D / 2) / ((n : ℝ) + 2) < ρ_u φ := by
        have : 0 < (ρ_u φ - R_D / 2) / ((n : ℝ) + 2) := div_pos hgap (by linarith)
        linarith
      have hρn_ge : R_D / 2 ≤ ρ_u φ - (ρ_u φ - R_D / 2) / ((n : ℝ) + 2) := by
        have : (ρ_u φ - R_D / 2) / ((n : ℝ) + 2) ≤ ρ_u φ - R_D / 2 :=
          div_le_self hgap.le (by linarith)
        linarith
      have hsq_lt : (ρ_u φ - (ρ_u φ - R_D / 2) / ((n : ℝ) + 2)) ^ 2 +
          u (ρ_u φ - (ρ_u φ - R_D / 2) / ((n : ℝ) + 2), φ) ^ 2 < R_D ^ 2 := by
        rw [← hρu_eq φ hφ]
        exact hf_strict φ hφ ⟨hρn_ge, hρn_lt.le.trans (hρu_mem φ hφ).2.le⟩
          ⟨(hρu_mem φ hφ).1.le, (hρu_mem φ hφ).2.le⟩ hρn_lt
      rw [hαU_Y _ (hseq_dom n)]
      have hsq : ‖coordinateToEuclidean (otherHalfBandMap
          (ρ_u φ - (ρ_u φ - R_D / 2) / ((n : ℝ) + 2), φ,
            u (ρ_u φ - (ρ_u φ - R_D / 2) / ((n : ℝ) + 2), φ)))‖ ^ 2 < R_D ^ 2 := by
        rw [hBand_norm_sq]; exact hsq_lt
      nlinarith [norm_nonneg (coordinateToEuclidean (otherHalfBandMap
        (ρ_u φ - (ρ_u φ - R_D / 2) / ((n : ℝ) + 2), φ,
          u (ρ_u φ - (ρ_u φ - R_D / 2) / ((n : ℝ) + 2), φ)))), hR_pos]
    have htend_r : Tendsto (fun n : ℕ => (ρ_u φ - (ρ_u φ - R_D / 2) / ((n : ℝ) + 2), φ))
        atTop (𝓝[DomU] (ρ_u φ, φ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall hseq_dom⟩
      have h0 : Tendsto (fun n : ℕ => (ρ_u φ - R_D / 2) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun n : ℕ => ρ_u φ - (ρ_u φ - R_D / 2) / ((n : ℝ) + 2)) atTop (𝓝 (ρ_u φ)) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub h0
      exact h1.prodMk_nhds tendsto_const_nhds
    exact mem_closure_of_tendsto ((hαU_cont (ρ_u φ, φ) (hρu_in_dom φ hφ)).tendsto.comp htend_r)
      (Eventually.of_forall hseq_mem)
  have hPu_notSD : ∀ φ ∈ Φ, P_u φ ∉ S_D := fun φ hφ hmem => by
    have hlt : ‖X (P_u φ)‖ < R_D := mem_ball_zero_iff.mp (hSD_maps _ hmem)
    linarith [hPu_norm φ hφ]
  have hPu_inj : InjOn P_u Φ := by
    intro φ₁ hφ₁ φ₂ hφ₂ hEq
    by_contra hne
    have hYeq : otherHalfBandMap (ρ_u φ₁, φ₁, u (ρ_u φ₁, φ₁)) =
        otherHalfBandMap (ρ_u φ₂, φ₂, u (ρ_u φ₂, φ₂)) := by
      rw [← hPu_Y φ₁ hφ₁, ← hPu_Y φ₂ hφ₂, hEq]
    have hproj := congrArg (spatialGraphProjection 0 1) hYeq
    rw [spatialGraphProjection_otherHalfBandMap, spatialGraphProjection_otherHalfBandMap] at hproj
    have hρ_eq : ρ_u φ₁ = ρ_u φ₂ := by
      have hnorm := congrArg norm hproj
      simp only [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [(hρu_mem φ₁ hφ₁).1, hR_pos] : 0 ≤ ρ_u φ₁),
        Real.norm_of_nonneg (by linarith [(hρu_mem φ₂ hφ₂).1, hR_pos] : 0 ≤ ρ_u φ₂),
        Complex.norm_exp_ofReal_mul_I, mul_one] at hnorm
      exact hnorm
    have hexp : Complex.exp ((φ₁ : ℂ) * I) = Complex.exp ((φ₂ : ℂ) * I) :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by linarith [(hρu_mem φ₁ hφ₁).1, hR_pos] : ρ_u φ₁ ≠ 0))
        (by simpa [hρ_eq] using hproj)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hdiff : φ₁ - φ₂ = (n : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im (show ((φ₁ - φ₂ : ℝ) : ℂ) * I = ((n : ℝ) * (2 * Real.pi) : ℝ) * I by
        push_cast; linear_combination hn)
      simpa using this
    have hu_eq : u (ρ_u φ₁, φ₁) = u (ρ_u φ₂, φ₂) := congrArg (fun p : Fin 3 → ℝ => p 2) hYeq
    rw [hρ_eq] at hu_eq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hn_neg : n < 0 := by
        by_contra hge; push Not at hge
        have : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
        nlinarith [hdiff, Real.pi_pos]
      let k : ℕ := (-n).toNat
      have hk1 : 1 ≤ k := by omega
      have hφ₂_eq : φ₂ = φ₁ + (k : ℝ) * (2 * Real.pi) := by
        have hk_cast : (k : ℝ) = -(n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -n)
        rw [hk_cast]; linarith [hdiff]
      have hdrop := southCap_turn_drop_iter hu_decr (hρu_in_dom φ₂ hφ₂).1 hφ₁.1 hk1 (hφ₂_eq ▸ hφ₂.2)
      rw [← hφ₂_eq] at hdrop; linarith
    · have hn_pos : 0 < n := by
        by_contra hle; push Not at hle
        have : (n : ℝ) ≤ 0 := by exact_mod_cast hle
        nlinarith [hdiff, Real.pi_pos]
      let k : ℕ := n.toNat
      have hk1 : 1 ≤ k := by omega
      have hφ₁_eq : φ₁ = φ₂ + (k : ℝ) * (2 * Real.pi) := by
        have hk_cast : (k : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ n)
        rw [hk_cast]; linarith [hdiff]
      have hdrop := southCap_turn_drop_iter hu_decr (hρu_in_dom φ₂ hφ₂).1 hφ₂.1 hk1 (hφ₁_eq ▸ hφ₁.2)
      rw [← hφ₁_eq] at hdrop; linarith
  -- Step 3: Pull `P_u` back to `sphere (0:ℂ) 1` via `Db.symm`, lift to strictly increasing `ϑ`, orient `c`.
  let h_circ : ℝ → ℂ := fun φ => if hφ : φ ∈ Φ then (Db.symm ⟨P_u φ, hPu_cl φ hφ⟩).1 else 1
  have hh_unit : ∀ φ ∈ Φ, ‖h_circ φ‖ = 1 := fun φ hφ => by
    have hmem := (Db.symm ⟨P_u φ, hPu_cl φ hφ⟩).2
    have hnot : (Db.symm ⟨P_u φ, hPu_cl φ hφ⟩).1 ∉ ball (0:ℂ) 1 := by
      intro hb; exact hPu_notSD φ hφ (by simpa using (hDb _).mp hb)
    simp only [h_circ, hφ, ↓reduceDIte]
    exact le_antisymm (mem_closedBall_zero_iff.mp hmem) (not_lt.mp (by simpa [mem_ball_zero_iff] using hnot))
  have hh_cont : ContinuousOn h_circ Φ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous (fun φ : Φ => (⟨P_u φ.1, hPu_cl φ.1 φ.2⟩ : closure S_D)) :=
      (continuousOn_iff_continuous_domRestrict.mp hPu_cont).subtype_mk _
    exact (continuous_subtype_val.comp (Db.symm.continuous.comp h1)).congr fun φ => by
      change (Db.symm _).1 = if hφ : φ.1 ∈ Φ then _ else 1; simp only [φ.2, ↓reduceDIte]
  have hh_inj : InjOn h_circ Φ := fun φ₁ hφ₁ φ₂ hφ₂ hEq => by
    simp only [h_circ, hφ₁, hφ₂, ↓reduceDIte] at hEq
    exact hPu_inj hφ₁ hφ₂ (congrArg Subtype.val (Db.symm.injective (Subtype.ext hEq)))
  have hΦ_lt : φ_a < φ_b + 2 * Real.pi := by linarith [hφ_span, Real.pi_pos]
  obtain ⟨ϑ₀, hϑ₀_cont, hϑ₀_exp⟩ := continuous_circle_lift_exists hΦ_lt hh_cont hh_unit
  have hϑ₀_inj : InjOn ϑ₀ Φ := fun φ₁ hφ₁ φ₂ hφ₂ hEq =>
    hh_inj hφ₁ hφ₂ (by rw [← hϑ₀_exp φ₁ hφ₁, ← hϑ₀_exp φ₂ hφ₂, hEq])
  -- Either `ϑ₀` is strictly increasing or strictly decreasing; choose `s_ori ∈ {1, -1}` so `ϑ = s_ori * ϑ₀` is `StrictMonoOn`.
  have hϑ₀_mono_or_anti : StrictMonoOn ϑ₀ Φ ∨ StrictAntiOn ϑ₀ Φ := by
    rcases lt_or_gt_of_ne (fun h => hΦ_lt.ne (hϑ₀_inj ⟨le_rfl, hΦ_lt.le⟩ ⟨hΦ_lt.le, le_rfl⟩ h)) with hinc | hdec
    · left
      intro x hx y hy hxy
      by_contra hge; push Not at hge
      have hgt : ϑ₀ y < ϑ₀ x := lt_of_le_of_ne hge (fun h => hxy.ne (hϑ₀_inj hx hy h.symm))
      -- If `ϑ₀ y < ϑ₀ x` while `ϑ₀ φ_a < ϑ₀ (φ_b + 2π)`, IVT gives a collision!
      by_cases h1 : ϑ₀ y < ϑ₀ φ_a
      · obtain ⟨z, hz, hzeq⟩ := intermediate_value_Icc hy.2
          (hϑ₀_cont.mono fun t ht => ⟨hy.1.trans ht.1, ht.2⟩) ⟨h1.le, hinc.le⟩
        have hz_ne : z ≠ φ_a := by linarith [hx.1, hxy, hz.1]
        exact hz_ne (hϑ₀_inj ⟨hy.1.trans hz.1, hz.2⟩ ⟨le_rfl, hΦ_lt.le⟩ hzeq)
      · push Not at h1
        obtain ⟨z, hz, hzeq⟩ := intermediate_value_Icc hx.1
          (hϑ₀_cont.mono fun t ht => ⟨ht.1, ht.2.trans hx.2⟩) ⟨h1, hgt.le⟩
        have hz_ne : z ≠ y := by linarith [hz.2, hxy]
        exact hz_ne (hϑ₀_inj ⟨hz.1, hz.2.trans hx.2⟩ hy hzeq)
    · right
      intro x hx y hy hxy
      by_contra hle; push Not at hle
      have hlt : ϑ₀ x < ϑ₀ y := lt_of_le_of_ne hle (fun h => hxy.ne (hϑ₀_inj hx hy h))
      by_cases h1 : ϑ₀ φ_a < ϑ₀ y
      · obtain ⟨z, hz, hzeq⟩ := intermediate_value_Icc' hy.2
          (hϑ₀_cont.mono fun t ht => ⟨hy.1.trans ht.1, ht.2⟩) ⟨hdec.le, h1.le⟩
        have hz_ne : z ≠ φ_a := by linarith [hx.1, hxy, hz.1]
        exact hz_ne (hϑ₀_inj ⟨hy.1.trans hz.1, hz.2⟩ ⟨le_rfl, hΦ_lt.le⟩ hzeq)
      · push Not at h1
        obtain ⟨z, hz, hzeq⟩ := intermediate_value_Icc' hx.1
          (hϑ₀_cont.mono fun t ht => ⟨ht.1, ht.2.trans hx.2⟩) ⟨hlt.le, h1⟩
        have hz_ne : z ≠ y := by linarith [hz.2, hxy]
        exact hz_ne (hϑ₀_inj ⟨hz.1, hz.2.trans hx.2⟩ hy hzeq)
  let s_ori : ℝ := if ϑ₀ φ_a < ϑ₀ (φ_b + 2 * Real.pi) then 1 else -1
  have hs_ori : s_ori = 1 ∨ s_ori = -1 := by dsimp [s_ori]; split_ifs <;> simp
  let ϑ : ℝ → ℝ := fun φ => s_ori * ϑ₀ φ
  have hϑ_cont : ContinuousOn ϑ Φ := continuousOn_const.mul hϑ₀_cont
  have hϑ_strict : StrictMonoOn ϑ Φ := by
    rcases hϑ₀_mono_or_anti with hm | ha
    · have hs1 : s_ori = 1 := ite_eq_left (hm ⟨le_rfl, hΦ_lt.le⟩ ⟨hΦ_lt.le, le_rfl⟩ hΦ_lt)
      intro x hx y hy hxy; dsimp [ϑ]; rw [hs1, one_mul, one_mul]; exact hm hx hy hxy
    · have hs1 : s_ori = -1 := ite_eq_right (not_lt_of_gt (ha ⟨le_rfl, hΦ_lt.le⟩ ⟨hΦ_lt.le, le_rfl⟩ hΦ_lt))
      intro x hx y hy hxy; dsimp [ϑ]; rw [hs1]; linarith [ha hx hy hxy]
  have hϑ_span : ϑ (φ_b + 2 * Real.pi) - ϑ φ_a < 1 := by
    by_contra hge; push Not at hge
    obtain ⟨φ₁, hφ₁, hφ₁_eq⟩ := intermediate_value_Icc hΦ_lt.le hϑ_cont
      (show ϑ φ_a + 1 ∈ Icc (ϑ φ_a) (ϑ (φ_b + 2 * Real.pi)) from ⟨by linarith, by linarith⟩)
    have hφ₁_ne : φ₁ ≠ φ_a := fun h => by rw [h] at hφ₁_eq; linarith
    have hexp_eq : circleMap (0:ℂ) 1 (2 * Real.pi * ϑ₀ φ₁) = circleMap (0:ℂ) 1 (2 * Real.pi * ϑ₀ φ_a) := by
      have hdiff0 : ϑ₀ φ₁ = ϑ₀ φ_a + s_ori := by
        dsimp [ϑ] at hφ₁_eq
        rcases hs_ori with h1 | h1 <;> rw [h1] at hφ₁_eq ⊢ <;> linarith
      rw [hdiff0]
      simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
      rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
      rcases hs_ori with h1 | h1
      · rw [h1, mul_one]; simp [Complex.exp_two_pi_mul_I]
      · rw [h1, mul_neg_one, Complex.ofReal_neg, neg_mul, Complex.exp_neg]; simp [Complex.exp_two_pi_mul_I]
    exact hφ₁_ne (hh_inj hφ₁ ⟨le_rfl, hΦ_lt.le⟩
      ((hϑ₀_exp φ₁ hφ₁).symm.trans (hexp_eq.trans (hϑ₀_exp φ_a ⟨le_rfl, hΦ_lt.le⟩))))
  have hzc_norm : ∀ t : ℝ, ‖circleMap (0:ℂ) 1 (2 * Real.pi * (s_ori * t))‖ = 1 := fun t => by
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
    exact Complex.norm_exp_ofReal_mul_I _
  let z_c : ℝ → closedBall (0:ℂ) 1 := fun t =>
    ⟨circleMap (0:ℂ) 1 (2 * Real.pi * (s_ori * t)), by rw [mem_closedBall_zero_iff, hzc_norm]⟩
  let c : ℝ → M := fun t => (Db (z_c t)).1
  have hzc_cont : Continuous z_c :=
    ((continuous_circleMap 0 1).comp (continuous_const.mul (continuous_const.mul continuous_id))).subtype_mk _
  have hc_cont : Continuous c := continuous_subtype_val.comp (Db.continuous.comp hzc_cont)
  have hc_fr : ∀ t : ℝ, c t ∈ frontier S_D := fun t => by
    refine ⟨(Db (z_c t)).2, ?_⟩
    rw [hSD_open.interior_eq]
    intro hmem
    have hb := (hDb (z_c t)).mpr hmem
    rw [mem_ball_zero_iff] at hb
    dsimp [z_c] at hb
    rw [hzc_norm t] at hb
    linarith
  have hc_per : ∀ t : ℝ, c (t + 1) = c t := fun t => by
    apply congrArg (fun z : closedBall (0:ℂ) 1 => (Db z).1)
    apply Subtype.ext
    change circleMap (0:ℂ) 1 (2 * Real.pi * (s_ori * (t + 1))) =
      circleMap (0:ℂ) 1 (2 * Real.pi * (s_ori * t))
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
    rw [mul_add, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
    rcases hs_ori with h1 | h1
    · rw [h1, mul_one, mul_one]; simp [Complex.exp_two_pi_mul_I]
    · rw [h1, mul_one, mul_neg_one, Complex.ofReal_neg, neg_mul,
        show -((2 * Real.pi : ℝ) : ℂ) * I = -(((2 * Real.pi : ℝ) : ℂ) * I) by ring,
        Complex.exp_neg]
      simp [Complex.exp_two_pi_mul_I]
  have hc_eq_Pu : ∀ φ ∈ Φ, c (ϑ φ) = P_u φ := fun φ hφ => by
    have hs2 : s_ori * (s_ori * ϑ₀ φ) = ϑ₀ φ := by rcases hs_ori with h1 | h1 <;> rw [h1] <;> ring
    have hzc : z_c (ϑ φ) = Db.symm ⟨P_u φ, hPu_cl φ hφ⟩ := by
      apply Subtype.ext
      change circleMap (0:ℂ) 1 (2 * Real.pi * (s_ori * (s_ori * ϑ₀ φ))) = _
      rw [hs2, hϑ₀_exp φ hφ]
      simp [h_circ, hφ]
    dsimp [c]; rw [hzc]; exact congrArg Subtype.val (Db.apply_symm_apply _)
  have hc_inj : ∀ t₁ t₂ : ℝ, |t₁ - t₂| < 1 → c t₁ = c t₂ → t₁ = t₂ := by
    intro t₁ t₂ hlt hEq
    have hzc : z_c t₁ = z_c t₂ := Db.injective (Subtype.ext hEq)
    have hexp : Complex.exp (((2 * Real.pi * (s_ori * t₁) : ℝ) : ℂ) * I) =
        Complex.exp (((2 * Real.pi * (s_ori * t₂) : ℝ) : ℂ) * I) := by
      simpa [z_c, circleMap] using congrArg Subtype.val hzc
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hdiff : s_ori * (t₁ - t₂) = (n : ℝ) := by
      have h1 := congrArg Complex.im hn
      simp [Complex.mul_im, Complex.mul_re] at h1
      nlinarith [h1, Real.pi_pos]
    have habs : |(n : ℝ)| < 1 := by
      rw [← hdiff, abs_mul]
      have hs1 : |s_ori| = 1 := by rcases hs_ori with h1 | h1 <;> rw [h1] <;> norm_num
      rwa [hs1, one_mul]
    have hn0 : n = 0 := by
      by_contra hne
      have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      linarith
    rw [hn0, Int.cast_zero] at hdiff
    rcases hs_ori with h1 | h1 <;> rw [h1] at hdiff <;> linarith
  -- Step 4: Explicit South Cap `D_south ⊂ sphere (0:𝔼) R_D` via rotated `Complex.arg`.
  let φ_cut : ℝ := φ_b - Real.pi / 4
  let φ_cut2 : ℝ := φ_cut + 2 * Real.pi
  let φ_above : ℝ := φ_cut - Real.pi / 8
  let φ_start : ℝ := φ_cut2 + Real.pi / 8
  have hφ_cut_mem : φ_cut ∈ Φ := ⟨by dsimp [φ_cut]; linarith [hφ_span, Real.pi_pos],
    by dsimp [φ_cut]; linarith [Real.pi_pos]⟩
  have hφ_cut2_mem : φ_cut2 ∈ Φ := ⟨by dsimp [φ_cut2, φ_cut]; linarith [hφ_span, Real.pi_pos],
    by dsimp [φ_cut2, φ_cut]; linarith [Real.pi_pos]⟩
  have hφ_above_mem : φ_above ∈ Φ := ⟨by dsimp [φ_above, φ_cut]; linarith [hφ_span, Real.pi_pos],
    by dsimp [φ_above, φ_cut]; linarith [Real.pi_pos]⟩
  have hφ_start_mem : φ_start ∈ Φ := ⟨by dsimp [φ_start, φ_cut2, φ_cut]; linarith [hφ_span, Real.pi_pos],
    by dsimp [φ_start, φ_cut2, φ_cut]; linarith [Real.pi_pos]⟩
  let e_rot : ℂ := Complex.exp (-(((φ_cut + Real.pi : ℝ) : ℂ) * I))
  let θ_cut : ℂ → ℝ := fun z => φ_cut + Real.pi + Complex.arg (z * e_rot)
  have hθ_range : ∀ z : ℂ, θ_cut z ∈ Ioc φ_cut φ_cut2 := fun z => by
    have h1 := Complex.neg_pi_lt_arg (z * e_rot)
    have h2 := Complex.arg_le_pi (z * e_rot)
    exact ⟨by dsimp [θ_cut]; linarith, by dsimp [θ_cut, φ_cut2]; linarith⟩
  have hθ_eval : ∀ (r θ : ℝ), 0 < r → θ ∈ Ioc φ_cut φ_cut2 →
      θ_cut ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) = θ := by
    intro r θ hr hθ
    have hmul : ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) * e_rot =
        (r : ℂ) * Complex.exp (((θ - (φ_cut + Real.pi) : ℝ) : ℂ) * I) := by
      dsimp [e_rot]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    have harg : Complex.arg (((r : ℂ) * Complex.exp ((θ : ℂ) * I)) * e_rot) = θ - (φ_cut + Real.pi) := by
      rw [hmul, Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I]
      rw [toIocMod_eq_self]
      dsimp [φ_cut2] at hθ
      exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    dsimp [θ_cut]; linarith [harg]
  have hθ_exp : ∀ z : ℂ, z ≠ 0 → z = (‖z‖ : ℂ) * Complex.exp ((θ_cut z : ℂ) * I) := by
    intro z hz
    have hrot_norm : ‖e_rot‖ = 1 := by
      dsimp [e_rot]; rw [show -(((φ_cut + Real.pi : ℝ) : ℂ) * I) = ((-(φ_cut + Real.pi) : ℝ) : ℂ) * I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have hpol := Complex.norm_mul_exp_arg_mul_I (z * e_rot)
    rw [norm_mul, hrot_norm, mul_one] at hpol
    have hmul := congrArg (· * Complex.exp (((φ_cut + Real.pi : ℝ) : ℂ) * I)) hpol
    rw [mul_assoc (‖z‖ : ℂ), ← Complex.exp_add, mul_assoc z,
      show e_rot * Complex.exp (((φ_cut + Real.pi : ℝ) : ℂ) * I) = 1 by
        dsimp [e_rot]; rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero],
      mul_one] at hmul
    have hexp_eq : ((z * e_rot).arg : ℂ) * I + ((φ_cut + Real.pi : ℝ) : ℂ) * I = (θ_cut z : ℂ) * I := by
      dsimp [θ_cut]; push_cast; ring
    rw [hexp_eq] at hmul
    exact hmul.symm
  have hθ_Phi : ∀ z : ℂ, θ_cut z ∈ Φ := fun z =>
    ⟨hφ_cut_mem.1.trans (hθ_range z).1.le, (hθ_range z).2.trans hφ_cut2_mem.2⟩
  let h_bot : ℝ → ℝ := fun θ => u (ρ_u θ, θ)
  have hbot_cont : ContinuousOn h_bot Φ :=
    hu_cont.comp (hρu_cont.prodMk continuousOn_id) hρu_in_dom
  have hbot_drop : ∀ ψ ∈ Icc φ_a φ_b, h_bot (ψ + 2 * Real.pi) < h_bot ψ := by
    intro ψ hψ
    have hψ1 : ψ ∈ Φ := ⟨hψ.1, by linarith [hψ.2, Real.pi_pos]⟩
    have hψ2 : ψ + 2 * Real.pi ∈ Φ := ⟨by linarith [hψ.1, Real.pi_pos], by linarith [hψ.2]⟩
    by_contra hge; push Not at hge
    have hcon := southCap_radius_contraction hR_pos hMu_lt (hρu_mem _ hψ1).1 (hρu_mem _ hψ2).1
      (hu_bound _ (hρu_in_dom _ hψ1)) (hu_bound _ (hρu_in_dom _ hψ2)) (hρu_eq _ hψ1) (hρu_eq _ hψ2)
    have hlip := hu_lip_r (ψ + 2 * Real.pi) hψ2 (ρ_u (ψ + 2 * Real.pi)) (hρu_in_dom _ hψ2).1
      (ρ_u ψ) (hρu_in_dom _ hψ1).1
    have hdecr := hu_decr (ρ_u ψ) (hρu_in_dom _ hψ1).1 ψ hψ
    have hdiff : h_bot (ψ + 2 * Real.pi) - h_bot ψ =
        (u (ρ_u (ψ + 2 * Real.pi), ψ + 2 * Real.pi) - u (ρ_u ψ, ψ + 2 * Real.pi)) +
        (u (ρ_u ψ, ψ + 2 * Real.pi) - u (ρ_u ψ, ψ)) := by dsimp [h_bot]; ring
    have habs_z : |h_bot (ψ + 2 * Real.pi) - h_bot ψ| = h_bot (ψ + 2 * Real.pi) - h_bot ψ :=
      abs_of_nonneg (sub_nonneg.mpr hge)
    have h1 := (abs_le.mp hlip).2
    nlinarith [hdiff, h1, hcon, hdecr, habs_z]
  let D_south : Set 𝔼 := { x : 𝔼 |
    (spatialGraphProjection 0 1 (surfaceCartesianEquiv x) = 0 ∧ x 2 < 0) ∨
    (spatialGraphProjection 0 1 (surfaceCartesianEquiv x) ≠ 0 ∧
      x 2 < h_bot (θ_cut (spatialGraphProjection 0 1 (surfaceCartesianEquiv x)))) }
  -- Openness of `D_south` inside `sphere (0:𝔼) R_D`:
  have hDsouth_open : ∀ x ∈ D_south ∩ sphere (0:𝔼) R_D,
      ∀ᶠ y in 𝓝 x, y ∈ sphere (0:𝔼) R_D → y ∈ D_south := by
    intro x ⟨hxD, hxsp⟩
    let projH : 𝔼 → ℂ := fun y => spatialGraphProjection 0 1 (surfaceCartesianEquiv y)
    have hprojH_cont : Continuous projH :=
      (spatialGraphProjection 0 1).continuous.comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous
    rcases hxD with ⟨hprojH0, hx2⟩ | ⟨hprojHne, hxlt⟩
    · -- South pole: `x 2 = -R_D < -M_u`, so any `y` near `x` has `y 2 < -M_u ≤ h_bot _`.
      have hx2_eq : x 2 = -R_D := by
        have hsq : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        have hx0 : x 0 = 0 := by
          simpa [projH, spatialGraphProjection, surfaceCartesianEquiv] using congrArg Complex.re hprojH0
        have hx1 : x 1 = 0 := by
          simpa [projH, spatialGraphProjection, surfaceCartesianEquiv] using congrArg Complex.im hprojH0
        have hnorm : ‖x‖ = R_D := mem_sphere_zero_iff_norm.mp hxsp
        rw [hnorm, hx0, hx1] at hsq
        nlinarith [hR_pos, hx2]
      have hev : ∀ᶠ y in 𝓝 x, y 2 < -M_u :=
        ((EuclideanSpace.proj (2 : Fin 3)).continuous.continuousAt).eventually
          (gt_mem_nhds (show (EuclideanSpace.proj (2 : Fin 3)) x < -M_u from by
            change x 2 < -M_u; linarith [hx2_eq, hMu_lt, hMu_nn, hR_pos]))
      filter_upwards [hev] with y hy _
      by_cases h0 : projH y = 0
      · exact Or.inl ⟨h0, by linarith [hMu_nn]⟩
      · right; refine ⟨h0, ?_⟩
        have hb := (abs_le.mp (hu_bound _ (hρu_in_dom _ (hθ_Phi (projH y))))).1
        exact hy.trans_le hb
    · by_cases hcut : θ_cut (projH x) < φ_cut2
      · -- Away from the branch cut: `θ_cut` is continuous at `projH x`!
        have hslit : projH x * e_rot ∈ slitPlane := by
          rw [Complex.mem_slitPlane_iff]
          by_contra hnot; push Not at hnot
          have harg_pi : Complex.arg (projH x * e_rot) = Real.pi := by
            have hne0 : projH x * e_rot ≠ 0 := mul_ne_zero hprojHne (Complex.exp_ne_zero _)
            have hneg : (projH x * e_rot).re < 0 := lt_of_le_of_ne hnot.1
              (fun h0 => hne0 (Complex.ext h0 hnot.2))
            exact Complex.arg_eq_pi_iff.mpr ⟨hneg, hnot.2⟩
          dsimp [θ_cut, φ_cut2] at hcut; linarith
        have hrot_c : ContinuousAt (fun y => projH y * e_rot) x :=
          hprojH_cont.continuousAt.mul continuousAt_const
        have hθc : ContinuousAt (fun y => θ_cut (projH y)) x :=
          continuousAt_const.add
            (ContinuousAt.comp (g := Complex.arg) (f := fun y => projH y * e_rot)
              (Complex.continuousAt_arg hslit) hrot_c)
        have hbot_c : ContinuousAt (fun y => h_bot (θ_cut (projH y))) x :=
          ContinuousAt.comp (g := h_bot) (f := fun y => θ_cut (projH y))
            (hbot_cont.continuousAt (Icc_mem_nhds (hφ_cut_mem.1.trans_lt (hθ_range (projH x)).1)
              (hcut.trans_le hφ_cut2_mem.2))) hθc
        have hev1 : ∀ᶠ y in 𝓝 x, projH y ≠ 0 :=
          hprojH_cont.continuousAt.eventually (isOpen_ne.mem_nhds hprojHne)
        have hev2 : ∀ᶠ y in 𝓝 x, y 2 - h_bot (θ_cut (projH y)) < 0 :=
          ((EuclideanSpace.proj (2 : Fin 3)).continuous.continuousAt.sub hbot_c).eventually
            (gt_mem_nhds (show (EuclideanSpace.proj (2 : Fin 3)) x - h_bot (θ_cut (projH x)) < 0 from by
              change x 2 - h_bot (θ_cut (projH x)) < 0; linarith))
        filter_upwards [hev1, hev2] with y hy1 hy2 _
        exact Or.inr ⟨hy1, by linarith⟩
      · -- On the branch cut `θ_cut (projH x) = φ_cut2`: `x 2 < h_bot φ_cut2 < h_bot φ_cut`!
        have hθeq : θ_cut (projH x) = φ_cut2 := le_antisymm (hθ_range (projH x)).2 (not_lt.mp hcut)
        rw [hθeq] at hxlt
        have hxlt_top : x 2 < h_bot φ_cut := hxlt.trans (hbot_drop φ_cut ⟨hφ_cut_mem.1, by dsimp [φ_cut]; linarith [Real.pi_pos]⟩)
        let εh : ℝ := min (h_bot φ_cut2 - x 2) (h_bot φ_cut - x 2) / 3
        have hεh_pos : 0 < εh := by dsimp [εh]; positivity
        obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhdsWithin_iff.mp
          ((hbot_cont φ_cut hφ_cut_mem).eventually (ball_mem_nhds _ hεh_pos))
        obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhdsWithin_iff.mp
          ((hbot_cont φ_cut2 hφ_cut2_mem).eventually (ball_mem_nhds _ hεh_pos))
        let δθ : ℝ := min (min δ₁ δ₂) (Real.pi / 4)
        have hδθ_pos : 0 < δθ := lt_min (lt_min hδ₁_pos hδ₂_pos) (by positivity)
        have hδθ_lt : δθ < Real.pi / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
        have harg_pi : Complex.arg (projH x * e_rot) = Real.pi := by
          dsimp [θ_cut, φ_cut2] at hθeq; linarith
        have hre_neg : (projH x * e_rot).re < 0 := (Complex.arg_eq_pi_iff.mp harg_pi).1
        have him_zero : (projH x * e_rot).im = 0 := (Complex.arg_eq_pi_iff.mp harg_pi).2
        have hrot_cont : ContinuousAt (fun y => projH y * e_rot) x :=
          hprojH_cont.continuousAt.mul continuousAt_const
        have hev_y2 : ∀ᶠ y in 𝓝 x, y 2 < x 2 + εh :=
          ((EuclideanSpace.proj (2 : Fin 3)).continuous.continuousAt).eventually
            (gt_mem_nhds (show (EuclideanSpace.proj (2 : Fin 3)) x < x 2 + εh from by
              change x 2 < x 2 + εh; linarith))
        have hev_re : ∀ᶠ y in 𝓝 x, (projH y * e_rot).re < (projH x * e_rot).re / 2 :=
          (Complex.continuous_re.continuousAt.comp hrot_cont).eventually
            (gt_mem_nhds (show (projH x * e_rot).re < (projH x * e_rot).re / 2 by linarith))
        let η_im : ℝ := (-(projH x * e_rot).re / 2) * Real.tan δθ
        have htan_pos : 0 < Real.tan δθ := Real.tan_pos_of_pos_of_lt_pi_div_two hδθ_pos hδθ_lt
        have hη_pos : 0 < η_im := mul_pos (by linarith) htan_pos
        have hev_im : ∀ᶠ y in 𝓝 x, |(projH y * e_rot).im| < η_im :=
          ((Complex.continuous_im.continuousAt.comp hrot_cont).abs).eventually
            (gt_mem_nhds (show |(projH x * e_rot).im| < η_im by rw [him_zero, abs_zero]; exact hη_pos))
        filter_upwards [hev_y2, hev_re, hev_im] with y hy2 hyre hyim _
        have hprojHy_ne : projH y ≠ 0 := by
          intro h0; rw [h0, zero_mul, zero_re] at hyre; linarith
        right; refine ⟨hprojHy_ne, ?_⟩
        have hw_re : (projH y * e_rot).re < 0 := by linarith
        have hw_im : |(projH y * e_rot).im| < (-(projH y * e_rot).re) * Real.tan δθ := by
          have h1 : -(projH x * e_rot).re / 2 < -(projH y * e_rot).re := by linarith
          dsimp [η_im] at hyim
          nlinarith [hyim, h1, htan_pos]
        rcases southCap_arg_near_neg_real hδθ_pos hδθ_lt hw_re hw_im with harg_hi | harg_lo
        · have hdist2 : dist (θ_cut (projH y)) φ_cut2 < δ₂ := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hθ_range (projH y)).2)]
            have hle2 : δθ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
            dsimp [θ_cut, φ_cut2] at *; linarith [harg_hi, hle2]
          have hclose := (abs_lt.mp (by simpa [Real.dist_eq] using mem_ball.mp (hδ₂ ⟨hdist2, hθ_Phi (projH y)⟩))).1
          have h2 : εh ≤ (h_bot φ_cut2 - x 2) / 3 := by
            dsimp [εh]; exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
          linarith
        · have hdist1 : dist (θ_cut (projH y)) φ_cut < δ₁ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hθ_range (projH y)).1)]
            have hle1 : δθ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
            dsimp [θ_cut] at *; linarith [harg_lo, hle1]
          have hclose := (abs_lt.mp (by simpa [Real.dist_eq] using mem_ball.mp (hδ₁ ⟨hdist1, hθ_Phi (projH y)⟩))).1
          have h2 : εh ≤ (h_bot φ_cut - x 2) / 3 := by
            dsimp [εh]; exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
          linarith
  -- Step 5: First exit `t_*` along `c` from `t_start = ϑ φ_start` toward `t_above = ϑ φ_above + 1`!
  let t_start : ℝ := ϑ φ_start
  let t_above : ℝ := ϑ φ_above + 1
  have ht_ord : t_start < t_above := by
    have h1 : ϑ φ_start < ϑ (φ_b + 2 * Real.pi) :=
      hϑ_strict hφ_start_mem ⟨hΦ_lt.le, le_rfl⟩ (by dsimp [φ_start, φ_cut2, φ_cut]; linarith [Real.pi_pos])
    have h2 : ϑ φ_a < ϑ φ_above :=
      hϑ_strict ⟨le_rfl, hΦ_lt.le⟩ hφ_above_mem (by dsimp [φ_above, φ_cut]; linarith [hφ_span, Real.pi_pos])
    linarith [hϑ_span]
  have hstart_in : X (c t_start) ∈ D_south := by
    rw [show c t_start = P_u φ_start from hc_eq_Pu φ_start hφ_start_mem]
    right
    have hY := hPu_Y φ_start hφ_start_mem
    have hproj_eq : spatialGraphProjection 0 1 (surfaceCartesianEquiv (X (P_u φ_start))) =
        (ρ_u φ_start : ℂ) * Complex.exp ((φ_cut + Real.pi / 8 : ℝ) * I) := by
      change spatialGraphProjection 0 1 (surfaceCartesianEquiv (coordinateToEuclidean (Y (P_u φ_start)))) = _
      rw [surfaceCartesian_toEuclidean, hY, spatialGraphProjection_otherHalfBandMap]
      congr 1
      have harg : (φ_start : ℂ) * I = ((φ_cut + Real.pi / 8 : ℝ) : ℂ) * I + (2 * Real.pi : ℂ) * I := by
        dsimp [φ_start, φ_cut2]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hproj_ne : spatialGraphProjection 0 1 (surfaceCartesianEquiv (X (P_u φ_start))) ≠ 0 := by
      rw [hproj_eq]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith [(hρu_mem φ_start hφ_start_mem).1, hR_pos]))
        (Complex.exp_ne_zero _)
    refine ⟨hproj_ne, ?_⟩
    rw [hproj_eq, hθ_eval (ρ_u φ_start) (φ_cut + Real.pi / 8)
      (by linarith [(hρu_mem φ_start hφ_start_mem).1, hR_pos])
      ⟨by linarith [Real.pi_pos], by dsimp [φ_cut2]; linarith [Real.pi_pos]⟩]
    have hx2 : X (P_u φ_start) 2 = h_bot (φ_cut + Real.pi / 8 + 2 * Real.pi) := by
      change Y (P_u φ_start) 2 = _
      rw [hY]; dsimp [otherHalfBandMap, h_bot]
      have : φ_start = φ_cut + Real.pi / 8 + 2 * Real.pi := by dsimp [φ_start, φ_cut2]; ring
      rw [this]
    rw [hx2]
    exact hbot_drop (φ_cut + Real.pi / 8)
      ⟨by dsimp [φ_cut]; linarith [hφ_span, Real.pi_pos], by dsimp [φ_cut]; linarith [Real.pi_pos]⟩
  have habove_out : X (c t_above) ∉ D_south := by
    rw [show c t_above = P_u φ_above from (hc_per (ϑ φ_above)).trans (hc_eq_Pu φ_above hφ_above_mem)]
    have hY := hPu_Y φ_above hφ_above_mem
    have hproj_eq : spatialGraphProjection 0 1 (surfaceCartesianEquiv (X (P_u φ_above))) =
        (ρ_u φ_above : ℂ) * Complex.exp ((φ_cut2 - Real.pi / 8 : ℝ) * I) := by
      change spatialGraphProjection 0 1 (surfaceCartesianEquiv (coordinateToEuclidean (Y (P_u φ_above)))) = _
      rw [surfaceCartesian_toEuclidean, hY, spatialGraphProjection_otherHalfBandMap]
      congr 1
      have harg : (φ_above : ℂ) * I = ((φ_cut2 - Real.pi / 8 : ℝ) : ℂ) * I - (2 * Real.pi : ℂ) * I := by
        dsimp [φ_above, φ_cut2]; push_cast; ring
      rw [harg, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    have hproj_ne : spatialGraphProjection 0 1 (surfaceCartesianEquiv (X (P_u φ_above))) ≠ 0 := by
      rw [hproj_eq]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith [(hρu_mem φ_above hφ_above_mem).1, hR_pos]))
        (Complex.exp_ne_zero _)
    rintro (⟨h0, _⟩ | ⟨-, hlt⟩)
    · exact hproj_ne h0
    · rw [hproj_eq, hθ_eval (ρ_u φ_above) (φ_cut2 - Real.pi / 8)
        (by linarith [(hρu_mem φ_above hφ_above_mem).1, hR_pos])
        ⟨by dsimp [φ_cut2]; linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩] at hlt
      have hx2 : X (P_u φ_above) 2 = h_bot φ_above := by
        change Y (P_u φ_above) 2 = _; rw [hY]; rfl
      rw [hx2] at hlt
      have hdrop := hbot_drop φ_above ⟨hφ_above_mem.1, by dsimp [φ_above, φ_cut]; linarith [Real.pi_pos]⟩
      have heq : φ_above + 2 * Real.pi = φ_cut2 - Real.pi / 8 := by dsimp [φ_above, φ_cut2]; ring
      rw [heq] at hdrop; linarith
  let E : Set ℝ := { t ∈ Icc t_start t_above | X (c t) ∉ D_south }
  have hE_ne : E.Nonempty := ⟨t_above, ⟨ht_ord.le, le_rfl⟩, habove_out⟩
  have hE_bdd : BddBelow E := ⟨t_start, fun _ ht => ht.1.1⟩
  let t_star : ℝ := sInf E
  have ht_star_lo : t_start ≤ t_star := le_csInf hE_ne fun _ ht => ht.1.1
  have ht_star_hi : t_star ≤ t_above := csInf_le hE_bdd ⟨⟨ht_ord.le, le_rfl⟩, habove_out⟩
  have hX_cont : Continuous (fun t => X (c t)) := (coordinateToEuclidean.continuous.comp embedded.continuous).comp hc_cont
  have ht_star_out : X (c t_star) ∉ D_south := by
    intro hmem
    have hsp : X (c t_star) ∈ sphere (0:𝔼) R_D := hSD_fr _ (hc_fr t_star)
    have hnhd := hX_cont.continuousAt.eventually (hDsouth_open _ ⟨hmem, hsp⟩)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hnhd
    obtain ⟨t, htE, ht_lt⟩ := exists_lt_of_csInf_lt hE_ne (show t_star < t_star + δ by linarith)
    have hdist : dist t t_star < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hE_bdd htE))]; linarith
    exact htE.2 (hδ hdist (hSD_fr _ (hc_fr t)))
  have ht_star_gt : t_start < t_star := lt_of_le_of_ne ht_star_lo (fun h => ht_star_out (h ▸ hstart_in))
  have hall_in : ∀ t ∈ Ico t_start t_star, X (c t) ∈ D_south := fun t ht => by
    by_contra hnot
    exact not_lt_of_ge (csInf_le hE_bdd ⟨⟨ht.1, ht.2.le.trans ht_star_hi⟩, hnot⟩) ht.2
  have hcl_D : X (c t_star) ∈ closure (D_south ∩ sphere (0:𝔼) R_D) := by
    rw [mem_closure_iff_seq_limit]
    let seq : ℕ → 𝔼 := fun n => X (c (t_star - (t_star - t_start) / ((n : ℝ) + 2)))
    refine ⟨seq, fun n => ⟨hall_in _ ?_, hSD_fr _ (hc_fr _)⟩, ?_⟩
    · have hgap : 0 < t_star - t_start := sub_pos.mpr ht_star_gt
      have hdiv_pos : 0 < (t_star - t_start) / ((n : ℝ) + 2) := div_pos hgap (by positivity)
      have hdiv_le : (t_star - t_start) / ((n : ℝ) + 2) ≤ t_star - t_start :=
        div_le_self hgap.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact ⟨by linarith, by linarith⟩
    · have h0 : Tendsto (fun n : ℕ => (t_star - t_start) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun n : ℕ => t_star - (t_star - t_start) / ((n : ℝ) + 2)) atTop (𝓝 t_star) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub h0
      exact hX_cont.continuousAt.tendsto.comp h1
  -- Every point of `c([t_start, t_star])` has `Y · 2 ≤ M_u`!
  have hY2_le_Mu : ∀ t ∈ Icc t_start t_star, Y (c t) 2 ≤ M_u := by
    intro t ht
    have hD_le : ∀ x ∈ D_south ∩ sphere (0:𝔼) R_D, x 2 ≤ M_u := by
      rintro x ⟨hxD, _⟩
      rcases hxD with ⟨-, hx2⟩ | ⟨-, hxlt⟩
      · linarith [hMu_nn]
      · exact hxlt.le.trans (abs_le.mp (hu_bound _ (hρu_in_dom _ (hθ_Phi _)))).2
    rcases ht.2.eq_or_lt with rfl | hlt
    · have hcl_le := (isClosed_le (EuclideanSpace.proj (2 : Fin 3)).continuous continuous_const).closure_subset_iff.mpr hD_le
      exact hcl_le hcl_D
    · exact hD_le _ ⟨hall_in t ⟨ht.1, hlt⟩, hSD_fr _ (hc_fr t)⟩
  -- Step 6: Identify `X (c t_star)` on the open meridian `J_bot°` at azimuth `φ_cut`!
  let x_exit : 𝔼 := X (c t_star)
  have hx_sp : x_exit ∈ sphere (0:𝔼) R_D := hSD_fr _ (hc_fr t_star)
  have hx_norm : ‖x_exit‖ = R_D := mem_sphere_zero_iff_norm.mp hx_sp
  let projExit : ℂ := spatialGraphProjection 0 1 (surfaceCartesianEquiv x_exit)
  have hprojExit_ne : projExit ≠ 0 := by
    intro h0
    have hx0 : x_exit 0 = 0 := by
      simpa [projExit, spatialGraphProjection, surfaceCartesianEquiv] using congrArg Complex.re h0
    have hx1 : x_exit 1 = 0 := by
      simpa [projExit, spatialGraphProjection, surfaceCartesianEquiv] using congrArg Complex.im h0
    have hsq : R_D ^ 2 = (x_exit 2) ^ 2 := by
      have h1 := hX_norm_sq (c t_star)
      change ‖x_exit‖ ^ 2 = (x_exit 0) ^ 2 + (x_exit 1) ^ 2 + (x_exit 2) ^ 2 at h1
      rw [hx_norm, hx0, hx1] at h1; linarith
    have hx2_le : x_exit 2 ≤ M_u := hY2_le_Mu t_star ⟨ht_star_gt.le, le_rfl⟩
    have hx2_neg : x_exit 2 < 0 := by nlinarith [hsq, hx2_le, hMu_lt, hMu_nn, hR_pos]
    exact ht_star_out (Or.inl ⟨h0, hx2_neg⟩)
  -- `c t_star` cannot lie on `P_u([φ_cut, φ_cut2])` by injectivity of `c`!
  have hnot_gammabot : ∀ φ ∈ Icc φ_cut φ_cut2, c t_star ≠ P_u φ := by
    intro φ hφ hEq
    have hφΦ : φ ∈ Φ := ⟨hφ_cut_mem.1.trans hφ.1, hφ.2.trans hφ_cut2_mem.2⟩
    have hEq' : c t_star = c (ϑ φ + 1) := by rw [hEq, hc_per, hc_eq_Pu φ hφΦ]
    have hlo1 : ϑ φ_above < ϑ φ :=
      hϑ_strict hφ_above_mem hφΦ (by dsimp [φ_above]; linarith [hφ.1, Real.pi_pos])
    have hhi1 : ϑ φ < ϑ φ_start :=
      hϑ_strict hφΦ hφ_start_mem (by dsimp [φ_start]; linarith [hφ.2, Real.pi_pos])
    have hlt1 : |t_star - (ϑ φ + 1)| < 1 := by
      rw [abs_lt]; exact ⟨by linarith [ht_star_gt, hhi1], by linarith [ht_star_hi, hlo1]⟩
    have heq_t := hc_inj t_star (ϑ φ + 1) hlt1 hEq'
    linarith [ht_star_hi, hlo1]
  -- If `θ_cut projExit < φ_cut2`, continuity of `θ_cut` gives `x_exit 2 = h_bot θ`, hence `c t_star = P_u θ`, contradiction!
  have hθ_eq_cut2 : θ_cut projExit = φ_cut2 := by
    by_contra hne
    have hlt : θ_cut projExit < φ_cut2 := lt_of_le_of_ne (hθ_range projExit).2 hne
    let θ := θ_cut projExit
    have hθ_Icc : θ ∈ Icc φ_cut φ_cut2 := ⟨(hθ_range projExit).1.le, (hθ_range projExit).2⟩
    have hθ_Φ : θ ∈ Φ := hθ_Phi projExit
    have hslit : projExit * e_rot ∈ slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      by_contra hnot; push Not at hnot
      have hne0 : projExit * e_rot ≠ 0 := mul_ne_zero hprojExit_ne (Complex.exp_ne_zero _)
      have harg_pi := Complex.arg_eq_pi_iff.mpr ⟨lt_of_le_of_ne hnot.1 (fun h0 => hne0 (Complex.ext h0 hnot.2)), hnot.2⟩
      dsimp [θ_cut, φ_cut2] at hlt; linarith
    have hprojH_cont : Continuous (fun y : 𝔼 => spatialGraphProjection 0 1 (surfaceCartesianEquiv y)) :=
      (spatialGraphProjection 0 1).continuous.comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous
    have hrot_c : ContinuousAt (fun y : 𝔼 => spatialGraphProjection 0 1 (surfaceCartesianEquiv y) * e_rot) x_exit :=
      hprojH_cont.continuousAt.mul continuousAt_const
    have hθc : ContinuousAt (fun y : 𝔼 => θ_cut (spatialGraphProjection 0 1 (surfaceCartesianEquiv y))) x_exit :=
      continuousAt_const.add
        (ContinuousAt.comp (g := Complex.arg)
          (f := fun y : 𝔼 => spatialGraphProjection 0 1 (surfaceCartesianEquiv y) * e_rot)
          (Complex.continuousAt_arg hslit) hrot_c)
    have hbot_c : ContinuousAt (fun y : 𝔼 => h_bot (θ_cut (spatialGraphProjection 0 1 (surfaceCartesianEquiv y)))) x_exit :=
      ContinuousAt.comp (g := h_bot)
        (f := fun y : 𝔼 => θ_cut (spatialGraphProjection 0 1 (surfaceCartesianEquiv y)))
        (hbot_cont.continuousAt (Icc_mem_nhds (hφ_cut_mem.1.trans_lt (hθ_range projExit).1)
          (hlt.trans_le hφ_cut2_mem.2))) hθc
    have hx2_le : x_exit 2 ≤ h_bot θ := by
      by_contra hgt; push Not at hgt
      have hev1 : ∀ᶠ y in 𝓝 x_exit, spatialGraphProjection 0 1 (surfaceCartesianEquiv y) ≠ 0 :=
        hprojH_cont.continuousAt.eventually (isOpen_ne.mem_nhds hprojExit_ne)
      have hev2 : ∀ᶠ y in 𝓝 x_exit,
          h_bot (θ_cut (spatialGraphProjection 0 1 (surfaceCartesianEquiv y))) - y 2 < 0 :=
        (hbot_c.sub (EuclideanSpace.proj (2 : Fin 3)).continuous.continuousAt).eventually
          (gt_mem_nhds (show h_bot (θ_cut projExit) - (EuclideanSpace.proj (2 : Fin 3)) x_exit < 0 from by
            change h_bot θ - x_exit 2 < 0; linarith))
      obtain ⟨y, ⟨hy1, hy2⟩, hyD, _⟩ := mem_closure_iff_nhds.mp hcl_D _ (hev1.and hev2)
      rcases hyD with ⟨h0, _⟩ | ⟨-, hlt'⟩
      · exact hy1 h0
      · linarith
    have hx2_ge : h_bot θ ≤ x_exit 2 := by
      by_contra hlt'; push Not at hlt'; exact ht_star_out (Or.inr ⟨hprojExit_ne, hlt'⟩)
    have hx2_eq : x_exit 2 = h_bot θ := le_antisymm hx2_le hx2_ge
    have hρ_eq : ‖projExit‖ = ρ_u θ := by
      have h1 : ‖projExit‖ ^ 2 + (x_exit 2) ^ 2 = R_D ^ 2 := by
        have hsq := hX_norm_sq (c t_star)
        have hprojHsq : ‖projExit‖ ^ 2 = (x_exit 0) ^ 2 + (x_exit 1) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp [projExit, spatialGraphProjection, surfaceCartesianEquiv, sq]
        change ‖x_exit‖ ^ 2 = (x_exit 0) ^ 2 + (x_exit 1) ^ 2 + (x_exit 2) ^ 2 at hsq
        rw [hx_norm] at hsq; linarith
      have h2 := hρu_eq θ hθ_Φ
      rw [hx2_eq] at h1
      exact (sq_eq_sq₀ (norm_nonneg _) (by linarith [(hρu_mem θ hθ_Φ).1, hR_pos])).mp (by linarith)
    have hY_eq : Y (c t_star) = Y (P_u θ) := by
      rw [hPu_Y θ hθ_Φ]
      have hpol : projExit = (ρ_u θ : ℂ) * Complex.exp ((θ : ℂ) * I) := by
        simpa only [hρ_eq] using hθ_exp projExit hprojExit_ne
      ext i; fin_cases i
      · have hre := congrArg Complex.re hpol
        simpa [projExit, spatialGraphProjection, surfaceCartesianEquiv, otherHalfBandMap, x_exit, X,
          Complex.exp_ofReal_mul_I_re] using hre
      · have him := congrArg Complex.im hpol
        simpa [projExit, spatialGraphProjection, surfaceCartesianEquiv, otherHalfBandMap, x_exit, X,
          Complex.exp_ofReal_mul_I_im] using him
      · exact hx2_eq
    exact hnot_gammabot θ hθ_Icc (embedded.injective hY_eq)
  -- Therefore `projExit` has azimuth `φ_cut`, and `h_bot φ_cut2 ≤ x_exit 2 ≤ h_bot φ_cut`, both strict since `c t_star ≠ P_u φ_cut, P_u φ_cut2`!
  have hx2_ge_bot : h_bot φ_cut2 ≤ x_exit 2 := by
    by_contra hlt; push Not at hlt
    exact ht_star_out (Or.inr ⟨hprojExit_ne, by rwa [hθ_eq_cut2]⟩)
  have hx2_le_top : x_exit 2 ≤ h_bot φ_cut := by
    by_contra hgt; push Not at hgt
    have hbot_lt_top := hbot_drop φ_cut ⟨hφ_cut_mem.1, by dsimp [φ_cut]; linarith [Real.pi_pos]⟩
    let εh : ℝ := (x_exit 2 - h_bot φ_cut) / 3
    have hεh_pos : 0 < εh := by dsimp [εh]; linarith
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hbot_cont φ_cut hφ_cut_mem).eventually (ball_mem_nhds _ hεh_pos))
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hbot_cont φ_cut2 hφ_cut2_mem).eventually (ball_mem_nhds _ hεh_pos))
    let δθ : ℝ := min (min δ₁ δ₂) (Real.pi / 4)
    have hδθ_pos : 0 < δθ := lt_min (lt_min hδ₁_pos hδ₂_pos) (by positivity)
    have hδθ_lt : δθ < Real.pi / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
    have hprojH_cont : Continuous (fun y : 𝔼 => spatialGraphProjection 0 1 (surfaceCartesianEquiv y)) :=
      (spatialGraphProjection 0 1).continuous.comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous
    have harg_pi : Complex.arg (projExit * e_rot) = Real.pi := by
      dsimp [θ_cut, φ_cut2] at hθ_eq_cut2; linarith
    have hre_neg : (projExit * e_rot).re < 0 := (Complex.arg_eq_pi_iff.mp harg_pi).1
    have him_zero : (projExit * e_rot).im = 0 := (Complex.arg_eq_pi_iff.mp harg_pi).2
    have hrot_cont : ContinuousAt (fun y : 𝔼 => spatialGraphProjection 0 1 (surfaceCartesianEquiv y) * e_rot) x_exit :=
      hprojH_cont.continuousAt.mul continuousAt_const
    have htan_pos : 0 < Real.tan δθ := Real.tan_pos_of_pos_of_lt_pi_div_two hδθ_pos hδθ_lt
    have hη_pos : 0 < (-(projExit * e_rot).re / 2) * Real.tan δθ := mul_pos (by linarith) htan_pos
    have hev : ∀ᶠ y in 𝓝 x_exit,
        x_exit 2 - εh < y 2 ∧
        (spatialGraphProjection 0 1 (surfaceCartesianEquiv y) * e_rot).re < (projExit * e_rot).re / 2 ∧
        |(spatialGraphProjection 0 1 (surfaceCartesianEquiv y) * e_rot).im| <
          (-(projExit * e_rot).re / 2) * Real.tan δθ :=
      (((EuclideanSpace.proj (2 : Fin 3)).continuous.continuousAt).eventually
          (lt_mem_nhds (show x_exit 2 - εh < (EuclideanSpace.proj (2 : Fin 3)) x_exit from by
            change x_exit 2 - εh < x_exit 2; linarith))).and
        (((Complex.continuous_re.continuousAt.comp hrot_cont).eventually
            (gt_mem_nhds (show (projExit * e_rot).re < (projExit * e_rot).re / 2 by linarith))).and
          (((Complex.continuous_im.continuousAt.comp hrot_cont).abs).eventually
            (gt_mem_nhds (show |(projExit * e_rot).im| < (-(projExit * e_rot).re / 2) * Real.tan δθ by
              rw [him_zero, abs_zero]; exact hη_pos))))
    obtain ⟨y, ⟨hy2, hyre, hyim⟩, hyD, _⟩ := mem_closure_iff_nhds.mp hcl_D _ hev
    let projHy := spatialGraphProjection 0 1 (surfaceCartesianEquiv y)
    have hprojHy_ne : projHy ≠ 0 := fun h0 => by
      change (projHy * e_rot).re < _ at hyre; rw [h0, zero_mul, zero_re] at hyre; linarith
    rcases hyD with ⟨h0, _⟩ | ⟨-, hlt⟩
    · exact hprojHy_ne h0
    · have hw_re : (projHy * e_rot).re < 0 := by dsimp [projHy]; linarith
      have hw_im : |(projHy * e_rot).im| < (-(projHy * e_rot).re) * Real.tan δθ := by
        have h1 : -(projExit * e_rot).re / 2 < -(projHy * e_rot).re := by dsimp [projHy]; linarith
        nlinarith [hyim, h1, htan_pos]
      rcases southCap_arg_near_neg_real hδθ_pos hδθ_lt hw_re hw_im with harg_hi | harg_lo
      · have hdist2 : dist (θ_cut projHy) φ_cut2 < δ₂ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hθ_range projHy).2)]
          have hle2 : δθ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
          dsimp [θ_cut, φ_cut2] at *; linarith [harg_hi, hle2]
        have hclose := (abs_lt.mp (by simpa [Real.dist_eq] using mem_ball.mp (hδ₂ ⟨hdist2, hθ_Phi projHy⟩))).2
        change y 2 < h_bot (θ_cut projHy) at hlt
        dsimp [εh] at hy2 hclose
        linarith
      · have hdist1 : dist (θ_cut projHy) φ_cut < δ₁ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hθ_range projHy).1)]
          have hle1 : δθ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
          dsimp [θ_cut] at *; linarith [harg_lo, hle1]
        have hclose := (abs_lt.mp (by simpa [Real.dist_eq] using mem_ball.mp (hδ₁ ⟨hdist1, hθ_Phi projHy⟩))).2
        change y 2 < h_bot (θ_cut projHy) at hlt
        dsimp [εh] at hy2 hclose
        linarith
  -- Strict inequalities `h_bot φ_cut2 < x_exit 2 < h_bot φ_cut` since `c t_star ≠ P_u φ_cut, P_u φ_cut2`!
  let ρ_exit : ℝ := ‖projExit‖
  let z_exit : ℝ := x_exit 2
  have hρz_sp : ρ_exit ^ 2 + z_exit ^ 2 = R_D ^ 2 := by
    have hsq := hX_norm_sq (c t_star)
    have hprojHsq : ρ_exit ^ 2 = (x_exit 0) ^ 2 + (x_exit 1) ^ 2 := by
      dsimp [ρ_exit]; rw [Complex.sq_norm, Complex.normSq_apply]
      simp [projExit, spatialGraphProjection, surfaceCartesianEquiv, sq]
    change ‖x_exit‖ ^ 2 = (x_exit 0) ^ 2 + (x_exit 1) ^ 2 + (x_exit 2) ^ 2 at hsq
    rw [hx_norm] at hsq; linarith
  have hz_abs : |z_exit| ≤ M_u := by
    have h1 := abs_le.mp (hu_bound _ (hρu_in_dom _ hφ_cut2_mem))
    have h2 := abs_le.mp (hu_bound _ (hρu_in_dom _ hφ_cut_mem))
    exact abs_le.mpr ⟨by linarith [h1.1, hx2_ge_bot], by linarith [h2.2, hx2_le_top]⟩
  have hρ_exit_mem : ρ_exit ∈ Ioo (R_D / 2) r_out := by
    have h1 : (R_D / 2) ^ 2 < ρ_exit ^ 2 := by
      have h2 := abs_le.mp hz_abs; nlinarith [hρz_sp, h2.1, h2.2, hMu_lt, hMu_nn, hR_pos]
    have h2 : ρ_exit ^ 2 < r_out ^ 2 := by nlinarith [hρz_sp, sq_nonneg z_exit, hR_lt_out, hR_pos]
    exact ⟨by nlinarith [norm_nonneg projExit, hR_pos], by nlinarith [norm_nonneg projExit, hR_lt_out, hR_pos]⟩
  have hY_exit : Y (c t_star) = otherHalfBandMap (ρ_exit, φ_cut, z_exit) := by
    have hpol := hθ_exp projExit hprojExit_ne
    rw [hθ_eq_cut2] at hpol
    have hexp2 : Complex.exp ((φ_cut2 : ℂ) * I) = Complex.exp ((φ_cut : ℂ) * I) := by
      dsimp [φ_cut2]; push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp2] at hpol
    ext i; fin_cases i
    · have hre := congrArg Complex.re hpol
      simpa [projExit, ρ_exit, spatialGraphProjection, surfaceCartesianEquiv, otherHalfBandMap, x_exit, X,
        Complex.exp_ofReal_mul_I_re] using hre
    · have him := congrArg Complex.im hpol
      simpa [projExit, ρ_exit, spatialGraphProjection, surfaceCartesianEquiv, otherHalfBandMap, x_exit, X,
        Complex.exp_ofReal_mul_I_im] using him
    · rfl
  have hz_gt_bot : h_bot φ_cut2 < z_exit := lt_of_le_of_ne hx2_ge_bot fun heq => by
    have hρeq : ρ_exit = ρ_u φ_cut2 :=
      (sq_eq_sq₀ (by linarith [hρ_exit_mem.1, hR_pos]) (by linarith [(hρu_mem _ hφ_cut2_mem).1, hR_pos])).mp
        (by
          have hsq1 := hρu_eq _ hφ_cut2_mem
          have hzeq : z_exit = u (ρ_u φ_cut2, φ_cut2) := heq.symm
          rw [hzeq] at hρz_sp
          linarith [hρz_sp, hsq1])
    apply hnot_gammabot φ_cut2 ⟨by dsimp [φ_cut2]; linarith [Real.pi_pos], le_rfl⟩
    apply embedded.injective
    rw [hY_exit, hPu_Y _ hφ_cut2_mem, hρeq, ← heq]
    ext i; fin_cases i
    · simp [otherHalfBandMap, φ_cut2, Real.cos_add_two_pi]
    · simp [otherHalfBandMap, φ_cut2, Real.sin_add_two_pi]
    · rfl
  have hz_lt_top : z_exit < h_bot φ_cut := lt_of_le_of_ne hx2_le_top fun heq => by
    have hρeq : ρ_exit = ρ_u φ_cut :=
      (sq_eq_sq₀ (by linarith [hρ_exit_mem.1, hR_pos]) (by linarith [(hρu_mem _ hφ_cut_mem).1, hR_pos])).mp
        (by
          have hsq1 := hρu_eq _ hφ_cut_mem
          have hzeq : z_exit = u (ρ_u φ_cut, φ_cut) := heq
          rw [hzeq] at hρz_sp
          linarith [hρz_sp, hsq1])
    apply hnot_gammabot φ_cut ⟨le_rfl, by dsimp [φ_cut2]; linarith [Real.pi_pos]⟩
    apply embedded.injective
    rw [hY_exit, hPu_Y _ hφ_cut_mem, hρeq, heq]
  -- Contraction `199/200` converts `h_bot φ_cut2 < z_exit < h_bot φ_cut` into `u(ρ_exit, φ_cut2) < z_exit < u(ρ_exit, φ_cut)`!
  have hz_above_u : u (ρ_exit, φ_cut + 2 * Real.pi) < z_exit := by
    have hcon := southCap_radius_contraction hR_pos hMu_lt (hρu_mem _ hφ_cut2_mem).1 hρ_exit_mem.1
      (hu_bound _ (hρu_in_dom _ hφ_cut2_mem)) hz_abs (hρu_eq _ hφ_cut2_mem) hρz_sp
    have hlip := hu_lip_r φ_cut2 hφ_cut2_mem ρ_exit ⟨by linarith [hr_in_lt, hρ_exit_mem.1], hρ_exit_mem.2.le⟩
      (ρ_u φ_cut2) (hρu_in_dom _ hφ_cut2_mem).1
    have h1 := (abs_le.mp hlip).2
    have h2 : |z_exit - h_bot φ_cut2| = z_exit - h_bot φ_cut2 := abs_of_pos (sub_pos.mpr hz_gt_bot)
    dsimp [φ_cut2, h_bot] at h1 hcon h2 hz_gt_bot ⊢
    nlinarith [h1, hcon, h2, hz_gt_bot]
  have hz_below_u : z_exit < u (ρ_exit, φ_cut) := by
    have hcon := southCap_radius_contraction hR_pos hMu_lt (hρu_mem _ hφ_cut_mem).1 hρ_exit_mem.1
      (hu_bound _ (hρu_in_dom _ hφ_cut_mem)) hz_abs (hρu_eq _ hφ_cut_mem) hρz_sp
    have hlip := hu_lip_r φ_cut hφ_cut_mem ρ_exit ⟨by linarith [hr_in_lt, hρ_exit_mem.1], hρ_exit_mem.2.le⟩
      (ρ_u φ_cut) (hρu_in_dom _ hφ_cut_mem).1
    have h1 := (abs_le.mp hlip).1
    have h2 : |z_exit - h_bot φ_cut| = h_bot φ_cut - z_exit := by
      rw [abs_of_neg (sub_neg.mpr hz_lt_top)]; ring
    dsimp [h_bot] at h1 hcon h2 hz_lt_top ⊢
    nlinarith [h1, hcon, h2, hz_lt_top]
  -- Reparameterize `t ∈ [0, 1]` linearly onto `[t_start, t_star]`.
  let τ : ℝ → closedBall (0:ℂ) 1 := fun s => z_c (t_start + s * (t_star - t_start))
  refine ⟨ρ_u φ_start, ρ_exit, z_exit, τ, hρu_mem φ_start hφ_start_mem, hρ_exit_mem,
    hz_above_u, hz_below_u, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hzc_cont.comp (continuous_const.add (continuous_id.mul continuous_const))).continuousOn
  · intro s _; exact hzc_norm _
  · change c (t_start + 0 * (t_star - t_start)) = αU (ρ_u φ_start, φ_b + 15 * Real.pi / 8)
    rw [zero_mul, add_zero]
    have h1 : c t_start = P_u φ_start := hc_eq_Pu φ_start hφ_start_mem
    have h2 : φ_start = φ_b + 15 * Real.pi / 8 := by dsimp [φ_start, φ_cut2, φ_cut]; ring
    rw [h1]; dsimp [P_u]; rw [h2]
  · change Y (c (t_start + 1 * (t_star - t_start))) = _
    rw [one_mul, add_sub_cancel]
    exact hY_exit
  · intro s hs
    change Y (c (t_start + s * (t_star - t_start))) 2 ≤ M_u
    exact hY2_le_Mu _ ⟨by nlinarith [hs.1, ht_star_gt], by nlinarith [hs.2, ht_star_gt]⟩

end TwoAxisHelicoid
