import TwoAxisHelicoid.CM1LemmaI011Half

/-!
# CM I Lemma I.0.11 & Prop I.0.16 Step 1 (Universal Half-Space Turn Lemma)

Exports `cm1_halfspace_turn_step` on top of `TwoAxisHelicoid.CM1LemmaI011Half`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### 4. Universal inductive half-space turn lemma (`cm1_halfspace_turn_step`) -/

/-- **Universal inductive half-space turn lemma**:
given `x₀, y₀ ∈ B_r(p₀) ∩ U` in distinct components of `B_B(p₀) ∩ U` joined by `γ_prev` inside
`{⟨Z q - p₀, e⟩ ≤ B / 5}` (where `p₀ 2 = 0`, `e 2 = 0`, `‖X e‖ = 1`), extending along
`[p₀, p₀ + L • e]` (`2 * B ≤ L`) via `catenoid_monotone_corollary_A10` at scale `B / 32` yields
`x₁, y₁ ∈ B_r(p₀ + L • e) ∩ U` and paths `ν₁, ν₂` in the `(B / 8)`-tube of `[p₀, p₀ + L • e]`
such that `x₁, y₁` lie in distinct components of `{q ∈ U | 3 * B / 5 < ⟨Z q - p₀, e⟩}`
(and hence in distinct components of `B_B(p₀ + L • e) ∩ U`). -/
theorem cm1_halfspace_turn_step
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Z : M → Fin 3 → ℝ} (continuousZ : Continuous Z)
    (regular : ∀ q, RegularImmersionChart Z (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Z ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {U : Set M} (hUopen : IsOpen U) (Φ : ℂ ≃ₜ (⟨U, hUopen⟩ : TopologicalSpace.Opens M))
    {K : Set M} (compactK : IsCompact K) (hKU : interior K = U)
    {χ : Schoenflies.Plane → M} (parameter : IsOpenEmbedding χ) (image : range χ = U)
    {r B : ℝ} (hr : 0 < r) (hgap : 64 * r < B)
    (thinZ : ∀ q ∈ U, |Z q 2| ≤ r / 200)
    {p₀ e : Fin 3 → ℝ} (hp0_2 : p₀ 2 = 0) (he_2 : e 2 = 0) (he_unit : ‖coordinateToEuclidean e‖ = 1)
    {L : ℝ} (hL : 2 * B ≤ L)
    (edge_seg : ∀ u ∈ segment ℝ p₀ (p₀ + L • e),
      ∀ q ∈ frontier K, B / 8 < ‖coordinateToEuclidean (Z q - u)‖)
    {x₀ y₀ : (⟨U, hUopen⟩ : TopologicalSpace.Opens M)}
    (hx₀_near : ‖coordinateToEuclidean (Z x₀.1 - p₀)‖ < r)
    (hy₀_near : ‖coordinateToEuclidean (Z y₀.1 - p₀)‖ < r)
    (hxy₀_sep :
      connectedComponentIn {q : (⟨U, hUopen⟩ : TopologicalSpace.Opens M) |
        ‖coordinateToEuclidean (Z q.1 - p₀)‖ < B} x₀ ≠
      connectedComponentIn {q : (⟨U, hUopen⟩ : TopologicalSpace.Opens M) |
        ‖coordinateToEuclidean (Z q.1 - p₀)‖ < B} y₀)
    (γ_prev : Path x₀ y₀)
    (hprev : ∀ t, ⟪coordinateToEuclidean (Z (γ_prev t).1 - p₀), coordinateToEuclidean e⟫ ≤ B / 5) :
    let V : TopologicalSpace.Opens M := ⟨U, hUopen⟩
    let p₁ : Fin 3 → ℝ := p₀ + L • e
    ∃ (x₁ y₁ : V) (ν₁ : Path x₀ x₁) (ν₂ : Path y₀ y₁),
      ‖coordinateToEuclidean (Z x₁.1 - p₁)‖ < r ∧
      ‖coordinateToEuclidean (Z y₁.1 - p₁)‖ < r ∧
      (∀ t, ∃ u ∈ segment ℝ p₀ p₁, ‖coordinateToEuclidean (Z (ν₁ t).1 - u)‖ < B / 8) ∧
      (∀ t, ∃ u ∈ segment ℝ p₀ p₁, ‖coordinateToEuclidean (Z (ν₂ t).1 - u)‖ < B / 8) ∧
      catenoid_monotone_tight (fun x : V => coordinateToEuclidean (Z x.1)) (range ν₁) (B / 8) ∧
      catenoid_monotone_tight (fun x : V => coordinateToEuclidean (Z x.1)) (range ν₂) (B / 8) ∧
      connectedComponentIn {q : V | 3 * B / 5 < ⟪coordinateToEuclidean (Z q.1 - p₀), coordinateToEuclidean e⟫} x₁ ≠
        connectedComponentIn {q : V | 3 * B / 5 < ⟪coordinateToEuclidean (Z q.1 - p₀), coordinateToEuclidean e⟫} y₁ ∧
      connectedComponentIn {q : V | ‖coordinateToEuclidean (Z q.1 - p₁)‖ < B} x₁ ≠
        connectedComponentIn {q : V | ‖coordinateToEuclidean (Z q.1 - p₁)‖ < B} y₁ := by
  intro V p₁
  have hB : 0 < B := by linarith
  have hp1_2 : p₁ 2 = 0 := by simp [p₁, hp0_2, he_2]
  obtain ⟨x₁, ν₁, hx₁_near, hν₁_tube, hν₁_tight⟩ :=
    cm1_catenoid_segment_in_V continuousZ regular minimal hUopen compactK hKU parameter image
      hr hgap thinZ hp0_2 hp1_2 edge_seg (a := x₀) hx₀_near
  obtain ⟨y₁, ν₂, hy₁_near, hν₂_tube, hν₂_tight⟩ :=
    cm1_catenoid_segment_in_V continuousZ regular minimal hUopen compactK hKU parameter image
      hr hgap thinZ hp0_2 hp1_2 edge_seg (a := y₀) hy₀_near
  -- Orthonormal horizontal partner `e_perp = ![-e 1, e 0, 0]`.
  let e_perp : Fin 3 → ℝ := ![-e 1, e 0, 0]
  have he_sq : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) he_unit
    rw [EuclideanSpace.norm_sq_eq] at h
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at h
    change e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2 = 1 ^ 2 at h
    rw [he_2] at h; linarith
  have hep_unit : ‖coordinateToEuclidean e_perp‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change √((-e 1) ^ 2 + e 0 ^ 2 + (0 : ℝ) ^ 2) = 1
    have : (-e 1) ^ 2 + e 0 ^ 2 + (0 : ℝ) ^ 2 = 1 := by linarith [neg_sq (e 1)]
    rw [this, Real.sqrt_one]
  have hinner_eq : ∀ v : Fin 3 → ℝ,
      ⟪coordinateToEuclidean v, coordinateToEuclidean e⟫ = v 0 * e 0 + v 1 * e 1 := fun v => by
    rw [PiLp.inner_apply]; simp [Fin.sum_univ_three, he_2]; ring
  have hinner_perp : ∀ v : Fin 3 → ℝ,
      ⟪coordinateToEuclidean v, coordinateToEuclidean e_perp⟫ = -v 0 * e 1 + v 1 * e 0 := fun v => by
    rw [PiLp.inner_apply]; simp [Fin.sum_univ_three, e_perp]; ring
  have hpyth : ∀ v : Fin 3 → ℝ,
      ‖coordinateToEuclidean v‖ ^ 2 =
        ⟪coordinateToEuclidean v, coordinateToEuclidean e⟫ ^ 2 +
        ⟪coordinateToEuclidean v, coordinateToEuclidean e_perp⟫ ^ 2 + (v 2) ^ 2 := fun v => by
    rw [EuclideanSpace.norm_sq_eq, hinner_eq, hinner_perp]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 = _
    linear_combination (-(v 0) ^ 2 - (v 1) ^ 2) * he_sq
  have hperp_le : ∀ v : Fin 3 → ℝ,
      |⟪coordinateToEuclidean v, coordinateToEuclidean e_perp⟫| ≤ ‖coordinateToEuclidean v‖ := fun v => by
    have h := abs_real_inner_le_norm (coordinateToEuclidean v) (coordinateToEuclidean e_perp)
    rwa [hep_unit, mul_one] at h
  have he_le : ∀ v : Fin 3 → ℝ,
      |⟪coordinateToEuclidean v, coordinateToEuclidean e⟫| ≤ ‖coordinateToEuclidean v‖ := fun v => by
    have h := abs_real_inner_le_norm (coordinateToEuclidean v) (coordinateToEuclidean e)
    rwa [he_unit, mul_one] at h
  -- On the `(B/8)`-tube of `[p₀, p₁]`, `|⟨q - p₀, e_perp⟩| < B / 8` and `|q 2| < B / 8`.
  have htube_perp : ∀ q : Fin 3 → ℝ,
      (∃ u ∈ segment ℝ p₀ p₁, ‖coordinateToEuclidean (q - u)‖ < B / 8) →
      |⟪coordinateToEuclidean (q - p₀), coordinateToEuclidean e_perp⟫| < B / 8 ∧ |q 2| < B / 8 := by
    rintro q ⟨u, ⟨s, t, hs, ht, hst, rfl⟩, hlt⟩
    have hu_sub : (s • p₀ + t • p₁) - p₀ = (t * L) • e := by
      ext i; simp only [p₁, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have : s + t = 1 := hst
      linear_combination (p₀ i) * this
    have hu_perp : ⟪coordinateToEuclidean ((s • p₀ + t • p₁) - p₀), coordinateToEuclidean e_perp⟫ = 0 := by
      rw [hu_sub, hinner_perp]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    have hu_2 : (s • p₀ + t • p₁) 2 = 0 := by simp [hp0_2, hp1_2]
    have hq_perp : ⟪coordinateToEuclidean (q - p₀), coordinateToEuclidean e_perp⟫ =
        ⟪coordinateToEuclidean (q - (s • p₀ + t • p₁)), coordinateToEuclidean e_perp⟫ := by
      rw [show q - p₀ = (q - (s • p₀ + t • p₁)) + ((s • p₀ + t • p₁) - p₀) by abel,
        map_add, inner_add_left, hu_perp, add_zero]
    have hq2 : |q 2| ≤ ‖coordinateToEuclidean (q - (s • p₀ + t • p₁))‖ := by
      have h2 := PiLp.norm_apply_le (coordinateToEuclidean (q - (s • p₀ + t • p₁))) 2
      change |q 2 - (s • p₀ + t • p₁) 2| ≤ ‖coordinateToEuclidean (q - (s • p₀ + t • p₁))‖ at h2
      rwa [hu_2, sub_zero] at h2
    exact ⟨hq_perp ▸ (hperp_le _).trans_lt hlt, hq2.trans_lt hlt⟩
  let H_next : Set V := {q : V | 3 * B / 5 < ⟪coordinateToEuclidean (Z q.1 - p₀), coordinateToEuclidean e⟫}
  have hHnext_open : IsOpen H_next :=
    isOpen_lt continuous_const (Continuous.inner
      (coordinateToEuclidean.continuous.comp ((continuousZ.comp continuous_subtype_val).sub continuous_const))
      continuous_const)
  have hsub_ball : {q : V | ‖coordinateToEuclidean (Z q.1 - p₁)‖ < B} ⊆ H_next := fun q hq => by
    show 3 * B / 5 < ⟪coordinateToEuclidean (Z q.1 - p₀), coordinateToEuclidean e⟫
    have h1 : ⟪coordinateToEuclidean (Z q.1 - p₀), coordinateToEuclidean e⟫ =
        L + ⟪coordinateToEuclidean (Z q.1 - p₁), coordinateToEuclidean e⟫ := by
      rw [show Z q.1 - p₀ = (L • e) + (Z q.1 - p₁) by simp [p₁]; abel, map_add, map_smul,
        inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he_unit, one_pow, mul_one]
    have h2 := (he_le (Z q.1 - p₁)).trans hq.le
    linarith [(abs_le.mp h2).1]
  have hx₁_H : x₁ ∈ H_next := hsub_ball (hx₁_near.trans (by linarith))
  have hy₁_H : y₁ ∈ H_next := hsub_ball (hy₁_near.trans (by linarith))
  have hnot_joined : ¬ JoinedIn H_next x₁ y₁ := by
    rintro ⟨η, hη⟩
    let ℓ : ℝ → V := cm1Loop4 ν₁.symm γ_prev ν₂ η.symm
    let f : V → ℝ := fun q => ⟪coordinateToEuclidean (Z q.1 - p₀), coordinateToEuclidean e⟫
    have hf_cont : Continuous f := Continuous.inner
      (coordinateToEuclidean.continuous.comp ((continuousZ.comp continuous_subtype_val).sub continuous_const))
      continuous_const
    let O_p0 : Set V := {q : V | ‖coordinateToEuclidean (Z q.1 - p₀)‖ < B}
    have hlevel_in_O : ∀ {a_pt b_pt : V} (ν : Path a_pt b_pt),
        ‖coordinateToEuclidean (Z a_pt.1 - p₀)‖ < r →
        (∀ t, ∃ u ∈ segment ℝ p₀ p₁, ‖coordinateToEuclidean (Z (ν t).1 - u)‖ < B / 8) →
        catenoid_monotone_tight (fun x : V => coordinateToEuclidean (Z x.1)) (range ν) (B / 8) →
        ∀ q ∈ range ν, f q = 2 * B / 5 → q ∈ connectedComponentIn O_p0 a_pt := by
      intro a_pt b_pt ν ha_near hν_tube hν_tight q ⟨τ, hqτ⟩ hfq
      subst hqτ
      obtain ⟨hperp_lt, h2_lt⟩ := htube_perp (Z (ν τ).1) (hν_tube τ)
      have hdist_p0 : ‖coordinateToEuclidean (Z (ν τ).1 - p₀)‖ < 45 * B / 100 := by
        have hsq : ‖coordinateToEuclidean (Z (ν τ).1 - p₀)‖ ^ 2 < (45 * B / 100) ^ 2 := by
          rw [hpyth]
          have hf_eq : ⟪coordinateToEuclidean (Z (ν τ).1 - p₀), coordinateToEuclidean e⟫ = 2 * B / 5 := hfq
          rw [hf_eq]
          have h1 : ⟪coordinateToEuclidean (Z (ν τ).1 - p₀), coordinateToEuclidean e_perp⟫ ^ 2 ≤ (B / 8) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hperp_lt.le 2
          have h2 : ((Z (ν τ).1 - p₀) 2) ^ 2 ≤ (B / 8) ^ 2 := by
            change (Z (ν τ).1 2 - p₀ 2) ^ 2 ≤ (B / 8) ^ 2
            rw [hp0_2, sub_zero, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2_lt.le 2
          nlinarith
        nlinarith [norm_nonneg (coordinateToEuclidean (Z (ν τ).1 - p₀))]
      have hdist_a : dist (coordinateToEuclidean (Z (ν τ).1)) (coordinateToEuclidean (Z a_pt.1)) < 47 * B / 100 := by
        rw [dist_eq_norm, ← map_sub]
        have htri : ‖coordinateToEuclidean (Z (ν τ).1 - Z a_pt.1)‖ ≤
            ‖coordinateToEuclidean (Z (ν τ).1 - p₀)‖ + ‖coordinateToEuclidean (Z a_pt.1 - p₀)‖ := by
          rw [show Z (ν τ).1 - Z a_pt.1 = (Z (ν τ).1 - p₀) - (Z a_pt.1 - p₀) by abel, map_sub]
          exact norm_sub_le _ _
        linarith
      have htight := hν_tight a_pt ⟨0, ν.source⟩ (ν τ) (mem_range_self τ)
      refine connectedComponentIn_mono a_pt ?_ htight
      intro w ⟨_, hwball⟩
      show ‖coordinateToEuclidean (Z w.1 - p₀)‖ < B
      have hwb : dist (coordinateToEuclidean (Z w.1)) (coordinateToEuclidean (Z a_pt.1)) <
          2 * (B / 8) + dist (coordinateToEuclidean (Z (ν τ).1)) (coordinateToEuclidean (Z a_pt.1)) := hwball
      rw [dist_eq_norm, ← map_sub] at hwb
      have htri : ‖coordinateToEuclidean (Z w.1 - p₀)‖ ≤
          ‖coordinateToEuclidean (Z w.1 - Z a_pt.1)‖ + ‖coordinateToEuclidean (Z a_pt.1 - p₀)‖ := by
        rw [show Z w.1 - p₀ = (Z w.1 - Z a_pt.1) + (Z a_pt.1 - p₀) by abel, map_add]
        exact norm_add_le _ _
      linarith
    refine cm1_monotone_loop_sweep_contradiction continuousZ regular minimal hUopen Φ hf_cont
      (ρ := 2 * B / 5) (cm1Loop4_continuous ν₁.symm γ_prev ν₂ η.symm)
      (t₀ := 0) (t₁ := 1) (t₂ := 2) (t₃ := 3) (t₄ := 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (cm1Loop4_closes ν₁.symm γ_prev ν₂ η.symm) ?_ ?_ hxy₀_sep ?_ ?_
      (r_sw := r) (B_sw := B / 32) hr (by linarith) ?_ ?_
    · intro t ht
      obtain ⟨s, hs⟩ := cm1Loop4_seg2 ν₁.symm γ_prev ν₂ η.symm ht
      rw [← hs]; exact (hprev s).trans_lt (by linarith)
    · intro t ht
      obtain ⟨s, hs⟩ := cm1Loop4_seg4 ν₁.symm γ_prev ν₂ η.symm ht
      rw [← hs]; exact (show 3 * B / 5 < f (η.symm s) from hη (unitInterval.symm s)).trans' (by linarith)
    · intro t ht hft
      obtain ⟨s, hs⟩ := cm1Loop4_seg1 ν₁.symm γ_prev ν₂ η.symm ht
      exact hlevel_in_O ν₁ hx₀_near hν₁_tube hν₁_tight (ℓ t) ⟨unitInterval.symm s, hs⟩ hft
    · intro t ht hft
      exact hlevel_in_O ν₂ hy₀_near hν₂_tube hν₂_tight (ℓ t)
        (cm1Loop4_seg3 ν₁.symm γ_prev ν₂ η.symm ht) hft
    · intro q w
      change |Z q.1 2 - Z w.1 2| ≤ r / 100
      have htri := abs_sub (Z q.1 2) (Z w.1 2)
      linarith [thinZ q.1 q.2, thinZ w.1 w.2]
    · -- Perpendicular horizontal ray `v = sg • e_perp`!
      intro w hfw hwNotO
      have hw_ge : B ≤ ‖coordinateToEuclidean (Z w.1 - p₀)‖ := not_lt.mp hwNotO
      have hw2_sq : ((Z w.1 - p₀) 2) ^ 2 ≤ (B / 100) ^ 2 := by
        change (Z w.1 2 - p₀ 2) ^ 2 ≤ (B / 100) ^ 2
        rw [hp0_2, sub_zero, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((thinZ w.1 w.2).trans (by linarith)) 2
      have hw_perp_sq : (9 * B / 10) ^ 2 ≤ ⟪coordinateToEuclidean (Z w.1 - p₀), coordinateToEuclidean e_perp⟫ ^ 2 := by
        have hsq := pow_le_pow_left₀ hB.le hw_ge 2
        rw [hpyth] at hsq
        have hfeq : ⟪coordinateToEuclidean (Z w.1 - p₀), coordinateToEuclidean e⟫ = 2 * B / 5 := hfw
        rw [hfeq] at hsq
        nlinarith only [hsq, hw2_sq, hB]
      set w_perp : ℝ := ⟪coordinateToEuclidean (Z w.1 - p₀), coordinateToEuclidean e_perp⟫
      let sg : ℝ := if 0 ≤ w_perp then 1 else -1
      have hsg_sq : sg ^ 2 = 1 := by dsimp [sg]; split_ifs <;> norm_num
      have hsg_mul : sg * w_perp = |w_perp| := by
        dsimp [sg]; split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
      have hperp_e : ⟪coordinateToEuclidean e_perp, coordinateToEuclidean e⟫ = 0 := by
        rw [hinner_eq]; simp [e_perp]; ring
      refine ⟨sg • e_perp, by simp [e_perp], ?_, fun t ht τ hτ => ?_⟩
      · rw [map_smul, norm_smul, hep_unit, mul_one, Real.norm_eq_abs]
        dsimp [sg]; split_ifs <;> norm_num
      · have hray_e : ⟪coordinateToEuclidean ((Z w.1 + τ • (sg • e_perp)) - p₀), coordinateToEuclidean e⟫ = 2 * B / 5 := by
          rw [show (Z w.1 + τ • (sg • e_perp)) - p₀ = (Z w.1 - p₀) + (τ * sg) • e_perp by rw [smul_smul]; abel,
            map_add, map_smul, inner_add_left, real_inner_smul_left, hperp_e, mul_zero, add_zero]
          exact hfw
        have hray_perp : 9 * B / 10 ≤ |⟪coordinateToEuclidean ((Z w.1 + τ • (sg • e_perp)) - p₀), coordinateToEuclidean e_perp⟫| := by
          have hval : ⟪coordinateToEuclidean ((Z w.1 + τ • (sg • e_perp)) - p₀), coordinateToEuclidean e_perp⟫ =
              w_perp + τ * sg := by
            rw [show (Z w.1 + τ • (sg • e_perp)) - p₀ = (Z w.1 - p₀) + (τ * sg) • e_perp by rw [smul_smul]; abel,
              map_add, map_smul, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
              hep_unit, one_pow, mul_one]
          rw [hval]
          have hsq : (9 * B / 10) ^ 2 ≤ (w_perp + τ * sg) ^ 2 := by
            have hcross : 0 ≤ τ * (sg * w_perp) := by rw [hsg_mul]; exact mul_nonneg hτ (abs_nonneg _)
            nlinarith only [hw_perp_sq, hsg_sq, hcross, sq_nonneg τ]
          rw [← sq_abs (w_perp + τ * sg)] at hsq
          nlinarith only [hsq, abs_nonneg (w_perp + τ * sg), hB]
        have hdiff_perp : ∀ q : Fin 3 → ℝ,
            |⟪coordinateToEuclidean (q - p₀), coordinateToEuclidean e_perp⟫ -
              ⟪coordinateToEuclidean ((Z w.1 + τ • (sg • e_perp)) - p₀), coordinateToEuclidean e_perp⟫| ≤
              ‖coordinateToEuclidean (q - (Z w.1 + τ • (sg • e_perp)))‖ := fun q => by
          have h1 := hperp_le (q - (Z w.1 + τ • (sg • e_perp)))
          have heq : ⟪coordinateToEuclidean (q - (Z w.1 + τ • (sg • e_perp))), coordinateToEuclidean e_perp⟫ =
              ⟪coordinateToEuclidean (q - p₀), coordinateToEuclidean e_perp⟫ -
              ⟪coordinateToEuclidean ((Z w.1 + τ • (sg • e_perp)) - p₀), coordinateToEuclidean e_perp⟫ := by
            rw [show q - (Z w.1 + τ • (sg • e_perp)) =
              (q - p₀) - ((Z w.1 + τ • (sg • e_perp)) - p₀) by abel, map_sub, inner_sub_left]
          rwa [heq] at h1
        have hdiff_e : ∀ q : Fin 3 → ℝ,
            |⟪coordinateToEuclidean (q - p₀), coordinateToEuclidean e⟫ - 2 * B / 5| ≤
              ‖coordinateToEuclidean (q - (Z w.1 + τ • (sg • e_perp)))‖ := fun q => by
          have h1 := he_le (q - (Z w.1 + τ • (sg • e_perp)))
          have heq : ⟪coordinateToEuclidean (q - (Z w.1 + τ • (sg • e_perp))), coordinateToEuclidean e⟫ =
              ⟪coordinateToEuclidean (q - p₀), coordinateToEuclidean e⟫ - 2 * B / 5 := by
            rw [show q - (Z w.1 + τ • (sg • e_perp)) =
              (q - p₀) - ((Z w.1 + τ • (sg • e_perp)) - p₀) by abel, map_sub, inner_sub_left, hray_e]
          rwa [heq] at h1
        rcases cm1Loop4_mem_union ν₁.symm γ_prev ν₂ η.symm ht with ((⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩) | ⟨s, hs⟩
        · rw [← hs]
          obtain ⟨hpt, _⟩ := htube_perp (Z (ν₁ (unitInterval.symm s)).1) (hν₁_tube (unitInterval.symm s))
          have hdiff := hdiff_perp (Z (ν₁ (unitInterval.symm s)).1)
          have htri := abs_sub_abs_le_abs_sub
            ⟪coordinateToEuclidean ((Z w.1 + τ • (sg • e_perp)) - p₀), coordinateToEuclidean e_perp⟫
            ⟪coordinateToEuclidean (Z (ν₁ (unitInterval.symm s)).1 - p₀), coordinateToEuclidean e_perp⟫
          rw [abs_sub_comm] at htri
          exact le_trans (by linarith) hdiff
        · rw [← hs]
          have hle := hprev s
          have hdiff := hdiff_e (Z (γ_prev s).1)
          linarith [(abs_le.mp hdiff).1]
        · rw [← hs]
          obtain ⟨hpt, _⟩ := htube_perp (Z (ν₂ s).1) (hν₂_tube s)
          have hdiff := hdiff_perp (Z (ν₂ s).1)
          have htri := abs_sub_abs_le_abs_sub
            ⟪coordinateToEuclidean ((Z w.1 + τ • (sg • e_perp)) - p₀), coordinateToEuclidean e_perp⟫
            ⟪coordinateToEuclidean (Z (ν₂ s).1 - p₀), coordinateToEuclidean e_perp⟫
          rw [abs_sub_comm] at htri
          exact le_trans (by linarith) hdiff
        · rw [← hs]
          have hgt : 3 * B / 5 < ⟪coordinateToEuclidean (Z (η.symm s).1 - p₀), coordinateToEuclidean e⟫ := hη (unitInterval.symm s)
          have hdiff := hdiff_e (Z (η.symm s).1)
          linarith [(abs_le.mp hdiff).2]
  have hdist_H : connectedComponentIn H_next x₁ ≠ connectedComponentIn H_next y₁ :=
    cm1_distinct_components_of_not_joinedIn hUopen Φ hHnext_open hx₁_H hy₁_H hnot_joined
  have hdist_B : connectedComponentIn {q : V | ‖coordinateToEuclidean (Z q.1 - p₁)‖ < B} x₁ ≠
      connectedComponentIn {q : V | ‖coordinateToEuclidean (Z q.1 - p₁)‖ < B} y₁ := by
    intro heq
    have hy_in : y₁ ∈ connectedComponentIn {q : V | ‖coordinateToEuclidean (Z q.1 - p₁)‖ < B} x₁ := by
      rw [heq]; exact mem_connectedComponentIn (hy₁_near.trans (by linarith))
    exact hdist_H (connectedComponentIn_eq (connectedComponentIn_mono x₁ hsub_ball hy_in))
  exact ⟨x₁, y₁, ν₁, ν₂, hx₁_near, hy₁_near, hν₁_tube, hν₂_tube, hν₁_tight, hν₂_tight, hdist_H, hdist_B⟩


end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_halfspace_turn_step
