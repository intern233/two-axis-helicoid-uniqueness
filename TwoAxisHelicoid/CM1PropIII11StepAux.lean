import TwoAxisHelicoid.CM1LemmaI011Half
import TwoAxisHelicoid.CM1PropIII11GraphGlue

/-!
# CM I Proposition III.1.1 — Stage 4B-1: Sector Advance Helpers (`CM1PropIII11StepAux`)

Modular helpers for the angular sector advance `θ_k → θ_k + π / 8` (`TwoAxisHelicoid.CM1PropIII11Step`):
1. `cm1_propIII11_tube_pair_separated`: generic halfspace separation for ANY two `(B/8)`-tight
   paths `ν₁ : Path x₀ x₁`, `ν₂ : Path y₀ y₁` in the `(B/8)`-tube of `[p₀, p₀ + L • e]`, directly
   invoking `cm1_monotone_loop_sweep_contradiction` (`CM1LemmaI011Half`).
2. `cm1_propIII11_cos_pi_div_eight_bounds`: `0.92 ≤ cos (π / 8)` and `cos (π / 8) ≤ 0.93`.
3. `cm1_propIII11_graph_plus_tail_tight`: `(B/8)`-tightness and `(B/8)`-tube membership of the
   concatenation of a radial graph ray `[r_a, r_j]` with a `(B/32)`-tight catenoid tail `[r_j, r_end]`.
4. `cm1_propIII11_mid_index_eq_one`: 8-line IVT proof that when `a_bot < u_k`, `a_mid = u_k`,
   `u_k < a_top` on a ball avoiding barriers `v_lo, v_hi`, the sandwiched middle curve must be `1`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- Elementary bounds `0.92 ≤ cos (π / 8) ≤ 0.93` (and `0.92 ≤ cos θ` for `|θ| ≤ π / 8`). -/
theorem cm1_propIII11_cos_pi_div_eight_bounds :
    (0.92 : ℝ) ≤ Real.cos (Real.pi / 8) ∧ Real.cos (Real.pi / 8) ≤ 0.93 := by
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have h1 : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := by
    intro t ht
    let g : ℝ → ℝ := fun s => Real.cos s - (1 - s ^ 2 / 2)
    have hg_d : ∀ s : ℝ, HasDerivAt g (s - Real.sin s) s := fun s => by
      have hcos := Real.hasDerivAt_cos s
      have hsq : HasDerivAt (fun u : ℝ => (1 : ℝ) - u ^ 2 / 2) (-s) s := by
        have h := ((hasDerivAt_pow 2 s).div_const 2).const_sub 1; convert h using 1; ring
      convert hcos.sub hsq using 1; ring
    have hg_mono : MonotoneOn g (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ => (hg_d s).continuousAt.continuousWithinAt)
        (fun s _ => (hg_d s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hg_d s).deriv]; linarith only [Real.sin_le (le_of_lt (by simpa [interior_Ici] using hs))])
    have h0 := hg_mono (Set.mem_Ici.mpr le_rfl) ht ht; dsimp only [g] at h0; simp at h0; linarith only [h0]
  have h2 : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
    intro t ht
    have hsin : ∀ s : ℝ, 0 ≤ s → s - s ^ 3 / 6 ≤ Real.sin s := by
      intro s hs
      let f : ℝ → ℝ := fun u => Real.sin u - (u - u ^ 3 / 6)
      have hf_d : ∀ u : ℝ, HasDerivAt f (Real.cos u - (1 - u ^ 2 / 2)) u := fun u => by
        have h1' := Real.hasDerivAt_sin u
        have h2' : HasDerivAt (fun x : ℝ => x - x ^ 3 / 6) (1 - u ^ 2 / 2) u := by
          have := (hasDerivAt_id' u).sub ((hasDerivAt_pow 3 u).div_const 6)
          convert this using 1; simp only [Nat.cast_ofNat, Nat.reduceSub]; ring
        convert h1'.sub h2' using 1
      have hf_mono : MonotoneOn f (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun u _ => (hf_d u).continuousAt.continuousWithinAt)
          (fun u _ => (hf_d u).differentiableAt.differentiableWithinAt)
          (fun u hu => by rw [(hf_d u).deriv]; linarith only [h1 u (le_of_lt (by simpa [interior_Ici] using hu))])
      have h0 := hf_mono (Set.mem_Ici.mpr le_rfl) hs hs; dsimp only [f] at h0; simp at h0; linarith only [h0]
    let g : ℝ → ℝ := fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s
    have hg_d : ∀ s : ℝ, HasDerivAt g (Real.sin s - (s - s ^ 3 / 6)) s := fun s => by
      have hcos := Real.hasDerivAt_cos s
      have hp : HasDerivAt (fun u : ℝ => (1 : ℝ) - u ^ 2 / 2 + u ^ 4 / 24) (-s + s ^ 3 / 6) s := by
        have := (((hasDerivAt_pow 2 s).div_const 2).const_sub 1).add ((hasDerivAt_pow 4 s).div_const 24)
        convert this using 1; ring
      convert hp.sub hcos using 1; ring
    have hg_mono : MonotoneOn g (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ => (hg_d s).continuousAt.continuousWithinAt)
        (fun s _ => (hg_d s).differentiableAt.differentiableWithinAt)
        (fun s hs => by rw [(hg_d s).deriv]; linarith only [hsin s (le_of_lt (by simpa [interior_Ici] using hs))])
    have h0 := hg_mono (Set.mem_Ici.mpr le_rfl) ht ht; dsimp only [g] at h0; simp at h0; linarith only [h0]
  have ht_pos : 0 ≤ Real.pi / 8 := by positivity
  have hlo := h1 (Real.pi / 8) ht_pos
  have hhi := h2 (Real.pi / 8) ht_pos
  have hsq_hi : (Real.pi / 8) ^ 2 ≤ (3.15 / 8) ^ 2 := pow_le_pow_left₀ ht_pos (by linarith only [hpi_hi]) 2
  have hsq_lo : (3.14 / 8) ^ 2 ≤ (Real.pi / 8) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith only [hpi_lo]) 2
  have h4_hi : (Real.pi / 8) ^ 4 ≤ (3.15 / 8) ^ 4 := pow_le_pow_left₀ ht_pos (by linarith only [hpi_hi]) 4
  exact ⟨by linarith only [hlo, hsq_hi], by linarith only [hhi, hsq_lo, h4_hi]⟩

/-- Generic halfspace separation for ANY two `(B / 8)`-tight paths `ν₁ : Path x₀ x₁`,
`ν₂ : Path y₀ y₁` inside the `(B / 8)`-tube of `[p₀, p₀ + L • e]`, given `x₀ ≁ y₀` in `B_B(p₀)`
and a connecting path `γ_prev` in `{⟪Y q - p₀, e⟫ ≤ B / 5}`. -/
theorem cm1_propIII11_tube_pair_separated
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Z : M → Fin 3 → ℝ} (continuousZ : Continuous Z)
    (regular : ∀ q, RegularImmersionChart Z (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Z ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {U : Set M} (hUopen : IsOpen U) (Φ : ℂ ≃ₜ (⟨U, hUopen⟩ : TopologicalSpace.Opens M))
    {r B : ℝ} (hr : 0 < r) (hgap : 64 * r < B)
    (thinZ : ∀ q ∈ U, |Z q 2| ≤ r / 200)
    {p₀ e : Fin 3 → ℝ} (hp0_2 : p₀ 2 = 0) (he_2 : e 2 = 0) (he_unit : ‖coordinateToEuclidean e‖ = 1)
    {L : ℝ} (hL : 2 * B ≤ L)
    {x₀ y₀ x₁ y₁ : (⟨U, hUopen⟩ : TopologicalSpace.Opens M)}
    (hx₀_near : ‖coordinateToEuclidean (Z x₀.1 - p₀)‖ < r)
    (hy₀_near : ‖coordinateToEuclidean (Z y₀.1 - p₀)‖ < r)
    (hx₁_near : ‖coordinateToEuclidean (Z x₁.1 - (p₀ + L • e))‖ < B / 4)
    (hy₁_near : ‖coordinateToEuclidean (Z y₁.1 - (p₀ + L • e))‖ < B / 4)
    (hxy₀_sep :
      connectedComponentIn {q : (⟨U, hUopen⟩ : TopologicalSpace.Opens M) |
        ‖coordinateToEuclidean (Z q.1 - p₀)‖ < B} x₀ ≠
      connectedComponentIn {q : (⟨U, hUopen⟩ : TopologicalSpace.Opens M) |
        ‖coordinateToEuclidean (Z q.1 - p₀)‖ < B} y₀)
    (γ_prev : Path x₀ y₀)
    (hprev : ∀ t, ⟪coordinateToEuclidean (Z (γ_prev t).1 - p₀), coordinateToEuclidean e⟫ ≤ B / 5)
    (ν₁ : Path x₀ x₁) (ν₂ : Path y₀ y₁)
    (hν₁_tube : ∀ t, ∃ u ∈ segment ℝ p₀ (p₀ + L • e), ‖coordinateToEuclidean (Z (ν₁ t).1 - u)‖ < B / 8)
    (hν₂_tube : ∀ t, ∃ u ∈ segment ℝ p₀ (p₀ + L • e), ‖coordinateToEuclidean (Z (ν₂ t).1 - u)‖ < B / 8)
    (hν₁_tight : catenoid_monotone_tight (fun x : (⟨U, hUopen⟩ : TopologicalSpace.Opens M) =>
      coordinateToEuclidean (Z x.1)) (range ν₁) (B / 8))
    (hν₂_tight : catenoid_monotone_tight (fun x : (⟨U, hUopen⟩ : TopologicalSpace.Opens M) =>
      coordinateToEuclidean (Z x.1)) (range ν₂) (B / 8)) :
    let V : TopologicalSpace.Opens M := ⟨U, hUopen⟩
    connectedComponentIn {q : V | 3 * B / 5 < ⟪coordinateToEuclidean (Z q.1 - p₀), coordinateToEuclidean e⟫} x₁ ≠
      connectedComponentIn {q : V | 3 * B / 5 < ⟪coordinateToEuclidean (Z q.1 - p₀), coordinateToEuclidean e⟫} y₁ := by
  intro V
  let p₁ : Fin 3 → ℝ := p₀ + L • e
  have hB : 0 < B := by linarith only [hr, hgap]
  have hp1_2 : p₁ 2 = 0 := by simp [p₁, hp0_2, he_2]
  let e_perp : Fin 3 → ℝ := ![-e 1, e 0, 0]
  have he_sq : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) he_unit
    rw [EuclideanSpace.norm_sq_eq] at h; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at h
    change e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2 = 1 ^ 2 at h; rw [he_2] at h; linarith only [h]
  have hep_unit : ‖coordinateToEuclidean e_perp‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change √((-e 1) ^ 2 + e 0 ^ 2 + (0 : ℝ) ^ 2) = 1
    have : (-e 1) ^ 2 + e 0 ^ 2 + (0 : ℝ) ^ 2 = 1 := by linarith only [he_sq, neg_sq (e 1)]
    rw [this, Real.sqrt_one]
  have hinner_eq : ∀ v : Fin 3 → ℝ, ⟪coordinateToEuclidean v, coordinateToEuclidean e⟫ = v 0 * e 0 + v 1 * e 1 := fun v => by
    rw [PiLp.inner_apply]; simp [Fin.sum_univ_three, he_2]; ring
  have hinner_perp : ∀ v : Fin 3 → ℝ, ⟪coordinateToEuclidean v, coordinateToEuclidean e_perp⟫ = -v 0 * e 1 + v 1 * e 0 := fun v => by
    rw [PiLp.inner_apply]; simp [Fin.sum_univ_three, e_perp]; ring
  have hpyth : ∀ v : Fin 3 → ℝ, ‖coordinateToEuclidean v‖ ^ 2 =
      ⟪coordinateToEuclidean v, coordinateToEuclidean e⟫ ^ 2 +
      ⟪coordinateToEuclidean v, coordinateToEuclidean e_perp⟫ ^ 2 + (v 2) ^ 2 := fun v => by
    rw [EuclideanSpace.norm_sq_eq, hinner_eq, hinner_perp]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 = _
    linear_combination (-(v 0) ^ 2 - (v 1) ^ 2) * he_sq
  have hperp_le : ∀ v : Fin 3 → ℝ, |⟪coordinateToEuclidean v, coordinateToEuclidean e_perp⟫| ≤ ‖coordinateToEuclidean v‖ := fun v => by
    have h := abs_real_inner_le_norm (coordinateToEuclidean v) (coordinateToEuclidean e_perp); rwa [hep_unit, mul_one] at h
  have he_le : ∀ v : Fin 3 → ℝ, |⟪coordinateToEuclidean v, coordinateToEuclidean e⟫| ≤ ‖coordinateToEuclidean v‖ := fun v => by
    have h := abs_real_inner_le_norm (coordinateToEuclidean v) (coordinateToEuclidean e); rwa [he_unit, mul_one] at h
  have htube_perp : ∀ q : Fin 3 → ℝ, (∃ u ∈ segment ℝ p₀ p₁, ‖coordinateToEuclidean (q - u)‖ < B / 8) →
      |⟪coordinateToEuclidean (q - p₀), coordinateToEuclidean e_perp⟫| < B / 8 ∧ |q 2| < B / 8 := by
    rintro q ⟨u, ⟨s, t, hs, ht, hst, rfl⟩, hlt⟩
    have hu_sub : (s • p₀ + t • p₁) - p₀ = (t * L) • e := by
      ext i; simp only [p₁, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (p₀ i) * hst
    have hu_perp : ⟪coordinateToEuclidean ((s • p₀ + t • p₁) - p₀), coordinateToEuclidean e_perp⟫ = 0 := by
      rw [hu_sub, hinner_perp]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    have hu_2 : (s • p₀ + t • p₁) 2 = 0 := by simp [hp0_2, hp1_2]
    have hq_perp : ⟪coordinateToEuclidean (q - p₀), coordinateToEuclidean e_perp⟫ =
        ⟪coordinateToEuclidean (q - (s • p₀ + t • p₁)), coordinateToEuclidean e_perp⟫ := by
      rw [show q - p₀ = (q - (s • p₀ + t • p₁)) + ((s • p₀ + t • p₁) - p₀) by abel, map_add, inner_add_left, hu_perp, add_zero]
    have hq2 : |q 2| ≤ ‖coordinateToEuclidean (q - (s • p₀ + t • p₁))‖ := by
      have h2 := PiLp.norm_apply_le (coordinateToEuclidean (q - (s • p₀ + t • p₁))) 2
      change |q 2 - (s • p₀ + t • p₁) 2| ≤ ‖coordinateToEuclidean (q - (s • p₀ + t • p₁))‖ at h2
      rwa [hu_2, sub_zero] at h2
    exact ⟨hq_perp ▸ (hperp_le _).trans_lt hlt, hq2.trans_lt hlt⟩
  let H_next : Set V := {q : V | 3 * B / 5 < ⟪coordinateToEuclidean (Z q.1 - p₀), coordinateToEuclidean e⟫}
  have hHnext_open : IsOpen H_next :=
    isOpen_lt continuous_const (Continuous.inner
      (coordinateToEuclidean.continuous.comp ((continuousZ.comp continuous_subtype_val).sub continuous_const)) continuous_const)
  have hsub_ball : {q : V | ‖coordinateToEuclidean (Z q.1 - p₁)‖ < B} ⊆ H_next := fun q hq => by
    show 3 * B / 5 < ⟪coordinateToEuclidean (Z q.1 - p₀), coordinateToEuclidean e⟫
    have h1 : ⟪coordinateToEuclidean (Z q.1 - p₀), coordinateToEuclidean e⟫ =
        L + ⟪coordinateToEuclidean (Z q.1 - p₁), coordinateToEuclidean e⟫ := by
      rw [show Z q.1 - p₀ = (L • e) + (Z q.1 - p₁) by simp [p₁]; abel, map_add, map_smul,
        inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he_unit, one_pow, mul_one]
    linarith only [h1, (abs_le.mp ((he_le (Z q.1 - p₁)).trans hq.le)).1, hL, hB]
  have hx₁_H : x₁ ∈ H_next := hsub_ball (hx₁_near.trans (by linarith only [hB]))
  have hy₁_H : y₁ ∈ H_next := hsub_ball (hy₁_near.trans (by linarith only [hB]))
  refine cm1_distinct_components_of_not_joinedIn hUopen Φ hHnext_open hx₁_H hy₁_H ?_
  rintro ⟨η, hη⟩
  let ℓ : ℝ → V := cm1Loop4 ν₁.symm γ_prev ν₂ η.symm
  let f : V → ℝ := fun q => ⟪coordinateToEuclidean (Z q.1 - p₀), coordinateToEuclidean e⟫
  have hf_cont : Continuous f := Continuous.inner
    (coordinateToEuclidean.continuous.comp ((continuousZ.comp continuous_subtype_val).sub continuous_const)) continuous_const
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
        rw [hpyth, show ⟪coordinateToEuclidean (Z (ν τ).1 - p₀), coordinateToEuclidean e⟫ = 2 * B / 5 from hfq]
        have h1 : ⟪coordinateToEuclidean (Z (ν τ).1 - p₀), coordinateToEuclidean e_perp⟫ ^ 2 ≤ (B / 8) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hperp_lt.le 2
        have h2 : ((Z (ν τ).1 - p₀) 2) ^ 2 ≤ (B / 8) ^ 2 := by
          change (Z (ν τ).1 2 - p₀ 2) ^ 2 ≤ (B / 8) ^ 2
          rw [hp0_2, sub_zero, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2_lt.le 2
        nlinarith only [h1, h2, hB]
      nlinarith only [hsq, norm_nonneg (coordinateToEuclidean (Z (ν τ).1 - p₀)), hB]
    have hdist_a : dist (coordinateToEuclidean (Z (ν τ).1)) (coordinateToEuclidean (Z a_pt.1)) < 47 * B / 100 := by
      rw [dist_eq_norm, ← map_sub]
      have htri : ‖coordinateToEuclidean (Z (ν τ).1 - Z a_pt.1)‖ ≤
          ‖coordinateToEuclidean (Z (ν τ).1 - p₀)‖ + ‖coordinateToEuclidean (Z a_pt.1 - p₀)‖ := by
        rw [show Z (ν τ).1 - Z a_pt.1 = (Z (ν τ).1 - p₀) - (Z a_pt.1 - p₀) by abel, map_sub]; exact norm_sub_le _ _
      linarith only [htri, hdist_p0, ha_near, hr, hgap]
    refine connectedComponentIn_mono a_pt ?_ (hν_tight a_pt ⟨0, ν.source⟩ (ν τ) (mem_range_self τ))
    intro w ⟨_, hwball⟩
    show ‖coordinateToEuclidean (Z w.1 - p₀)‖ < B
    have hwb : dist (coordinateToEuclidean (Z w.1)) (coordinateToEuclidean (Z a_pt.1)) <
        2 * (B / 8) + dist (coordinateToEuclidean (Z (ν τ).1)) (coordinateToEuclidean (Z a_pt.1)) := hwball
    rw [dist_eq_norm, ← map_sub] at hwb
    have htri : ‖coordinateToEuclidean (Z w.1 - p₀)‖ ≤
        ‖coordinateToEuclidean (Z w.1 - Z a_pt.1)‖ + ‖coordinateToEuclidean (Z a_pt.1 - p₀)‖ := by
      rw [show Z w.1 - p₀ = (Z w.1 - Z a_pt.1) + (Z a_pt.1 - p₀) by abel, map_add]; exact norm_add_le _ _
    linarith only [htri, hwb, hdist_a, ha_near, hr, hgap]
  refine cm1_monotone_loop_sweep_contradiction continuousZ regular minimal hUopen Φ hf_cont
    (ρ := 2 * B / 5) (cm1Loop4_continuous ν₁.symm γ_prev ν₂ η.symm)
    (t₀ := 0) (t₁ := 1) (t₂ := 2) (t₃ := 3) (t₄ := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (cm1Loop4_closes ν₁.symm γ_prev ν₂ η.symm) ?_ ?_ hxy₀_sep ?_ ?_
    (r_sw := r) (B_sw := B / 32) hr (by linarith only [hgap, hr]) ?_ ?_
  · intro t ht; obtain ⟨s, hs⟩ := cm1Loop4_seg2 ν₁.symm γ_prev ν₂ η.symm ht
    rw [← hs]; exact (hprev s).trans_lt (by linarith only [hB])
  · intro t ht; obtain ⟨s, hs⟩ := cm1Loop4_seg4 ν₁.symm γ_prev ν₂ η.symm ht
    rw [← hs]; exact (show 3 * B / 5 < f (η.symm s) from hη (unitInterval.symm s)).trans' (by linarith only [hB])
  · intro t ht hft; obtain ⟨s, hs⟩ := cm1Loop4_seg1 ν₁.symm γ_prev ν₂ η.symm ht
    exact hlevel_in_O ν₁ hx₀_near hν₁_tube hν₁_tight (ℓ t) ⟨unitInterval.symm s, hs⟩ hft
  · intro t ht hft; exact hlevel_in_O ν₂ hy₀_near hν₂_tube hν₂_tight (ℓ t) (cm1Loop4_seg3 ν₁.symm γ_prev ν₂ η.symm ht) hft
  · intro q w; change |Z q.1 2 - Z w.1 2| ≤ r / 100
    linarith only [abs_sub (Z q.1 2) (Z w.1 2), thinZ q.1 q.2, thinZ w.1 w.2]
  · intro w hfw hwNotO
    have hw_ge : B ≤ ‖coordinateToEuclidean (Z w.1 - p₀)‖ := not_lt.mp hwNotO
    have hw2_sq : ((Z w.1 - p₀) 2) ^ 2 ≤ (B / 100) ^ 2 := by
      change (Z w.1 2 - p₀ 2) ^ 2 ≤ (B / 100) ^ 2
      rw [hp0_2, sub_zero, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((thinZ w.1 w.2).trans (by linarith only [hgap, hr])) 2
    have hw_perp_sq : (9 * B / 10) ^ 2 ≤ ⟪coordinateToEuclidean (Z w.1 - p₀), coordinateToEuclidean e_perp⟫ ^ 2 := by
      have hsq := pow_le_pow_left₀ hB.le hw_ge 2
      rw [hpyth, show ⟪coordinateToEuclidean (Z w.1 - p₀), coordinateToEuclidean e⟫ = 2 * B / 5 from hfw] at hsq
      nlinarith only [hsq, hw2_sq, hB]
    set w_perp : ℝ := ⟪coordinateToEuclidean (Z w.1 - p₀), coordinateToEuclidean e_perp⟫
    let sg : ℝ := if 0 ≤ w_perp then 1 else -1
    have hsg_sq : sg ^ 2 = 1 := by dsimp [sg]; split_ifs <;> norm_num
    have hsg_mul : sg * w_perp = |w_perp| := by
      dsimp [sg]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
    have hperp_e : ⟪coordinateToEuclidean e_perp, coordinateToEuclidean e⟫ = 0 := by rw [hinner_eq]; simp [e_perp]; ring
    refine ⟨sg • e_perp, by simp [e_perp], by rw [map_smul, norm_smul, hep_unit, mul_one, Real.norm_eq_abs]; dsimp [sg]; split_ifs <;> norm_num,
      fun t ht τ hτ => ?_⟩
    have hray_e : ⟪coordinateToEuclidean ((Z w.1 + τ • (sg • e_perp)) - p₀), coordinateToEuclidean e⟫ = 2 * B / 5 := by
      rw [show (Z w.1 + τ • (sg • e_perp)) - p₀ = (Z w.1 - p₀) + (τ * sg) • e_perp by rw [smul_smul]; abel,
        map_add, map_smul, inner_add_left, real_inner_smul_left, hperp_e, mul_zero, add_zero]; exact hfw
    have hray_perp : 9 * B / 10 ≤ |⟪coordinateToEuclidean ((Z w.1 + τ • (sg • e_perp)) - p₀), coordinateToEuclidean e_perp⟫| := by
      have hval : ⟪coordinateToEuclidean ((Z w.1 + τ • (sg • e_perp)) - p₀), coordinateToEuclidean e_perp⟫ = w_perp + τ * sg := by
        rw [show (Z w.1 + τ • (sg • e_perp)) - p₀ = (Z w.1 - p₀) + (τ * sg) • e_perp by rw [smul_smul]; abel,
          map_add, map_smul, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hep_unit, one_pow, mul_one]
      rw [hval]
      have hsq : (9 * B / 10) ^ 2 ≤ (w_perp + τ * sg) ^ 2 := by
        have hcross : 0 ≤ τ * (sg * w_perp) := by rw [hsg_mul]; exact mul_nonneg hτ (abs_nonneg _)
        nlinarith only [hw_perp_sq, hsg_sq, hcross, sq_nonneg τ]
      rw [← sq_abs (w_perp + τ * sg)] at hsq; nlinarith only [hsq, abs_nonneg (w_perp + τ * sg), hB]
    have hdiff_perp : ∀ q : Fin 3 → ℝ,
        |⟪coordinateToEuclidean (q - p₀), coordinateToEuclidean e_perp⟫ -
          ⟪coordinateToEuclidean ((Z w.1 + τ • (sg • e_perp)) - p₀), coordinateToEuclidean e_perp⟫| ≤
          ‖coordinateToEuclidean (q - (Z w.1 + τ • (sg • e_perp)))‖ := fun q => by
      have h1 := hperp_le (q - (Z w.1 + τ • (sg • e_perp)))
      have hlhs : ⟪coordinateToEuclidean (q - (Z w.1 + τ • (sg • e_perp))), coordinateToEuclidean e_perp⟫ =
          ⟪coordinateToEuclidean (q - p₀), coordinateToEuclidean e_perp⟫ -
            ⟪coordinateToEuclidean ((Z w.1 + τ • (sg • e_perp)) - p₀), coordinateToEuclidean e_perp⟫ := by
        rw [show q - (Z w.1 + τ • (sg • e_perp)) = (q - p₀) - ((Z w.1 + τ • (sg • e_perp)) - p₀) by abel,
          map_sub, inner_sub_left]
      rwa [hlhs] at h1
    have hdiff_e : ∀ q : Fin 3 → ℝ, |⟪coordinateToEuclidean (q - p₀), coordinateToEuclidean e⟫ - 2 * B / 5| ≤
        ‖coordinateToEuclidean (q - (Z w.1 + τ • (sg • e_perp)))‖ := fun q => by
      have h1 := he_le (q - (Z w.1 + τ • (sg • e_perp)))
      have hlhs : ⟪coordinateToEuclidean (q - (Z w.1 + τ • (sg • e_perp))), coordinateToEuclidean e⟫ =
          ⟪coordinateToEuclidean (q - p₀), coordinateToEuclidean e⟫ - 2 * B / 5 := by
        rw [show q - (Z w.1 + τ • (sg • e_perp)) = (q - p₀) - ((Z w.1 + τ • (sg • e_perp)) - p₀) by abel,
          map_sub, inner_sub_left, hray_e]
      rwa [hlhs] at h1
    rcases cm1Loop4_mem_union ν₁.symm γ_prev ν₂ η.symm ht with ((⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩) | ⟨s, hs⟩
    · rw [← hs, Path.symm_apply, Function.comp_apply]
      obtain ⟨hpt, _⟩ := htube_perp (Z (ν₁ (unitInterval.symm s)).1) (hν₁_tube (unitInterval.symm s))
      have htri := abs_sub_abs_le_abs_sub
        ⟪coordinateToEuclidean ((Z w.1 + τ • (sg • e_perp)) - p₀), coordinateToEuclidean e_perp⟫
        ⟪coordinateToEuclidean (Z (ν₁ (unitInterval.symm s)).1 - p₀), coordinateToEuclidean e_perp⟫
      rw [abs_sub_comm] at htri
      exact le_trans (by linarith only [hray_perp, hpt, htri, hB]) (hdiff_perp _)
    · rw [← hs]; linarith only [hprev s, (abs_le.mp (hdiff_e (Z (γ_prev s).1))).1, hB]
    · rw [← hs]
      obtain ⟨hpt, _⟩ := htube_perp (Z (ν₂ s).1) (hν₂_tube s)
      have htri := abs_sub_abs_le_abs_sub
        ⟪coordinateToEuclidean ((Z w.1 + τ • (sg • e_perp)) - p₀), coordinateToEuclidean e_perp⟫
        ⟪coordinateToEuclidean (Z (ν₂ s).1 - p₀), coordinateToEuclidean e_perp⟫
      rw [abs_sub_comm] at htri
      exact le_trans (by linarith only [hray_perp, hpt, htri, hB]) (hdiff_perp _)
    · rw [← hs]
      have hgt : 3 * B / 5 < ⟪coordinateToEuclidean (Z (η.symm s).1 - p₀), coordinateToEuclidean e⟫ := hη (unitInterval.symm s)
      linarith only [hgt, (abs_le.mp (hdiff_e (Z (η.symm s).1))).2, hB]

/-- Concatenation of a radial graph ray `γ_ray` on `[r_a, r_j]` (`|z| ≤ h_slab < B / 64`) and a
`(B / 32)`-tight tail `ν_tail` inside the `(B / 32)`-tube of `[r_j e^{i θ}, r_end e^{i θ}]` is
`(B / 8)`-tight and lies in the `(B / 8)`-tube of `[r_a e^{i θ}, r_end e^{i θ}]`! -/
theorem cm1_propIII11_graph_plus_tail_tight
    {M : Type*} [TopologicalSpace M] {Y : M → Fin 3 → ℝ}
    {U : Set M} {hUopen : IsOpen U}
    {θ r_a r_j r_end B h_slab : ℝ}
    (_hra_pos : 0 < r_a) (hraj : r_a < r_j) (hrje : r_j < r_end) (hB : 0 < B)
    (_hh_pos : 0 ≤ h_slab) (hh_sm : h_slab < B / 64)
    {a_m m_j z_m : (⟨U, hUopen⟩ : TopologicalSpace.Opens M)}
    (γ_ray : Path a_m m_j) (ν_tail : Path m_j z_m)
    (hγ_ray : ∀ t : Icc (0 : ℝ) 1,
      let ρ := (1 - t.1) * r_a + t.1 * r_j
      spatialGraphProjection 0 1 (Y (γ_ray t).1) = (ρ : ℂ) * Complex.exp ((θ : ℂ) * I) ∧
      |Y (γ_ray t).1 2| ≤ h_slab)
    (hν_tube : ∀ t, ∃ u ∈ segment ℝ ![r_j * Real.cos θ, r_j * Real.sin θ, 0] ![r_end * Real.cos θ, r_end * Real.sin θ, 0],
      ‖coordinateToEuclidean (Y (ν_tail t).1 - u)‖ < B / 32)
    (hν_tight : catenoid_monotone_tight (fun x : (⟨U, hUopen⟩ : TopologicalSpace.Opens M) =>
      coordinateToEuclidean (Y x.1)) (range ν_tail) (B / 32)) :
    let V : TopologicalSpace.Opens M := ⟨U, hUopen⟩
    let p₀ : Fin 3 → ℝ := ![r_a * Real.cos θ, r_a * Real.sin θ, 0]
    let p₁ : Fin 3 → ℝ := ![r_end * Real.cos θ, r_end * Real.sin θ, 0]
    (∀ t, ∃ u ∈ segment ℝ p₀ p₁, ‖coordinateToEuclidean (Y ((γ_ray.trans ν_tail) t).1 - u)‖ < B / 8) ∧
    catenoid_monotone_tight (fun x : V => coordinateToEuclidean (Y x.1)) (range (γ_ray.trans ν_tail)) (B / 8) := by
  intro V p₀ p₁
  let X_V : V → 𝔼 := fun x => coordinateToEuclidean (Y x.1)
  let cRay : ℝ → Fin 3 → ℝ := fun ρ => ![ρ * Real.cos θ, ρ * Real.sin θ, 0]
  have hdist_cRay : ∀ ρ₁ ρ₂ : ℝ, dist (coordinateToEuclidean (cRay ρ₁)) (coordinateToEuclidean (cRay ρ₂)) = |ρ₁ - ρ₂| := fun ρ₁ ρ₂ => by
    rw [dist_eq_norm, ← map_sub, EuclideanSpace.norm_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change √(((ρ₁ * Real.cos θ - ρ₂ * Real.cos θ) ^ 2 + (ρ₁ * Real.sin θ - ρ₂ * Real.sin θ) ^ 2) + (0 - 0) ^ 2) = |ρ₁ - ρ₂|
    have h : ((ρ₁ * Real.cos θ - ρ₂ * Real.cos θ) ^ 2 + (ρ₁ * Real.sin θ - ρ₂ * Real.sin θ) ^ 2) + (0 - 0) ^ 2 = (ρ₁ - ρ₂) ^ 2 := by
      linear_combination (ρ₁ - ρ₂) ^ 2 * Real.cos_sq_add_sin_sq θ
    rw [h, Real.sqrt_sq_eq_abs]
  have hseg_cRay : ∀ ρ ∈ Icc r_a r_end, cRay ρ ∈ segment ℝ p₀ p₁ := fun ρ ⟨h1, h2⟩ => by
    let t : ℝ := (ρ - r_a) / (r_end - r_a)
    have hden : 0 < r_end - r_a := by linarith only [hraj, hrje]
    refine ⟨1 - t, t, ?_, div_nonneg (sub_nonneg.mpr h1) hden.le, by ring, ?_⟩
    · dsimp only [t]; rw [sub_nonneg, div_le_one hden]; linarith only [h2]
    · ext i; fin_cases i <;> simp [p₀, p₁, cRay, t]
      · field_simp [hden.ne']; ring
      · field_simp [hden.ne']; ring
  have hray_dist_c : ∀ t : Icc (0 : ℝ) 1,
      let ρ := (1 - t.1) * r_a + t.1 * r_j
      ‖coordinateToEuclidean (Y (γ_ray t).1 - cRay ρ)‖ ≤ h_slab := fun t => by
    intro ρ
    obtain ⟨hπ, hz⟩ := hγ_ray t
    have h0 : Y (γ_ray t).1 0 = ρ * Real.cos θ := by
      have := congrArg Complex.re hπ; simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, Complex.exp_ofReal_mul_I_re] using this
    have h1 : Y (γ_ray t).1 1 = ρ * Real.sin θ := by
      have := congrArg Complex.im hπ; simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, Complex.exp_ofReal_mul_I_im] using this
    rw [EuclideanSpace.norm_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change √(((Y (γ_ray t).1 0 - ρ * Real.cos θ) ^ 2 + (Y (γ_ray t).1 1 - ρ * Real.sin θ) ^ 2) + (Y (γ_ray t).1 2 - 0) ^ 2) ≤ h_slab
    rw [h0, h1]; simp only [sub_self, sub_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]; exact hz
  have htail_seg_sub : segment ℝ (cRay r_j) (cRay r_end) ⊆ segment ℝ p₀ p₁ := by
    rintro _ ⟨s, t, hs, ht, hst, rfl⟩
    have heq : s • cRay r_j + t • cRay r_end = cRay (s * r_j + t * r_end) := by
      ext i; fin_cases i <;> simp [cRay] <;> ring
    rw [heq]; refine hseg_cRay _ ⟨?_, ?_⟩
    · have ha := mul_le_mul_of_nonneg_left hraj.le hs; have hb := mul_le_mul_of_nonneg_left (hraj.le.trans hrje.le) ht
      have hc : s * r_a + t * r_a = r_a := by rw [← add_mul, hst, one_mul]
      linarith only [ha, hb, hc]
    · have ha := mul_le_mul_of_nonneg_left hrje.le hs; have hb := mul_le_mul_of_nonneg_left (le_refl r_end) ht
      have hc : s * r_end + t * r_end = r_end := by rw [← add_mul, hst, one_mul]
      linarith only [ha, hb, hc]
  have htr : ∀ (s : Icc (0 : ℝ) 1), (γ_ray.trans ν_tail) s ∈ range γ_ray ∪ range ν_tail := fun s => by
    show (if (s : ℝ) ≤ 1 / 2 then γ_ray (projIcc 0 1 zero_le_one (2 * s.1))
      else ν_tail (projIcc 0 1 zero_le_one (2 * s.1 - 1))) ∈ range γ_ray ∪ range ν_tail
    split_ifs
    · exact Or.inl (mem_range_self _)
    · exact Or.inr (mem_range_self _)
  have hrange_eq : range (γ_ray.trans ν_tail) = range γ_ray ∪ range ν_tail := by
    ext x; constructor
    · rintro ⟨s, rfl⟩; exact htr s
    · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · refine ⟨⟨t.1 / 2, ⟨by linarith only [t.2.1], by linarith only [t.2.2]⟩⟩, ?_⟩
        show (if t.1 / 2 ≤ 1 / 2 then γ_ray (projIcc 0 1 zero_le_one (2 * (t.1 / 2))) else _) = γ_ray t
        split_ifs with h
        · congr 1; rw [show 2 * (t.1 / 2) = t.1 by ring]
          exact projIcc_of_mem zero_le_one t.2
        · exfalso; linarith only [h, t.2.2]
      · by_cases ht0 : t.1 = 0
        · have ht_eq : t = 0 := Subtype.ext ht0; rw [ht_eq, ν_tail.source]
          refine ⟨⟨1 / 2, by norm_num⟩, ?_⟩
          show (if (1 / 2 : ℝ) ≤ 1 / 2 then γ_ray (projIcc 0 1 zero_le_one (2 * (1 / 2))) else _) = m_j
          split_ifs with h
          · have : projIcc 0 1 zero_le_one (2 * (1 / 2 : ℝ)) = 1 := by
              rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num]
              exact projIcc_of_mem zero_le_one (right_mem_Icc.mpr zero_le_one)
            rw [this, γ_ray.target]
          · exfalso; exact h le_rfl
        · have ht_pos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
          refine ⟨⟨(t.1 + 1) / 2, ⟨by linarith only [t.2.1], by linarith only [t.2.2]⟩⟩, ?_⟩
          show (if (t.1 + 1) / 2 ≤ 1 / 2 then _ else ν_tail (projIcc 0 1 zero_le_one (2 * ((t.1 + 1) / 2) - 1))) = ν_tail t
          split_ifs with h
          · exfalso; linarith only [h, ht_pos]
          · congr 1
            rw [show 2 * ((t.1 + 1) / 2) - 1 = t.1 by ring]; exact projIcc_of_mem zero_le_one t.2
  constructor
  · intro t
    rcases htr t with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [← hs]
      let ρ := (1 - s.1) * r_a + s.1 * r_j
      have hρ_in : ρ ∈ Icc r_a r_end :=
        ⟨by nlinarith only [s.2.1, hraj], by nlinarith only [s.2.2, hraj, hrje]⟩
      exact ⟨cRay ρ, hseg_cRay ρ hρ_in, (hray_dist_c s).trans_lt (by linarith only [hh_sm, hB])⟩
    · rw [← hs]
      obtain ⟨u, hu, hlt⟩ := hν_tube s
      exact ⟨u, htail_seg_sub hu, hlt.trans (by linarith only [hB])⟩
  · -- Tightness of `range γ_ray ∪ range ν_tail` at scale `B / 8`!
    rw [hrange_eq]
    have hray_sub_conn : ∀ (t₁ t₂ : Icc (0 : ℝ) 1) (R : ℝ),
        (∀ s ∈ Icc (min t₁.1 t₂.1) (max t₁.1 t₂.1), dist (X_V (γ_ray (projIcc 0 1 zero_le_one s))) (X_V (γ_ray t₁)) < R) →
        γ_ray t₂ ∈ connectedComponentIn ((range γ_ray ∪ range ν_tail) ∩ X_V ⁻¹' ball (X_V (γ_ray t₁)) R) (γ_ray t₁) := by
      intro t₁ t₂ R hR
      let g : ℝ → V := fun s => γ_ray (projIcc 0 1 zero_le_one s)
      have hconn : IsPreconnected (g '' Icc (min t₁.1 t₂.1) (max t₁.1 t₂.1)) :=
        isPreconnected_Icc.image g (γ_ray.continuous.comp continuous_projIcc).continuousOn
      refine hconn.subset_connectedComponentIn
        ⟨t₁.1, ⟨min_le_left _ _, le_max_left _ _⟩, by dsimp only [g]; congr 1; exact projIcc_of_mem zero_le_one t₁.2⟩
        (by rintro _ ⟨s, hs, rfl⟩; exact ⟨Or.inl (mem_range_self _), mem_ball.mpr (hR s hs)⟩)
        ⟨t₂.1, ⟨min_le_right _ _, le_max_right _ _⟩, by dsimp only [g]; congr 1; exact projIcc_of_mem zero_le_one t₂.2⟩
    have hray_dist_mono : ∀ (t₁ t₂ : Icc (0 : ℝ) 1),
        let ρ₁ := (1 - t₁.1) * r_a + t₁.1 * r_j; let ρ₂ := (1 - t₂.1) * r_a + t₂.1 * r_j
        |ρ₁ - ρ₂| - 2 * h_slab ≤ dist (X_V (γ_ray t₁)) (X_V (γ_ray t₂)) ∧
        dist (X_V (γ_ray t₁)) (X_V (γ_ray t₂)) ≤ |ρ₁ - ρ₂| + 2 * h_slab := fun t₁ t₂ => by
      intro ρ₁ ρ₂
      have h1 := hray_dist_c t₁; have h2 := hray_dist_c t₂
      have hcc := hdist_cRay ρ₁ ρ₂
      have ht1 := dist_triangle (X_V (γ_ray t₁)) (coordinateToEuclidean (cRay ρ₁)) (coordinateToEuclidean (cRay ρ₂))
      have ht2 := dist_triangle (X_V (γ_ray t₁)) (coordinateToEuclidean (cRay ρ₂)) (X_V (γ_ray t₂))
      have ht3 := dist_triangle (coordinateToEuclidean (cRay ρ₁)) (X_V (γ_ray t₁)) (X_V (γ_ray t₂))
      have ht4 := dist_triangle (coordinateToEuclidean (cRay ρ₁)) (X_V (γ_ray t₂)) (coordinateToEuclidean (cRay ρ₂))
      rw [dist_comm (coordinateToEuclidean (cRay ρ₂)) (X_V (γ_ray t₂))] at ht2
      rw [dist_comm (coordinateToEuclidean (cRay ρ₁)) (X_V (γ_ray t₁))] at ht3
      have hd1 : dist (X_V (γ_ray t₁)) (coordinateToEuclidean (cRay ρ₁)) ≤ h_slab := by simpa [X_V, dist_eq_norm, ← map_sub] using h1
      have hd2 : dist (X_V (γ_ray t₂)) (coordinateToEuclidean (cRay ρ₂)) ≤ h_slab := by simpa [X_V, dist_eq_norm, ← map_sub] using h2
      exact ⟨by linarith only [hcc, ht3, ht4, hd1, hd2], by linarith only [hcc, ht1, ht2, hd1, hd2]⟩
    have htail_dist_c : ∀ s : Icc (0 : ℝ) 1, ∃ ρ ∈ Icc r_j r_end, dist (X_V (ν_tail s)) (coordinateToEuclidean (cRay ρ)) < B / 32 := by
      intro s
      obtain ⟨u, ⟨a, b, ha, hb, hab, rfl⟩, hlt⟩ := hν_tube s
      have heq : a • cRay r_j + b • cRay r_end = cRay (a * r_j + b * r_end) := by
        ext i; fin_cases i <;> simp [cRay] <;> ring
      refine ⟨a * r_j + b * r_end, ⟨?_, ?_⟩, ?_⟩
      · have h1 := mul_le_mul_of_nonneg_left (le_refl r_j) ha; have h2 := mul_le_mul_of_nonneg_left hrje.le hb
        have h3 : a * r_j + b * r_j = r_j := by rw [← add_mul, hab, one_mul]
        linarith only [h1, h2, h3]
      · have h1 := mul_le_mul_of_nonneg_left hrje.le ha; have h2 := mul_le_mul_of_nonneg_left (le_refl r_end) hb
        have h3 : a * r_end + b * r_end = r_end := by rw [← add_mul, hab, one_mul]
        linarith only [h1, h2, h3]
      · rw [← heq]
        show dist (coordinateToEuclidean (Y (ν_tail s).1)) (coordinateToEuclidean (a • cRay r_j + b • cRay r_end)) < B / 32
        rw [dist_eq_norm, ← map_sub]; exact hlt
    have hm_dist : dist (X_V m_j) (coordinateToEuclidean (cRay r_j)) ≤ h_slab := by
      have h1 := hray_dist_c 1; rw [γ_ray.target] at h1
      have hρ : (1 - (1 : Icc (0 : ℝ) 1).1) * r_a + (1 : Icc (0 : ℝ) 1).1 * r_j = r_j := by simp
      rw [hρ] at h1; simpa [X_V, dist_eq_norm, ← map_sub] using h1
    intro a ha b hb
    rcases ha with ⟨t₁, rfl⟩ | ⟨s₁, rfl⟩ <;> rcases hb with ⟨t₂, rfl⟩ | ⟨s₂, rfl⟩
    · -- Both on `γ_ray`!
      refine hray_sub_conn t₁ t₂ _ fun s hs => ?_
      let τ : Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one s
      have hτ_val : τ.1 = s := congrArg Subtype.val
        (projIcc_of_mem zero_le_one ⟨le_trans (le_min t₁.2.1 t₂.2.1) hs.1, hs.2.trans (max_le t₁.2.2 t₂.2.2)⟩)
      have hle_abs : |τ.1 - t₁.1| ≤ |t₂.1 - t₁.1| := by
        rw [hτ_val]; rcases le_total t₁.1 t₂.1 with h | h
        · rw [min_eq_left h, max_eq_right h] at hs; rw [abs_of_nonneg (by linarith only [hs.1]), abs_of_nonneg (by linarith only [h])]; linarith only [hs.2]
        · rw [min_eq_right h, max_eq_left h] at hs; rw [abs_of_nonpos (by linarith only [hs.2]), abs_of_nonpos (by linarith only [h])]; linarith only [hs.1]
      have h1 := (hray_dist_mono τ t₁).2
      have h2 := (hray_dist_mono t₂ t₁).1
      have hEq1 : |((1 - τ.1) * r_a + τ.1 * r_j) - ((1 - t₁.1) * r_a + t₁.1 * r_j)| = |τ.1 - t₁.1| * (r_j - r_a) := by
        rw [show ((1 - τ.1) * r_a + τ.1 * r_j) - ((1 - t₁.1) * r_a + t₁.1 * r_j) = (τ.1 - t₁.1) * (r_j - r_a) by ring,
          abs_mul, abs_of_pos (sub_pos.mpr hraj)]
      have hEq2 : |((1 - t₂.1) * r_a + t₂.1 * r_j) - ((1 - t₁.1) * r_a + t₁.1 * r_j)| = |t₂.1 - t₁.1| * (r_j - r_a) := by
        rw [show ((1 - t₂.1) * r_a + t₂.1 * r_j) - ((1 - t₁.1) * r_a + t₁.1 * r_j) = (t₂.1 - t₁.1) * (r_j - r_a) by ring,
          abs_mul, abs_of_pos (sub_pos.mpr hraj)]
      rw [hEq1] at h1; rw [hEq2] at h2
      have hmul := mul_le_mul_of_nonneg_right hle_abs (sub_nonneg.mpr hraj.le)
      linarith only [h1, h2, hmul, hh_sm, hB]
    · -- `a = γ_ray t₁`, `b = ν_tail s₂`: connect `a → m_j` along `γ_ray`, then `m_j → b` along `ν_tail`!
      obtain ⟨ρ₂, hρ₂_in, hρ₂_d⟩ := htail_dist_c s₂
      let ρ₁ := (1 - t₁.1) * r_a + t₁.1 * r_j
      have hρ₁_le : ρ₁ ≤ r_j := by dsimp only [ρ₁]; nlinarith only [t₁.2.2, hraj]
      have hdist_ab_lo : (ρ₂ - ρ₁) - B / 32 - h_slab ≤ dist (X_V (ν_tail s₂)) (X_V (γ_ray t₁)) := by
        have hcc := hdist_cRay ρ₂ ρ₁; rw [abs_of_nonneg (by linarith only [hρ₁_le, hρ₂_in.1])] at hcc
        have ht1 := dist_triangle (coordinateToEuclidean (cRay ρ₂)) (X_V (ν_tail s₂)) (X_V (γ_ray t₁))
        have ht2 := dist_triangle (coordinateToEuclidean (cRay ρ₂)) (X_V (γ_ray t₁)) (coordinateToEuclidean (cRay ρ₁))
        rw [dist_comm (coordinateToEuclidean (cRay ρ₂)) (X_V (ν_tail s₂))] at ht1
        have h1 : dist (X_V (γ_ray t₁)) (coordinateToEuclidean (cRay ρ₁)) ≤ h_slab := by simpa [X_V, dist_eq_norm, ← map_sub] using hray_dist_c t₁
        linarith only [hcc, ht1, ht2, hρ₂_d, h1]
      have hm_conn' : γ_ray 1 ∈ connectedComponentIn ((range γ_ray ∪ range ν_tail) ∩ X_V ⁻¹' ball (X_V (γ_ray t₁))
          (2 * (B / 8) + dist (X_V (ν_tail s₂)) (X_V (γ_ray t₁)))) (γ_ray t₁) := by
        refine hray_sub_conn t₁ 1 _ fun s hs => ?_
        let τ : Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one s
        have hτ_val : τ.1 = s := congrArg Subtype.val
          (projIcc_of_mem zero_le_one ⟨le_trans (le_min t₁.2.1 zero_le_one) hs.1, hs.2.trans (max_le t₁.2.2 le_rfl)⟩)
        change s ∈ Icc (min t₁.1 1) (max t₁.1 1) at hs
        rw [min_eq_left t₁.2.2, max_eq_right t₁.2.2] at hs
        have h1 := (hray_dist_mono τ t₁).2
        have hρτ : (1 - τ.1) * r_a + τ.1 * r_j ≤ r_j := by nlinarith only [τ.2.2, hraj]
        have hρτ_ge : ρ₁ ≤ (1 - τ.1) * r_a + τ.1 * r_j := by dsimp only [ρ₁]; rw [hτ_val]; nlinarith only [hs.1, hraj]
        rw [abs_of_nonneg (sub_nonneg.mpr hρτ_ge)] at h1
        linarith only [h1, hρτ, hρ₂_in.1, hdist_ab_lo, hh_sm, hB]
      have hm_conn : m_j ∈ connectedComponentIn ((range γ_ray ∪ range ν_tail) ∩ X_V ⁻¹' ball (X_V (γ_ray t₁))
          (2 * (B / 8) + dist (X_V (ν_tail s₂)) (X_V (γ_ray t₁)))) (γ_ray t₁) := by
        rwa [γ_ray.target] at hm_conn'
      have hmb_le : dist (X_V (ν_tail s₂)) (X_V m_j) < (ρ₂ - r_j) + B / 32 + h_slab := by
        have ht1 := dist_triangle (X_V (ν_tail s₂)) (coordinateToEuclidean (cRay ρ₂)) (coordinateToEuclidean (cRay r_j))
        have ht2 := dist_triangle (X_V (ν_tail s₂)) (coordinateToEuclidean (cRay r_j)) (X_V m_j)
        rw [dist_comm (coordinateToEuclidean (cRay r_j)) (X_V m_j)] at ht2
        have hcc := hdist_cRay ρ₂ r_j; rw [abs_of_nonneg (sub_nonneg.mpr hρ₂_in.1)] at hcc
        linarith only [ht1, ht2, hρ₂_d, hcc, hm_dist]
      have hma_le : dist (X_V m_j) (X_V (γ_ray t₁)) ≤ (r_j - ρ₁) + 2 * h_slab := by
        have h1 := (hray_dist_mono 1 t₁).2; rw [γ_ray.target] at h1
        have hρ : (1 - (1 : Icc (0 : ℝ) 1).1) * r_a + (1 : Icc (0 : ℝ) 1).1 * r_j = r_j := by simp
        rw [hρ, abs_of_nonneg (sub_nonneg.mpr hρ₁_le)] at h1; exact h1
      have htail_conn : ν_tail s₂ ∈ connectedComponentIn ((range γ_ray ∪ range ν_tail) ∩ X_V ⁻¹' ball (X_V (γ_ray t₁))
          (2 * (B / 8) + dist (X_V (ν_tail s₂)) (X_V (γ_ray t₁)))) m_j := by
        refine connectedComponentIn_mono m_j ?_
          (hν_tight m_j ⟨0, ν_tail.source⟩ (ν_tail s₂) (mem_range_self s₂))
        intro q hq
        refine ⟨Or.inr hq.1, mem_ball.mpr ?_⟩
        have hq_m : dist (X_V q) (X_V m_j) < 2 * (B / 32) + dist (X_V (ν_tail s₂)) (X_V m_j) := mem_ball.mp hq.2
        have htri := dist_triangle (X_V q) (X_V m_j) (X_V (γ_ray t₁))
        linarith only [htri, hq_m, hmb_le, hma_le, hdist_ab_lo, hh_sm, hB]
      rw [connectedComponentIn_eq hm_conn]; exact htail_conn
    · -- `a = ν_tail s₁`, `b = γ_ray t₂`: connect `a → m_j` along `ν_tail`, then `m_j → b` along `γ_ray`!
      obtain ⟨ρ₁, hρ₁_in, hρ₁_d⟩ := htail_dist_c s₁
      let ρ₂ := (1 - t₂.1) * r_a + t₂.1 * r_j
      have hρ₂_le : ρ₂ ≤ r_j := by dsimp only [ρ₂]; nlinarith only [t₂.2.2, hraj]
      have hdist_ab_lo : (ρ₁ - ρ₂) - B / 32 - h_slab ≤ dist (X_V (γ_ray t₂)) (X_V (ν_tail s₁)) := by
        have hcc := hdist_cRay ρ₁ ρ₂; rw [abs_of_nonneg (by linarith only [hρ₂_le, hρ₁_in.1])] at hcc
        have ht1 := dist_triangle (coordinateToEuclidean (cRay ρ₁)) (X_V (ν_tail s₁)) (X_V (γ_ray t₂))
        have ht2 := dist_triangle (coordinateToEuclidean (cRay ρ₁)) (X_V (γ_ray t₂)) (coordinateToEuclidean (cRay ρ₂))
        rw [dist_comm (coordinateToEuclidean (cRay ρ₁)) (X_V (ν_tail s₁)), dist_comm (X_V (ν_tail s₁)) (X_V (γ_ray t₂))] at ht1
        have h2 : dist (X_V (γ_ray t₂)) (coordinateToEuclidean (cRay ρ₂)) ≤ h_slab := by simpa [X_V, dist_eq_norm, ← map_sub] using hray_dist_c t₂
        linarith only [hcc, ht1, ht2, hρ₁_d, h2]
      have hma_le : dist (X_V m_j) (X_V (ν_tail s₁)) < (ρ₁ - r_j) + B / 32 + h_slab := by
        have ht1 := dist_triangle (X_V m_j) (coordinateToEuclidean (cRay r_j)) (coordinateToEuclidean (cRay ρ₁))
        have ht2 := dist_triangle (X_V m_j) (coordinateToEuclidean (cRay ρ₁)) (X_V (ν_tail s₁))
        rw [dist_comm (coordinateToEuclidean (cRay ρ₁)) (X_V (ν_tail s₁))] at ht2
        have hcc := hdist_cRay r_j ρ₁; rw [abs_of_nonpos (by linarith only [hρ₁_in.1])] at hcc
        linarith only [ht1, ht2, hρ₁_d, hcc, hm_dist]
      have hm_conn : m_j ∈ connectedComponentIn ((range γ_ray ∪ range ν_tail) ∩ X_V ⁻¹' ball (X_V (ν_tail s₁))
          (2 * (B / 8) + dist (X_V (γ_ray t₂)) (X_V (ν_tail s₁)))) (ν_tail s₁) := by
        refine connectedComponentIn_mono (ν_tail s₁) ?_
          (hν_tight (ν_tail s₁) (mem_range_self s₁) m_j ⟨0, ν_tail.source⟩)
        intro q hq
        refine ⟨Or.inr hq.1, mem_ball.mpr ?_⟩
        have hq_a : dist (X_V q) (X_V (ν_tail s₁)) < 2 * (B / 32) + dist (X_V m_j) (X_V (ν_tail s₁)) := mem_ball.mp hq.2
        linarith only [hq_a, hma_le, hdist_ab_lo, hρ₂_le, hh_sm, hB]
      have hmb_conn : γ_ray t₂ ∈ connectedComponentIn ((range γ_ray ∪ range ν_tail) ∩ X_V ⁻¹' ball (X_V (ν_tail s₁))
          (2 * (B / 8) + dist (X_V (γ_ray t₂)) (X_V (ν_tail s₁)))) m_j := by
        let g : ℝ → V := fun s => γ_ray (projIcc 0 1 zero_le_one s)
        have hconn : IsPreconnected (g '' Icc t₂.1 1) :=
          isPreconnected_Icc.image g (γ_ray.continuous.comp continuous_projIcc).continuousOn
        refine hconn.subset_connectedComponentIn
          ⟨1, right_mem_Icc.mpr t₂.2.2, by dsimp only [g]; convert γ_ray.target; exact projIcc_of_mem zero_le_one (right_mem_Icc.mpr zero_le_one)⟩
          ?_ ⟨t₂.1, left_mem_Icc.mpr t₂.2.2, by dsimp only [g]; congr 1; exact projIcc_of_mem zero_le_one t₂.2⟩
        rintro _ ⟨s, hs, rfl⟩
        refine ⟨Or.inl (mem_range_self _), mem_ball.mpr ?_⟩
        let τ : Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one s
        have hτ_val : τ.1 = s := congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨t₂.2.1.trans hs.1, hs.2⟩)
        let ρτ := (1 - τ.1) * r_a + τ.1 * r_j
        have hρτ_ge : ρ₂ ≤ ρτ := by dsimp only [ρ₂, ρτ]; rw [hτ_val]; nlinarith only [hs.1, hraj]
        have hρτ_le : ρτ ≤ r_j := by dsimp only [ρτ]; nlinarith only [τ.2.2, hraj]
        have htri1 := dist_triangle (X_V (γ_ray τ)) (coordinateToEuclidean (cRay ρτ)) (coordinateToEuclidean (cRay ρ₁))
        have htri2 := dist_triangle (X_V (γ_ray τ)) (coordinateToEuclidean (cRay ρ₁)) (X_V (ν_tail s₁))
        rw [dist_comm (coordinateToEuclidean (cRay ρ₁)) (X_V (ν_tail s₁))] at htri2
        have hcc := hdist_cRay ρτ ρ₁; rw [abs_of_nonpos (by linarith only [hρτ_le, hρ₁_in.1])] at hcc
        have hdτ : dist (X_V (γ_ray τ)) (coordinateToEuclidean (cRay ρτ)) ≤ h_slab := by simpa [X_V, dist_eq_norm, ← map_sub] using hray_dist_c τ
        linarith only [htri1, htri2, hcc, hdτ, hρ₁_d, hdist_ab_lo, hρτ_ge, hh_sm, hB]
      rw [connectedComponentIn_eq hm_conn]; exact hmb_conn
    · -- Both on `ν_tail`!
      refine connectedComponentIn_mono (ν_tail s₁) ?_
        (hν_tight (ν_tail s₁) (mem_range_self s₁) (ν_tail s₂) (mem_range_self s₂))
      intro q hq
      exact ⟨Or.inr hq.1, ball_subset_ball (by linarith only [hB]) hq.2⟩

/-- 8-line IVT middle-curve identification: if `Y a 0 2 < u_k (π (Y a 0))`, `Y a 1 2 = u_k (π (Y a 1))`,
`u_k (π (Y a 2)) < Y a 2 2` on a ball `B_0` where continuous barriers `v_lo, v_hi` never meet `u_k`,
and `(i_b, i_m, i_t)` is a permutation of `Fin 3` with `a i_b < v_lo`, `v_lo < a i_m < v_hi`, `v_hi < a i_t`,
then `i_m = 1`! -/
theorem cm1_propIII11_mid_index_eq_one
    {u_k v_lo v_hi : ℂ → ℝ} {c : ℂ} {ρ : ℝ}
    (huk_c : ContinuousOn u_k (ball c ρ)) (hvlo_c : ContinuousOn v_lo (ball c ρ)) (hvhi_c : ContinuousOn v_hi (ball c ρ))
    (hmiss : ∀ w ∈ ball c ρ, u_k w ≠ v_lo w ∧ u_k w ≠ v_hi w)
    {z : Fin 3 → ℂ} {y : Fin 3 → ℝ} (hz : ∀ i : Fin 3, z i ∈ ball c ρ)
    (hy0 : y 0 < u_k (z 0)) (hy1 : y 1 = u_k (z 1)) (hy2 : u_k (z 2) < y 2)
    {i_b i_m i_t : Fin 3} (hbm : i_b ≠ i_m) (hbt : i_b ≠ i_t) (hmt : i_m ≠ i_t)
    (hb_lo : y i_b < v_lo (z i_b)) (hm_lo : v_lo (z i_m) < y i_m)
    (hm_hi : y i_m < v_hi (z i_m)) (ht_hi : v_hi (z i_t) < y i_t) :
    i_m = 1 := by
  have hconst_sign : ∀ (v : ℂ → ℝ), ContinuousOn v (ball c ρ) → (∀ w ∈ ball c ρ, u_k w ≠ v w) →
      ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) → ∀ w₁ ∈ ball c ρ, ∀ w₂ ∈ ball c ρ,
        σ * u_k w₁ < σ * v w₁ → σ * u_k w₂ < σ * v w₂ := by
    intro v hvc hvm σ hσ w₁ hw₁ w₂ hw₂ hlt
    by_contra hle; push Not at hle
    let f : ℂ → ℝ := fun w => σ * (v w - u_k w)
    have hfc : ContinuousOn f (ball c ρ) := continuousOn_const.mul (hvc.sub huk_c)
    have h0_mem : (0 : ℝ) ∈ Icc (f w₂) (f w₁) :=
      ⟨by dsimp only [f]; linarith only [hle], by dsimp only [f]; linarith only [hlt]⟩
    obtain ⟨w, hwB, hw0⟩ := ((convex_ball c ρ).isPreconnected.image f hfc).Icc_subset
      (mem_image_of_mem f hw₂) (mem_image_of_mem f hw₁) h0_mem
    have hσne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    exact hvm w hwB (by linarith only [(mul_eq_zero.mp hw0).resolve_left hσne])
  by_contra hne
  have hcase : i_b = 1 ∨ i_t = 1 := by revert hbm hbt hmt hne; fin_cases i_b <;> fin_cases i_m <;> fin_cases i_t <;> decide
  rcases hcase with rfl | rfl
  · -- `i_b = 1` → `u_k < v_lo` everywhere on `ball c ρ`!
    have huv_lo : ∀ w ∈ ball c ρ, u_k w < v_lo w := fun w hw => by
      simpa using hconst_sign v_lo hvlo_c (fun x hx => (hmiss x hx).1) 1 (Or.inl rfl) (z 1) (hz 1) w hw (by linarith only [hy1, hb_lo])
    have him_or : i_m = 0 ∨ i_m = 2 := by revert hne; fin_cases i_m <;> decide
    rcases him_or with rfl | rfl
    · linarith only [hy0, huv_lo (z 0) (hz 0), hm_lo]
    · have hit0 : i_t = 0 := by revert hbt hmt; fin_cases i_t <;> decide
      subst hit0
      have huv_hi : ∀ w ∈ ball c ρ, v_hi w < u_k w := fun w hw => by
        have h := hconst_sign v_hi hvhi_c (fun x hx => (hmiss x hx).2) (-1) (Or.inr rfl) (z 0) (hz 0) w hw (by linarith only [hy0, ht_hi])
        linarith only [h]
      linarith only [hy2, huv_hi (z 2) (hz 2), hm_hi]
  · -- `i_t = 1` → `v_hi < u_k` everywhere on `ball c ρ`!
    have huv_hi : ∀ w ∈ ball c ρ, v_hi w < u_k w := fun w hw => by
      have h := hconst_sign v_hi hvhi_c (fun x hx => (hmiss x hx).2) (-1) (Or.inr rfl) (z 1) (hz 1) w hw (by linarith only [hy1, ht_hi])
      linarith only [h]
    have him_or : i_m = 0 ∨ i_m = 2 := by revert hne; fin_cases i_m <;> decide
    rcases him_or with rfl | rfl
    · have hib2 : i_b = 2 := by revert hbm hbt; fin_cases i_b <;> decide
      subst hib2
      have huv_lo : ∀ w ∈ ball c ρ, u_k w < v_lo w := fun w hw => by
        simpa using hconst_sign v_lo hvlo_c (fun x hx => (hmiss x hx).1) 1 (Or.inl rfl) (z 2) (hz 2) w hw (by linarith only [hy2, hb_lo])
      linarith only [hy0, huv_lo (z 0) (hz 0), hm_lo]
    · linarith only [hy2, huv_hi (z 2) (hz 2), hm_hi]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_propIII11_cos_pi_div_eight_bounds
#print axioms TwoAxisHelicoid.cm1_propIII11_tube_pair_separated
#print axioms TwoAxisHelicoid.cm1_propIII11_graph_plus_tail_tight
#print axioms TwoAxisHelicoid.cm1_propIII11_mid_index_eq_one
