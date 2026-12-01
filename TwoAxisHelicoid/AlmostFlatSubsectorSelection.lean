import TwoAxisHelicoid.AlmostFlatSubsectorTotalCurvature

/-!
# CM I Cor II.1.23, steps T2, T4, T5: selecting an almost flat subsector

On the parameter strip of Lemma II.1.1:
* `almost_flat_arclength_points`: points `σ 0 = 0 ≤ σ 1 ≤ …` of the base curve
  with `Length(γ|[0, σ i]) = i Δ` (intermediate value theorem);
* `almost_flat_total_curvature_split` and `almost_flat_pigeonhole` (II.1.25):
  some arc `[σ i, σ (i+1)]` carries at most `1/n` of the total curvature;
* `almost_flat_turning_from_length` and `almost_flat_turning_select` (II.1.27):
  `k_g ≥ 1/(2r₁)` gives `∫ k_g ≥ Length/(2r₁)`, and a sub-arc can be chosen whose
  level curvature at a given level `t₀` is a prescribed value;
* `almost_flat_subarc_turning` (II.1.28): along the levels `t ≥ t₀` the level
  curvature of the sub-arc only grows by half of its total curvature;
* `almost_flat_subarc_length` (II.1.28): `ℓ(t) ≤ (2r₁ + t) ∫ k_g(t)` on the
  sub-arc, from the Riccati lower bound (II.1.26).

The disjointness of the subsectors used by CM is replaced by additivity of the
parameter integrals, so nothing here needs the sectors to be embedded.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter MeasureTheory
open scoped ContDiff Interval Topology BigOperators

/-- The level-`0` arc length `s ↦ ∫₀ˢ J(0, σ) dσ` is strictly increasing and continuous. -/
theorem almost_flat_base_arclength_strictMono {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
    (positive : ∀ z, 0 < J z) :
    StrictMono (fun s => almostFlatLevelLength J 0 s 0) ∧
      Continuous (fun s => almostFlatLevelLength J 0 s 0) := by
  have slice := almost_flat_slice_continuous smooth.continuous 0
  have deriv : ∀ s, HasDerivAt (fun s => almostFlatLevelLength J 0 s 0)
      (J (polarParameterCLM (0, s))) s :=
    fun s => (slice.integral_hasStrictDerivAt 0 s).hasDerivAt
  refine ⟨strictMono_of_deriv_pos (fun s => ?_), continuous_iff_continuousAt.mpr
    (fun s => (deriv s).continuousAt)⟩
  rw [(deriv s).deriv]
  exact positive _

/-- Points of the base curve at arc lengths `0, Δ, 2Δ, …, nΔ`. -/
theorem almost_flat_arclength_points {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
    (positive : ∀ z, 0 < J z) {L Δ : ℝ} (hL : 0 ≤ L) (hΔ : 0 ≤ Δ) {n : ℕ}
    (enough : n * Δ ≤ almostFlatLevelLength J 0 L 0) :
    ∃ σ : ℕ → ℝ, Monotone σ ∧ σ 0 = 0 ∧ (∀ i, σ i ∈ Icc 0 L) ∧
      ∀ i ≤ n, almostFlatLevelLength J 0 (σ i) 0 = i * Δ := by
  obtain ⟨mono, continuous⟩ := almost_flat_base_arclength_strictMono smooth positive
  have zero : almostFlatLevelLength J 0 0 0 = 0 := by simp [almostFlatLevelLength]
  have exists_point : ∀ i : ℕ, ∃ s ∈ Icc 0 L,
      almostFlatLevelLength J 0 s 0 = (min i n : ℕ) * Δ := by
    intro i
    have target : ((min i n : ℕ) : ℝ) * Δ ∈ Icc (almostFlatLevelLength J 0 0 0)
        (almostFlatLevelLength J 0 L 0) := by
      rw [zero]
      refine ⟨by positivity, le_trans ?_ enough⟩
      apply mul_le_mul_of_nonneg_right _ hΔ
      exact_mod_cast min_le_right i n
    obtain ⟨s, hs, value⟩ := intermediate_value_Icc hL continuous.continuousOn target
    exact ⟨s, hs, value⟩
  choose σ hσ hvalue using exists_point
  refine ⟨σ, ?_, ?_, fun i => hσ i, ?_⟩
  · intro i j hij
    apply mono.le_iff_le.mp
    change almostFlatLevelLength J 0 (σ i) 0 ≤ almostFlatLevelLength J 0 (σ j) 0
    rw [hvalue i, hvalue j]
    apply mul_le_mul_of_nonneg_right _ hΔ
    exact_mod_cast min_le_min_right n hij
  · apply mono.injective
    change almostFlatLevelLength J 0 (σ 0) 0 = almostFlatLevelLength J 0 0 0
    rw [hvalue 0, zero]
    simp
  · intro i hi
    rw [hvalue i, min_eq_left hi]

/-- Additivity of the total curvature in the lateral variable. -/
theorem almost_flat_total_curvature_split {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
    (positive : ∀ z, 0 < J z) (t₁ t₂ a b c : ℝ) :
    almostFlatTotalCurvature J t₁ t₂ a c =
      almostFlatTotalCurvature J t₁ t₂ a b + almostFlatTotalCurvature J t₁ t₂ b c := by
  have G : Continuous fun z => almostFlatPotential J z * J z :=
    (almost_flat_potential_smooth smooth positive).continuous.mul smooth.continuous
  unfold almostFlatTotalCurvature
  rw [← intervalIntegral.integral_add
    ((almost_flat_level_integral_continuous G a b).intervalIntegrable _ _)
    ((almost_flat_level_integral_continuous G b c).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro t _
  simp only
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((almost_flat_slice_continuous G t).intervalIntegrable _ _)
    ((almost_flat_slice_continuous G t).intervalIntegrable _ _)).symm

/-- The total curvature of a sub-box is nonnegative where `V ≥ 0`. -/
theorem almost_flat_total_curvature_nonneg {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
    (positive : ∀ z, 0 < J z) {t₁ t₂ a b : ℝ} (ht : t₁ ≤ t₂) (hab : a ≤ b)
    (nonneg : ∀ z ∈ almostFlatBox t₁ t₂ a b, 0 ≤ almostFlatPotential J z) :
    0 ≤ almostFlatTotalCurvature J t₁ t₂ a b := by
  have G : Continuous fun z => almostFlatPotential J z * J z :=
    (almost_flat_potential_smooth smooth positive).continuous.mul smooth.continuous
  apply almost_flat_integral_nonneg_Ioo ht
    ((almost_flat_level_integral_continuous G a b).intervalIntegrable _ _)
  intro t htt
  exact almost_flat_level_potential_nonneg smooth positive hab nonneg htt

/-- (II.1.25): some arc of a subdivision carries at most `1/n` of the total curvature. -/
theorem almost_flat_pigeonhole {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
    (positive : ∀ z, 0 < J z) {t₁ t₂ L : ℝ} (ht : t₁ ≤ t₂) {σ : ℕ → ℝ}
    (σ0 : σ 0 = 0) (range : ∀ i, σ i ∈ Icc 0 L) {n : ℕ} (hn : 0 < n)
    (nonneg : ∀ z ∈ almostFlatBox t₁ t₂ 0 L, 0 ≤ almostFlatPotential J z) :
    ∃ i < n, almostFlatTotalCurvature J t₁ t₂ (σ i) (σ (i + 1)) ≤
      almostFlatTotalCurvature J t₁ t₂ 0 L / n := by
  have telescope : ∀ k : ℕ, (∑ i ∈ Finset.range k, almostFlatTotalCurvature J t₁ t₂ (σ i) (σ (i + 1))) =
      almostFlatTotalCurvature J t₁ t₂ (σ 0) (σ k) := by
    intro k
    induction k with
    | zero => simp [almostFlatTotalCurvature]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih,
        ← almost_flat_total_curvature_split smooth positive t₁ t₂ (σ 0) (σ k) (σ (k + 1))]
  have tail : 0 ≤ almostFlatTotalCurvature J t₁ t₂ (σ n) L :=
    almost_flat_total_curvature_nonneg smooth positive ht (range n).2 (fun z hz =>
      nonneg z ⟨hz.1, hz.2.1, (range n).1.trans_lt hz.2.2.1, hz.2.2.2⟩)
  have total : (∑ i ∈ Finset.range n, almostFlatTotalCurvature J t₁ t₂ (σ i) (σ (i + 1))) ≤
      almostFlatTotalCurvature J t₁ t₂ 0 L := by
    rw [telescope n, σ0, almost_flat_total_curvature_split smooth positive t₁ t₂ 0 (σ n) L]
    linarith
  by_contra none
  push Not at none
  have strict : (∑ _i ∈ Finset.range n, almostFlatTotalCurvature J t₁ t₂ 0 L / n) <
      ∑ i ∈ Finset.range n, almostFlatTotalCurvature J t₁ t₂ (σ i) (σ (i + 1)) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hn.ne')
      (fun i hi => none i (Finset.mem_range.mp hi))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at strict
  have npos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [mul_div_cancel₀ _ npos.ne'] at strict
  linarith

/-- `k_g ≥ 1/(2r₁)` on the base gives `∫ k_g ≥ Length/(2r₁)`. -/
theorem almost_flat_turning_from_length {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J) {α β r₁ : ℝ}
    (hαβ : α ≤ β) (hr : 0 < r₁)
    (kg : ∀ s ∈ Icc α β,
      J (polarParameterCLM (0, s)) ≤ 2 * r₁ * radialPartial J (polarParameterCLM (0, s))) :
    almostFlatLevelLength J α β 0 / (2 * r₁) ≤ almostFlatLevelCurvature J α β 0 := by
  have c1 := almost_flat_slice_continuous smooth.continuous 0
  have c2 := almost_flat_slice_continuous (radialPartial_smooth smooth).continuous 0
  rw [div_le_iff₀ (by positivity), almostFlatLevelCurvature, almostFlatLevelLength,
    ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on hαβ ?_ ?_ ?_
  · exact c1.intervalIntegrable _ _
  · exact (c2.mul continuous_const).intervalIntegrable _ _
  · intro s hs
    have := kg s hs
    linarith

/-- (II.1.27): choosing a sub-arc with prescribed level curvature at level `t₀`. -/
theorem almost_flat_turning_select {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
    (positive : ∀ z, 0 < J z) {L R α β t₀ κ₀ : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ L)
    (ht₀ : t₀ ∈ Icc 0 R) (hκ : 0 ≤ κ₀)
    (nonneg : ∀ z ∈ almostFlatBox 0 R 0 L, 0 ≤ almostFlatPotential J z)
    (enough : κ₀ ≤ almostFlatLevelCurvature J α β 0) :
    ∃ s ∈ Icc α β, almostFlatLevelCurvature J α s t₀ = κ₀ := by
  have mono := almost_flat_level_curvature_monotoneOn smooth positive hαβ
    (s₁ := α) (s₂ := β) (R := R)
    (fun z hz => nonneg z ⟨hz.1, hz.2.1, hα.trans_lt hz.2.2.1, hz.2.2.2.trans_le hβ⟩)
  have grow := mono ⟨le_rfl, ht₀.1.trans ht₀.2⟩ ht₀ ht₀.1
  have c2 := almost_flat_slice_continuous (radialPartial_smooth smooth).continuous t₀
  have continuous : Continuous fun s => almostFlatLevelCurvature J α s t₀ :=
    continuous_iff_continuousAt.mpr fun s => (c2.integral_hasStrictDerivAt α s).hasDerivAt.continuousAt
  have target : κ₀ ∈ Icc (almostFlatLevelCurvature J α α t₀) (almostFlatLevelCurvature J α β t₀) := by
    refine ⟨?_, enough.trans grow⟩
    simp [almostFlatLevelCurvature, hκ]
  obtain ⟨s, hs, value⟩ := intermediate_value_Icc hαβ continuous.continuousOn target
  exact ⟨s, hs, value⟩

/-- (II.1.28), turning: the level curvature grows by half the total curvature. -/
theorem almost_flat_subarc_turning {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
    (positive : ∀ z, 0 < J z) (α s t₀ t : ℝ) :
    almostFlatLevelCurvature J α s t =
      almostFlatLevelCurvature J α s t₀ + (1 / 2) * almostFlatTotalCurvature J t₀ t α s := by
  have e1 := almost_flat_level_curvature_eq smooth positive α s t
  have e0 := almost_flat_level_curvature_eq smooth positive α s t₀
  have G : Continuous fun z => almostFlatPotential J z * J z :=
    (almost_flat_potential_smooth smooth positive).continuous.mul smooth.continuous
  have split : almostFlatTotalCurvature J 0 t α s =
      almostFlatTotalCurvature J 0 t₀ α s + almostFlatTotalCurvature J t₀ t α s := by
    unfold almostFlatTotalCurvature
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((almost_flat_level_integral_continuous G α s).intervalIntegrable _ _)
      ((almost_flat_level_integral_continuous G α s).intervalIntegrable _ _)).symm
  rw [e1, split, e0]
  ring

/-- (II.1.28), length: `ℓ(t) ≤ (2r₁ + t) ∫ k_g(t)` on a sub-arc with `k_g ≥ 1/(2r₁)`. -/
theorem almost_flat_subarc_length {J : ℂ → ℝ} (smooth : ContDiff ℝ ∞ J)
    (positive : ∀ z, 0 < J z) {L R α s r₁ t : ℝ} (hα : 0 ≤ α) (hαs : α ≤ s) (hs : s ≤ L)
    (ht : t ∈ Icc 0 R) (hr : 0 < r₁)
    (nonneg : ∀ z ∈ almostFlatBox 0 R 0 L, 0 ≤ almostFlatPotential J z)
    (kg : ∀ σ ∈ Icc α s,
      J (polarParameterCLM (0, σ)) ≤ 2 * r₁ * radialPartial J (polarParameterCLM (0, σ))) :
    almostFlatLevelLength J α s t ≤ (2 * r₁ + t) * almostFlatLevelCurvature J α s t := by
  have c1 := almost_flat_slice_continuous smooth.continuous t
  have c2 := almost_flat_slice_continuous (radialPartial_smooth smooth).continuous t
  rw [almostFlatLevelCurvature, almostFlatLevelLength, ← intervalIntegral.integral_const_mul]
  apply almost_flat_integral_mono_Ioo hαs (c1.intervalIntegrable _ _)
    ((continuous_const.mul c2).intervalIntegrable _ _)
  intro σ hσ
  have inside : ∀ τ ∈ Ioo 0 R, 0 ≤ almostFlatPotential J (polarParameterCLM (τ, σ)) := by
    intro τ hτ
    apply nonneg
    simp only [almostFlatBox, mem_ofPred_eq, polarParameterCLM_re, polarParameterCLM_im]
    exact ⟨hτ.1, hτ.2, hα.trans_lt hσ.1, hσ.2.trans_le hs⟩
  have kσ := kg σ ⟨hσ.1.le, hσ.2.le⟩
  have J0 := positive (polarParameterCLM (0, σ))
  have k0 : 0 < radialPartial J (polarParameterCLM (0, σ)) := by nlinarith
  have riccati := almost_flat_riccati_lower smooth positive k0 inside t ht
  have ray := (almost_flat_ray_lower smooth positive inside t ht).2
  have ratio : J (polarParameterCLM (0, σ)) / radialPartial J (polarParameterCLM (0, σ)) ≤ 2 * r₁ := by
    rw [div_le_iff₀ k0]
    linarith
  have kt : 0 ≤ radialPartial J (polarParameterCLM (t, σ)) := k0.le.trans ray
  calc J (polarParameterCLM (t, σ))
      ≤ (J (polarParameterCLM (0, σ)) / radialPartial J (polarParameterCLM (0, σ)) + t) *
          radialPartial J (polarParameterCLM (t, σ)) := riccati
    _ ≤ (2 * r₁ + t) * radialPartial J (polarParameterCLM (t, σ)) :=
        mul_le_mul_of_nonneg_right (by linarith) kt

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_arclength_points
#print axioms TwoAxisHelicoid.almost_flat_pigeonhole
#print axioms TwoAxisHelicoid.almost_flat_turning_from_length
#print axioms TwoAxisHelicoid.almost_flat_turning_select
#print axioms TwoAxisHelicoid.almost_flat_subarc_turning
#print axioms TwoAxisHelicoid.almost_flat_subarc_length
