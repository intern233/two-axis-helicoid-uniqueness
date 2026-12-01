import TwoAxisHelicoid.CM1LemmaI011Turn

/-!
# CM I Proposition III.1.1 — 360° Attached Compass Router

Modular 360° compass router used by `TwoAxisHelicoid.CM1PropIII11Attach.cm1_propIII11_exact_target_attached`.
Routes the initial backward bridge `(p₀, x₀, y₀, γ₀)` from `backwardBridgeCenter B` to a launch
point `p_k` (`‖p_k‖ ≤ 360 * B`) facing an arbitrary horizontal target `w_Z` (`‖w_Z‖ ≥ 1990 * B`),
while preserving the explicit local attachment path
`JoinedIn {q ∈ U | ‖X (Z q)‖ < 385 * B} p x_k.1`.

Split cleanly into West, North/South, and East sector helpers so every proof stays compact.
Non-circular: imports ONLY `TwoAxisHelicoid.CM1LemmaI011Turn`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace ComplexConjugate

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Elementary horizontal geometry helpers -/

private lemma cm1_route_coord_le (v : Fin 3 → ℝ) (i : Fin 3) :
    |v i| ≤ ‖coordinateToEuclidean v‖ := by
  have hsq : |v i| ^ 2 ≤ ‖coordinateToEuclidean v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hi : |v i| ^ 2 = ‖coordinateToEuclidean v i‖ ^ 2 := by
      simp [coordinateToEuclidean_apply, Real.norm_eq_abs]
    rw [hi]
    exact Finset.single_le_sum (f := fun j : Fin 3 => ‖coordinateToEuclidean v j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith only [hsq, abs_nonneg (v i), norm_nonneg (coordinateToEuclidean v)]

private lemma cm1_route_inner_horiz (v e : Fin 3 → ℝ) (he2 : e 2 = 0) :
    ⟪coordinateToEuclidean v, coordinateToEuclidean e⟫ = v 0 * e 0 + v 1 * e 1 := by
  rw [PiLp.inner_apply]; simp [Fin.sum_univ_three, he2]; ring

private lemma cm1_route_norm_xy_le {v : Fin 3 → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hsq : (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 ≤ R ^ 2) :
    ‖coordinateToEuclidean v‖ ≤ R := by
  have h : ‖coordinateToEuclidean v‖ ^ 2 ≤ R ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    exact hsq
  nlinarith only [h, hR, norm_nonneg (coordinateToEuclidean v)]

private lemma cm1_route_tube_inner_le {p₀ p₁ e q : Fin 3 → ℝ} {B : ℝ}
    (he_unit : ‖coordinateToEuclidean e‖ = 1)
    (hdir : ⟪coordinateToEuclidean (p₀ - p₁), coordinateToEuclidean e⟫ ≤ 0)
    (htube : ∃ u ∈ segment ℝ p₀ p₁, ‖coordinateToEuclidean (q - u)‖ < B / 8) :
    ⟪coordinateToEuclidean (q - p₁), coordinateToEuclidean e⟫ ≤ B / 8 := by
  obtain ⟨u, ⟨s, t, hs, ht, hst, rfl⟩, hlt⟩ := htube
  have hu : (s • p₀ + t • p₁) - p₁ = s • (p₀ - p₁) := by
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (p₁ i) * hst
  have h1 : ⟪coordinateToEuclidean ((s • p₀ + t • p₁) - p₁), coordinateToEuclidean e⟫ ≤ 0 := by
    rw [hu, map_smul, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hs hdir
  have h2 : |⟪coordinateToEuclidean (q - (s • p₀ + t • p₁)), coordinateToEuclidean e⟫| ≤ B / 8 := by
    have hcs := abs_real_inner_le_norm (coordinateToEuclidean (q - (s • p₀ + t • p₁)))
      (coordinateToEuclidean e)
    rw [he_unit, mul_one] at hcs
    exact hcs.trans hlt.le
  have hsplit : q - p₁ = (q - (s • p₀ + t • p₁)) + ((s • p₀ + t • p₁) - p₁) := by abel
  rw [hsplit, map_add, inner_add_left]
  linarith only [(abs_le.mp h2).2, h1]

private lemma cm1_route_tube_box {p₀ p₁ q : Fin 3 → ℝ} {B : ℝ}
    (htube : ∃ u ∈ segment ℝ p₀ p₁, ‖coordinateToEuclidean (q - u)‖ < B / 8) :
    min (p₀ 0) (p₁ 0) - B / 8 ≤ q 0 ∧ q 0 ≤ max (p₀ 0) (p₁ 0) + B / 8 ∧
    min (p₀ 1) (p₁ 1) - B / 8 ≤ q 1 ∧ q 1 ≤ max (p₀ 1) (p₁ 1) + B / 8 := by
  obtain ⟨u, ⟨s, t, hs, ht, hst, rfl⟩, hlt⟩ := htube
  have h0 := (cm1_route_coord_le (q - (s • p₀ + t • p₁)) 0).trans hlt.le
  have h1 := (cm1_route_coord_le (q - (s • p₀ + t • p₁)) 1).trans hlt.le
  have hconv : ∀ a b : ℝ, min a b ≤ s * a + t * b ∧ s * a + t * b ≤ max a b := fun a b => by
    have ha1 := mul_le_mul_of_nonneg_left (min_le_left a b) hs
    have hb1 := mul_le_mul_of_nonneg_left (min_le_right a b) ht
    have hc1 : s * min a b + t * min a b = min a b := by rw [← add_mul, hst, one_mul]
    have ha2 := mul_le_mul_of_nonneg_left (le_max_left a b) hs
    have hb2 := mul_le_mul_of_nonneg_left (le_max_right a b) ht
    have hc2 : s * max a b + t * max a b = max a b := by rw [← add_mul, hst, one_mul]
    exact ⟨by linarith only [ha1, hb1, hc1], by linarith only [ha2, hb2, hc2]⟩
  have hu0 := hconv (p₀ 0) (p₁ 0)
  have hu1 := hconv (p₀ 1) (p₁ 1)
  change |q 0 - (s * p₀ 0 + t * p₁ 0)| ≤ B / 8 at h0
  change |q 1 - (s * p₀ 1 + t * p₁ 1)| ≤ B / 8 at h1
  exact ⟨by linarith only [(abs_le.mp h0).1, hu0.1], by linarith only [(abs_le.mp h0).2, hu0.2],
    by linarith only [(abs_le.mp h1).1, hu1.1], by linarith only [(abs_le.mp h1).2, hu1.2]⟩

private lemma cm1_route_concat_mem {X : Type*} [TopologicalSpace X] {a b c d : X}
    (γ : Path a b) (ν₁ : Path a c) (ν₂ : Path b d) (t : Icc (0 : ℝ) 1) :
    (ν₁.symm.trans (γ.trans ν₂)) t ∈ range γ ∪ range ν₁ ∪ range ν₂ := by
  have htr : ∀ {u v w : X} (p : Path u v) (q : Path v w) (s : Icc (0 : ℝ) 1),
      (p.trans q) s ∈ range p ∪ range q := fun p q s => by
    show (if (s : ℝ) ≤ 1 / 2 then p (projIcc 0 1 zero_le_one (2 * s.1))
      else q (projIcc 0 1 zero_le_one (2 * s.1 - 1))) ∈ range p ∪ range q
    split_ifs
    · exact Or.inl (mem_range_self _)
    · exact Or.inr (mem_range_self _)
  rcases htr ν₁.symm (γ.trans ν₂) t with ⟨s, hs⟩ | ⟨s, hs⟩
  · exact Or.inl (Or.inr ⟨unitInterval.symm s, hs⟩)
  · rw [← hs]
    rcases htr γ ν₂ s with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h

private lemma cm1_route_joined_trans_path {M : Type*} [TopologicalSpace M]
    {U : Set M} {hUopen : IsOpen U} {S : Set M} {p : M} {x y : (⟨U, hUopen⟩ : TopologicalSpace.Opens M)}
    (hpx : JoinedIn S p x.1) (ν : Path x y) (hνS : ∀ t, (ν t).1 ∈ S) :
    JoinedIn S p y.1 :=
  hpx.trans ⟨ν.map continuous_subtype_val, hνS⟩

private lemma cm1_route_tube_acc {M : Type*} [TopologicalSpace M]
    {Z : M → Fin 3 → ℝ} {U : Set M} {hUopen : IsOpen U} {B : ℝ} (hB : 0 < B)
    {a₁ a₂ : Fin 3 → ℝ} {q : (⟨U, hUopen⟩ : TopologicalSpace.Opens M)}
    (ha₁ : ‖coordinateToEuclidean a₁‖ ≤ 375 * B) (ha₂ : ‖coordinateToEuclidean a₂‖ ≤ 375 * B)
    (htube : ∃ u ∈ segment ℝ a₁ a₂, ‖coordinateToEuclidean (Z q.1 - u)‖ < B / 8) :
    q.1 ∈ {x : M | x ∈ U ∧ ‖coordinateToEuclidean (Z x)‖ < 385 * B} := by
  obtain ⟨u, ⟨s, t, hs, ht, hst, rfl⟩, hlt⟩ := htube
  refine ⟨q.2, ?_⟩
  have hu : ‖coordinateToEuclidean (s • a₁ + t • a₂)‖ ≤ 375 * B := by
    rw [map_add, map_smul, map_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
    have h1 := mul_le_mul_of_nonneg_left ha₁ hs
    have h2 := mul_le_mul_of_nonneg_left ha₂ ht
    have h3 : s * (375 * B) + t * (375 * B) = 375 * B := by rw [← add_mul, hst, one_mul]
    linarith only [h1, h2, h3]
  have htri : ‖coordinateToEuclidean (Z q.1)‖ ≤
      ‖coordinateToEuclidean (Z q.1 - (s • a₁ + t • a₂))‖ + ‖coordinateToEuclidean (s • a₁ + t • a₂)‖ := by
    conv_lhs => rw [show Z q.1 = (Z q.1 - (s • a₁ + t • a₂)) + (s • a₁ + t • a₂) by abel, map_add]
    exact norm_add_le _ _
  linarith only [htri, hlt, hu, hB]

/-! ### 2. Sector helpers: West, North/South, East -/

private lemma cm1_route_west_halfspace
    {M : Type*} [TopologicalSpace M] {Z : M → Fin 3 → ℝ} {U : Set M} {hUopen : IsOpen U}
    {r B : ℝ} (hr : 0 < r) (hgap : 64 * r < B)
    {x₀ y₀ x₁ y₁ : (⟨U, hUopen⟩ : TopologicalSpace.Opens M)}
    (γ₀ : Path x₀ y₀) (ν1a : Path x₀ x₁) (ν1b : Path y₀ y₁)
    (hγ₀_box : ∀ t, -3 * B - 4 * r ≤ Z (γ₀ t).1 0 ∧ Z (γ₀ t).1 0 ≤ 4 * B ∧ |Z (γ₀ t).1 1| ≤ 4 * B ∧
      ‖coordinateToEuclidean (Z (γ₀ t).1)‖ < 6 * B)
    (hν1a_t : ∀ t, ∃ u ∈ segment ℝ (backwardBridgeCenter B) (![-16 * B, 0, 0] : Fin 3 → ℝ),
      ‖coordinateToEuclidean (Z (ν1a t).1 - u)‖ < B / 8)
    (hν1b_t : ∀ t, ∃ u ∈ segment ℝ (backwardBridgeCenter B) (![-16 * B, 0, 0] : Fin 3 → ℝ),
      ‖coordinateToEuclidean (Z (ν1b t).1 - u)‖ < B / 8)
    {w_Z : Fin 3 → ℝ} (hwZ_2 : w_Z 2 = 0)
    (hwZ_norm : 1990 * B ≤ ‖coordinateToEuclidean w_Z‖)
    (hwZ_sq : (1990 * B) ^ 2 ≤ (w_Z 0) ^ 2 + (w_Z 1) ^ 2)
    (hwest : |w_Z 1| ≤ |w_Z 0| ∧ w_Z 0 ≤ 0) :
    let p₁ : Fin 3 → ℝ := ![-16 * B, 0, 0]
    let L_k := ‖coordinateToEuclidean (w_Z - p₁)‖
    let e_Z := L_k⁻¹ • (w_Z - p₁)
    ∀ t, ⟪coordinateToEuclidean (Z ((ν1a.symm.trans (γ₀.trans ν1b)) t).1 - p₁),
      coordinateToEuclidean e_Z⟫ ≤ B / 5 := by
  intro p₁ L_k e_Z
  have hB : 0 < B := by linarith only [hr, hgap]
  have hw0_big : 1400 * B ≤ -w_Z 0 := by
    have h1 : (w_Z 1) ^ 2 ≤ (-w_Z 0) ^ 2 := by
      rw [← sq_abs, ← sq_abs (-w_Z 0), abs_neg]; exact pow_le_pow_left₀ (abs_nonneg _) hwest.1 2
    nlinarith only [h1, hwZ_sq, hwest.2, hB]
  have hLk_ge : 1970 * B ≤ L_k := by
    have htri : ‖coordinateToEuclidean w_Z‖ ≤ L_k + ‖coordinateToEuclidean p₁‖ := by
      conv_lhs => rw [show w_Z = (w_Z - p₁) + p₁ by abel, map_add]
      exact norm_add_le _ _
    have hp1_16 : ‖coordinateToEuclidean p₁‖ ≤ 16 * B :=
      cm1_route_norm_xy_le (by positivity) (by change (-16 * B) ^ 2 + 0 ^ 2 + 0 ^ 2 ≤ _; nlinarith only [hB])
    linarith only [htri, hwZ_norm, hp1_16, hB]
  have hLk_pos : 0 < L_k := by linarith only [hLk_ge, hB]
  have heZ_2 : e_Z 2 = 0 := by change L_k⁻¹ * (w_Z 2 - p₁ 2) = 0; rw [hwZ_2]; simp [p₁]
  have heZ_unit : ‖coordinateToEuclidean e_Z‖ = 1 := by
    rw [show e_Z = L_k⁻¹ • (w_Z - p₁) from rfl, map_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hLk_pos.le), inv_mul_cancel₀ hLk_pos.ne']
  have heZ0_neg : e_Z 0 ≤ -13 / 20 := by
    have hsq_L : L_k ^ 2 = (w_Z 0 + 16 * B) ^ 2 + (w_Z 1) ^ 2 := by
      dsimp only [L_k]; rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      change (w_Z 0 - (-16 * B)) ^ 2 + (w_Z 1 - 0) ^ 2 + (w_Z 2 - 0) ^ 2 = (w_Z 0 + 16 * B) ^ 2 + (w_Z 1) ^ 2
      rw [hwZ_2]; ring
    have h1 : (w_Z 1) ^ 2 ≤ (-w_Z 0) ^ 2 := by
      rw [← sq_abs, ← sq_abs (-w_Z 0), abs_neg]; exact pow_le_pow_left₀ (abs_nonneg _) hwest.1 2
    have hL_le : L_k ≤ 3 / 2 * (-w_Z 0 - 16 * B) := by nlinarith only [hsq_L, h1, hw0_big, hB, hLk_pos]
    have hmul : e_Z 0 * L_k = w_Z 0 + 16 * B := by
      change L_k⁻¹ * (w_Z 0 - -16 * B) * L_k = w_Z 0 + 16 * B
      field_simp [hLk_pos.ne']; ring
    nlinarith only [hmul, hL_le, hw0_big, hB, hLk_pos]
  have heZ1_le : |e_Z 1| ≤ 1 := (cm1_route_coord_le e_Z 1).trans heZ_unit.le
  intro t
  rcases cm1_route_concat_mem γ₀ ν1a ν1b t with (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩
  · rw [← hs, cm1_route_inner_horiz _ e_Z heZ_2]
    change (Z (γ₀ s).1 0 - -16 * B) * e_Z 0 + (Z (γ₀ s).1 1 - 0) * e_Z 1 ≤ B / 5
    have hbox := hγ₀_box s
    have hterm1 : (Z (γ₀ s).1 0 + 16 * B) * e_Z 0 ≤ (12 * B) * (-13 / 20) := by
      nlinarith only [hbox.1, hr, hgap, heZ0_neg]
    have hterm2 : Z (γ₀ s).1 1 * e_Z 1 ≤ 4 * B := by
      have := mul_le_mul (hbox.2.2.1) heZ1_le (abs_nonneg _) (by positivity)
      rw [← abs_mul] at this; linarith only [(abs_le.mp this).2]
    linarith only [hterm1, hterm2, hB]
  · rw [← hs]
    refine (cm1_route_tube_inner_le heZ_unit ?_ (hν1a_t s)).trans (by linarith only [hB])
    rw [cm1_route_inner_horiz _ e_Z heZ_2]
    change (-3 * B - -16 * B) * e_Z 0 + (0 - 0) * e_Z 1 ≤ 0
    nlinarith only [heZ0_neg, hB]
  · rw [← hs]
    refine (cm1_route_tube_inner_le heZ_unit ?_ (hν1b_t s)).trans (by linarith only [hB])
    rw [cm1_route_inner_horiz _ e_Z heZ_2]
    change (-3 * B - -16 * B) * e_Z 0 + (0 - 0) * e_Z 1 ≤ 0
    nlinarith only [heZ0_neg, hB]

private lemma cm1_route_ns_halfspace
    {M : Type*} [TopologicalSpace M] {Z : M → Fin 3 → ℝ} {U : Set M} {hUopen : IsOpen U}
    {B sg : ℝ} (hB : 0 < B) (hsg_sq : sg ^ 2 = 1)
    {x₂ y₂ x₃ y₃ : (⟨U, hUopen⟩ : TopologicalSpace.Opens M)}
    (γ₂ : Path x₂ y₂) (ν3a : Path x₂ x₃) (ν3b : Path y₂ y₃)
    (hγ₂_box : ∀ t, Z (γ₂ t).1 0 ≤ 4 * B + B / 8 ∧ -41 * B ≤ Z (γ₂ t).1 0 ∧
      sg * Z (γ₂ t).1 1 ≤ 32 * B + B / 8 ∧ -5 * B ≤ sg * Z (γ₂ t).1 1)
    (hν3a_t : ∀ t, ∃ u ∈ segment ℝ (![-40 * B, sg * (32 * B), 0] : Fin 3 → ℝ)
      (![-40 * B, sg * (120 * B), 0] : Fin 3 → ℝ), ‖coordinateToEuclidean (Z (ν3a t).1 - u)‖ < B / 8)
    (hν3b_t : ∀ t, ∃ u ∈ segment ℝ (![-40 * B, sg * (32 * B), 0] : Fin 3 → ℝ)
      (![-40 * B, sg * (120 * B), 0] : Fin 3 → ℝ), ‖coordinateToEuclidean (Z (ν3b t).1 - u)‖ < B / 8)
    {w_Z : Fin 3 → ℝ} (hwZ_2 : w_Z 2 = 0)
    (hwZ_norm : 1990 * B ≤ ‖coordinateToEuclidean w_Z‖)
    (hwZ_sq : (1990 * B) ^ 2 ≤ (w_Z 0) ^ 2 + (w_Z 1) ^ 2)
    (hsg_w1 : sg * w_Z 1 = |w_Z 1|)
    (hns : |w_Z 0| < |w_Z 1|) :
    let p₃ : Fin 3 → ℝ := ![-40 * B, sg * (120 * B), 0]
    let L_k := ‖coordinateToEuclidean (w_Z - p₃)‖
    let e_Z := L_k⁻¹ • (w_Z - p₃)
    ∀ t, ⟪coordinateToEuclidean (Z ((ν3a.symm.trans (γ₂.trans ν3b)) t).1 - p₃),
      coordinateToEuclidean e_Z⟫ ≤ B / 5 := by
  intro p₃ L_k e_Z
  have hw1_big : 1400 * B ≤ sg * w_Z 1 := by
    rw [hsg_w1]
    have h1 : (w_Z 0) ^ 2 ≤ (w_Z 1) ^ 2 := by
      rw [← sq_abs (w_Z 0), ← sq_abs (w_Z 1)]; exact pow_le_pow_left₀ (abs_nonneg _) hns.le 2
    have hsq_abs : |w_Z 1| ^ 2 = (w_Z 1) ^ 2 := sq_abs (w_Z 1)
    nlinarith only [h1, hsq_abs, hwZ_sq, abs_nonneg (w_Z 1), hB]
  have hp3_130 : ‖coordinateToEuclidean p₃‖ ≤ 130 * B :=
    cm1_route_norm_xy_le (by positivity) (by
      change (-40 * B) ^ 2 + (sg * (120 * B)) ^ 2 + 0 ^ 2 ≤ (130 * B) ^ 2
      have h1 : (sg * (120 * B)) ^ 2 = (120 * B) ^ 2 := by linear_combination (120 * B) ^ 2 * hsg_sq
      nlinarith only [h1, hB])
  have hLk_ge : 1860 * B ≤ L_k := by
    have htri : ‖coordinateToEuclidean w_Z‖ ≤ L_k + ‖coordinateToEuclidean p₃‖ := by
      conv_lhs => rw [show w_Z = (w_Z - p₃) + p₃ by abel, map_add]
      exact norm_add_le _ _
    linarith only [htri, hwZ_norm, hp3_130, hB]
  have hLk_pos : 0 < L_k := by linarith only [hLk_ge, hB]
  have heZ_2 : e_Z 2 = 0 := by change L_k⁻¹ * (w_Z 2 - p₃ 2) = 0; rw [hwZ_2]; simp [p₃]
  have heZ_unit : ‖coordinateToEuclidean e_Z‖ = 1 := by
    rw [show e_Z = L_k⁻¹ • (w_Z - p₃) from rfl, map_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hLk_pos.le), inv_mul_cancel₀ hLk_pos.ne']
  have heZ1_pos : 12 / 20 ≤ sg * e_Z 1 := by
    have hsq_L : L_k ^ 2 = (w_Z 0 + 40 * B) ^ 2 + (sg * w_Z 1 - 120 * B) ^ 2 := by
      dsimp only [L_k]; rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      change (w_Z 0 - (-40 * B)) ^ 2 + (w_Z 1 - sg * (120 * B)) ^ 2 + (w_Z 2 - 0) ^ 2 =
        (w_Z 0 + 40 * B) ^ 2 + (sg * w_Z 1 - 120 * B) ^ 2
      rw [hwZ_2]; linear_combination ((120 * B) ^ 2 - (w_Z 1) ^ 2) * hsg_sq
    have h1 : |w_Z 0 + 40 * B| ≤ sg * w_Z 1 + 40 * B := by
      rw [hsg_w1]
      have h40 : |40 * B| = 40 * B := abs_of_pos (by linarith only [hB])
      have htri := abs_add_le (w_Z 0) (40 * B)
      linarith only [htri, h40, hns]
    have h1sq : (w_Z 0 + 40 * B) ^ 2 ≤ (sg * w_Z 1 + 40 * B) ^ 2 := by
      rw [← sq_abs (w_Z 0 + 40 * B)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hL_le : L_k ≤ 5 / 3 * (sg * w_Z 1 - 120 * B) := by nlinarith only [hsq_L, h1sq, hw1_big, hB, hLk_pos]
    have hmul : (sg * e_Z 1) * L_k = sg * w_Z 1 - 120 * B := by
      change sg * (L_k⁻¹ * (w_Z 1 - sg * (120 * B))) * L_k = sg * w_Z 1 - 120 * B
      have hinv : L_k⁻¹ * L_k = 1 := inv_mul_cancel₀ hLk_pos.ne'
      linear_combination (sg * w_Z 1 - sg ^ 2 * (120 * B)) * hinv - (120 * B) * hsg_sq
    nlinarith only [hmul, hL_le, hw1_big, hB, hLk_pos]
  have heZ0_le : |e_Z 0| ≤ 4 / 5 := by
    have hsq : e_Z 0 ^ 2 + (sg * e_Z 1) ^ 2 = 1 := by
      have h := congrArg (· ^ 2) heZ_unit
      rw [EuclideanSpace.norm_sq_eq] at h; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at h
      change e_Z 0 ^ 2 + e_Z 1 ^ 2 + e_Z 2 ^ 2 = 1 ^ 2 at h
      rw [heZ_2] at h; linear_combination h + (e_Z 1) ^ 2 * hsg_sq
    have h0 : e_Z 0 ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by nlinarith only [hsq, heZ1_pos]
    rw [← sq_abs] at h0; nlinarith only [h0, abs_nonneg (e_Z 0)]
  intro t
  rcases cm1_route_concat_mem γ₂ ν3a ν3b t with (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩
  · rw [← hs, cm1_route_inner_horiz _ e_Z heZ_2]
    change (Z (γ₂ s).1 0 - -40 * B) * e_Z 0 + (Z (γ₂ s).1 1 - sg * (120 * B)) * e_Z 1 ≤ B / 5
    have hb := hγ₂_box s
    have h0 : |Z (γ₂ s).1 0 + 40 * B| ≤ 45 * B := abs_le.mpr ⟨by linarith only [hb.2.1, hB], by linarith only [hb.1, hB]⟩
    have ht1 : (Z (γ₂ s).1 0 - -40 * B) * e_Z 0 ≤ 45 * B * (4 / 5) := by
      have := mul_le_mul h0 heZ0_le (abs_nonneg _) (by positivity)
      rw [← abs_mul] at this
      have heq : (Z (γ₂ s).1 0 - -40 * B) * e_Z 0 = (Z (γ₂ s).1 0 + 40 * B) * e_Z 0 := by ring
      rw [heq]; linarith only [(abs_le.mp this).2]
    have ht2 : (Z (γ₂ s).1 1 - sg * (120 * B)) * e_Z 1 = (sg * Z (γ₂ s).1 1 - 120 * B) * (sg * e_Z 1) := by
      linear_combination -(Z (γ₂ s).1 1 * e_Z 1) * hsg_sq
    rw [ht2]
    have ht2' : (sg * Z (γ₂ s).1 1 - 120 * B) * (sg * e_Z 1) ≤ (-87 * B) * (12 / 20) := by
      nlinarith only [hb.2.2.1, heZ1_pos, hB]
    linarith only [ht1, ht2', hB]
  · rw [← hs]
    refine (cm1_route_tube_inner_le heZ_unit ?_ (hν3a_t s)).trans (by linarith only [hB])
    rw [cm1_route_inner_horiz _ e_Z heZ_2]
    change (-40 * B - -40 * B) * e_Z 0 + (sg * (32 * B) - sg * (120 * B)) * e_Z 1 ≤ 0
    have h : (sg * (32 * B) - sg * (120 * B)) * e_Z 1 = -88 * B * (sg * e_Z 1) := by ring
    nlinarith only [h, heZ1_pos, hB]
  · rw [← hs]
    refine (cm1_route_tube_inner_le heZ_unit ?_ (hν3b_t s)).trans (by linarith only [hB])
    rw [cm1_route_inner_horiz _ e_Z heZ_2]
    change (-40 * B - -40 * B) * e_Z 0 + (sg * (32 * B) - sg * (120 * B)) * e_Z 1 ≤ 0
    have h : (sg * (32 * B) - sg * (120 * B)) * e_Z 1 = -88 * B * (sg * e_Z 1) := by ring
    nlinarith only [h, heZ1_pos, hB]

private lemma cm1_route_east_halfspace
    {M : Type*} [TopologicalSpace M] {Z : M → Fin 3 → ℝ} {U : Set M} {hUopen : IsOpen U}
    {B sg : ℝ} (hB : 0 < B) (hsg_sq : sg ^ 2 = 1) (hsg_abs : |sg| = 1)
    {x₄ y₄ x₅ y₅ : (⟨U, hUopen⟩ : TopologicalSpace.Opens M)}
    (γ₄ : Path x₄ y₄) (ν5a : Path x₄ x₅) (ν5b : Path y₄ y₅)
    (hγ₄_box : ∀ t, Z (γ₄ t).1 0 ≤ 5 * B + B / 8 ∧
      sg * Z (γ₄ t).1 1 ≤ 180 * B + B / 8 ∧ -5 * B ≤ sg * Z (γ₄ t).1 1)
    (hν5a_t : ∀ t, ∃ u ∈ segment ℝ (![5 * B, sg * (180 * B), 0] : Fin 3 → ℝ)
      (![300 * B, sg * (180 * B), 0] : Fin 3 → ℝ), ‖coordinateToEuclidean (Z (ν5a t).1 - u)‖ < B / 8)
    (hν5b_t : ∀ t, ∃ u ∈ segment ℝ (![5 * B, sg * (180 * B), 0] : Fin 3 → ℝ)
      (![300 * B, sg * (180 * B), 0] : Fin 3 → ℝ), ‖coordinateToEuclidean (Z (ν5b t).1 - u)‖ < B / 8)
    {w_Z : Fin 3 → ℝ} (hwZ_2 : w_Z 2 = 0)
    (hwZ_norm : 1990 * B ≤ ‖coordinateToEuclidean w_Z‖)
    (hwZ_sq : (1990 * B) ^ 2 ≤ (w_Z 0) ^ 2 + (w_Z 1) ^ 2)
    (hsg_w1 : sg * w_Z 1 = |w_Z 1|)
    (hw0_pos : 0 < w_Z 0) (hns : |w_Z 1| ≤ |w_Z 0|) :
    let p₅ : Fin 3 → ℝ := ![300 * B, sg * (180 * B), 0]
    let L_k := ‖coordinateToEuclidean (w_Z - p₅)‖
    let e_Z := L_k⁻¹ • (w_Z - p₅)
    ∀ t, ⟪coordinateToEuclidean (Z ((ν5a.symm.trans (γ₄.trans ν5b)) t).1 - p₅),
      coordinateToEuclidean e_Z⟫ ≤ B / 5 := by
  intro p₅ L_k e_Z
  have hw0_big : 1400 * B ≤ w_Z 0 := by
    have h1 : (w_Z 1) ^ 2 ≤ (w_Z 0) ^ 2 := by
      rw [← sq_abs (w_Z 1), ← sq_abs (w_Z 0)]; exact pow_le_pow_left₀ (abs_nonneg _) hns 2
    nlinarith only [h1, hwZ_sq, hw0_pos, hB]
  have hp₅_355 : ‖coordinateToEuclidean p₅‖ ≤ 355 * B :=
    cm1_route_norm_xy_le (by positivity) (by
      change (300 * B) ^ 2 + (sg * (180 * B)) ^ 2 + 0 ^ 2 ≤ (355 * B) ^ 2
      have h1 : (sg * (180 * B)) ^ 2 = (180 * B) ^ 2 := by linear_combination (180 * B) ^ 2 * hsg_sq
      nlinarith only [h1, hB])
  have hLk_ge : 1630 * B ≤ L_k := by
    have htri : ‖coordinateToEuclidean w_Z‖ ≤ L_k + ‖coordinateToEuclidean p₅‖ := by
      conv_lhs => rw [show w_Z = (w_Z - p₅) + p₅ by abel, map_add]
      exact norm_add_le _ _
    linarith only [htri, hwZ_norm, hp₅_355, hB]
  have hLk_pos : 0 < L_k := by linarith only [hLk_ge, hB]
  have heZ_2 : e_Z 2 = 0 := by change L_k⁻¹ * (w_Z 2 - p₅ 2) = 0; rw [hwZ_2]; simp [p₅]
  have heZ_unit : ‖coordinateToEuclidean e_Z‖ = 1 := by
    rw [show e_Z = L_k⁻¹ • (w_Z - p₅) from rfl, map_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hLk_pos.le), inv_mul_cancel₀ hLk_pos.ne']
  have heZ0_pos : 11 / 20 ≤ e_Z 0 := by
    have hsq_L : L_k ^ 2 = (w_Z 0 - 300 * B) ^ 2 + (sg * w_Z 1 - 180 * B) ^ 2 := by
      dsimp only [L_k]; rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      change (w_Z 0 - 300 * B) ^ 2 + (w_Z 1 - sg * (180 * B)) ^ 2 + (w_Z 2 - 0) ^ 2 =
        (w_Z 0 - 300 * B) ^ 2 + (sg * w_Z 1 - 180 * B) ^ 2
      rw [hwZ_2]; linear_combination ((180 * B) ^ 2 - (w_Z 1) ^ 2) * hsg_sq
    have h1 : |sg * w_Z 1 - 180 * B| ≤ w_Z 0 := by
      rw [hsg_w1]
      exact abs_le.mpr ⟨by linarith only [abs_nonneg (w_Z 1), hw0_big, hB],
        by linarith only [hns, abs_of_pos hw0_pos, hB]⟩
    have h1sq : (sg * w_Z 1 - 180 * B) ^ 2 ≤ (w_Z 0) ^ 2 := by
      rw [← sq_abs (sg * w_Z 1 - 180 * B)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hL_le : L_k ≤ 20 / 11 * (w_Z 0 - 300 * B) := by nlinarith only [hsq_L, h1sq, hw0_big, hB, hLk_pos]
    have hmul : e_Z 0 * L_k = w_Z 0 - 300 * B := by
      change L_k⁻¹ * (w_Z 0 - 300 * B) * L_k = w_Z 0 - 300 * B
      field_simp [hLk_pos.ne']
    nlinarith only [hmul, hL_le, hw0_big, hB, hLk_pos]
  intro t
  rcases cm1_route_concat_mem γ₄ ν5a ν5b t with (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩
  · rw [← hs, cm1_route_inner_horiz _ e_Z heZ_2]
    change (Z (γ₄ s).1 0 - 300 * B) * e_Z 0 + (Z (γ₄ s).1 1 - sg * (180 * B)) * e_Z 1 ≤ B / 5
    have hb := hγ₄_box s
    have ht1 : (Z (γ₄ s).1 0 - 300 * B) * e_Z 0 ≤ (-294 * B) * (11 / 20) := by
      nlinarith only [hb.1, heZ0_pos, hB]
    have ht2_eq : (Z (γ₄ s).1 1 - sg * (180 * B)) * e_Z 1 =
        (sg * Z (γ₄ s).1 1 - 180 * B) * (sg * e_Z 1) := by
      linear_combination -(Z (γ₄ s).1 1 * e_Z 1) * hsg_sq
    rw [ht2_eq]
    have ht2 : (sg * Z (γ₄ s).1 1 - 180 * B) * (sg * e_Z 1) ≤ 100 * B := by
      by_cases hge : 180 * B ≤ sg * w_Z 1
      · have hpos : 0 ≤ sg * e_Z 1 := by
          have hmul : (sg * e_Z 1) * L_k = sg * w_Z 1 - 180 * B := by
            change sg * (L_k⁻¹ * (w_Z 1 - sg * (180 * B))) * L_k = sg * w_Z 1 - 180 * B
            have hinv : L_k⁻¹ * L_k = 1 := inv_mul_cancel₀ hLk_pos.ne'
            linear_combination (sg * w_Z 1 - sg ^ 2 * (180 * B)) * hinv - (180 * B) * hsg_sq
          nlinarith only [hmul, hge, hLk_pos]
        have hle1 : sg * e_Z 1 ≤ 1 := by
          have := (cm1_route_coord_le e_Z 1).trans heZ_unit.le
          have h1 : |sg * e_Z 1| ≤ 1 := by rw [abs_mul, hsg_abs, one_mul]; exact this
          exact (abs_le.mp h1).2
        nlinarith only [hb.2.1, hpos, hle1, hB]
      · push Not at hge
        have habs_e1 : |sg * e_Z 1| ≤ 1 / 5 := by
          have hmul : (sg * e_Z 1) * L_k = sg * w_Z 1 - 180 * B := by
            change sg * (L_k⁻¹ * (w_Z 1 - sg * (180 * B))) * L_k = sg * w_Z 1 - 180 * B
            have hinv : L_k⁻¹ * L_k = 1 := inv_mul_cancel₀ hLk_pos.ne'
            linear_combination (sg * w_Z 1 - sg ^ 2 * (180 * B)) * hinv - (180 * B) * hsg_sq
          have h0 : 0 ≤ sg * w_Z 1 := by rw [hsg_w1]; exact abs_nonneg _
          have hbd : |sg * w_Z 1 - 180 * B| ≤ 180 * B := abs_le.mpr ⟨by linarith only [h0], by linarith only [hge, hB]⟩
          have habs_m : |sg * e_Z 1| * L_k ≤ 180 * B := by
            rw [← abs_of_pos hLk_pos, ← abs_mul, hmul]; exact hbd
          nlinarith only [habs_m, hLk_ge, hB]
        have habs_y : |sg * Z (γ₄ s).1 1 - 180 * B| ≤ 186 * B :=
          abs_le.mpr ⟨by linarith only [hb.2.2, hB], by linarith only [hb.2.1, hB]⟩
        have hprod := mul_le_mul habs_y habs_e1 (abs_nonneg _) (by positivity)
        rw [← abs_mul] at hprod; linarith only [(abs_le.mp hprod).2, hB]
    linarith only [ht1, ht2, hB]
  · rw [← hs]
    refine (cm1_route_tube_inner_le heZ_unit ?_ (hν5a_t s)).trans (by linarith only [hB])
    rw [cm1_route_inner_horiz _ e_Z heZ_2]
    change (5 * B - 300 * B) * e_Z 0 + (sg * (180 * B) - sg * (180 * B)) * e_Z 1 ≤ 0
    nlinarith only [heZ0_pos, hB]
  · rw [← hs]
    refine (cm1_route_tube_inner_le heZ_unit ?_ (hν5b_t s)).trans (by linarith only [hB])
    rw [cm1_route_inner_horiz _ e_Z heZ_2]
    change (5 * B - 300 * B) * e_Z 0 + (sg * (180 * B) - sg * (180 * B)) * e_Z 1 ≤ 0
    nlinarith only [heZ0_pos, hB]

private lemma cm1_route_east_steps
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Z : M → Fin 3 → ℝ} (hZ_cont : Continuous Z)
    (hZ_reg : ∀ q, RegularImmersionChart Z (chartAt ℂ q))
    (hZ_min : ∀ q, coordinateMeanCurvature (Z ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {U : Set M} (hUopen : IsOpen U) (Φ : ℂ ≃ₜ (⟨U, hUopen⟩ : TopologicalSpace.Opens M))
    {K : Set M} (compactK : IsCompact K) (hKU : interior K = U)
    {χ : Schoenflies.Plane → M} (parameter : IsOpenEmbedding χ) (image : range χ = U)
    {r B sg : ℝ} (hr : 0 < r) (hgap : 64 * r < B) (hsg_eq : sg = 1 ∨ sg = -1)
    (hZ_thin : ∀ q ∈ U, |Z q 2| ≤ r / 200)
    (hedge_Z_seg : ∀ a₁ a₂ : Fin 3 → ℝ,
      ‖coordinateToEuclidean a₁‖ ≤ 380 * B → ‖coordinateToEuclidean a₂‖ ≤ 380 * B →
      ∀ u ∈ segment ℝ a₁ a₂, ∀ q ∈ frontier K, B / 8 < ‖coordinateToEuclidean (Z q - u)‖)
    {p : M} {x₂ y₂ x₃ y₃ : (⟨U, hUopen⟩ : TopologicalSpace.Opens M)}
    (γ₂ : Path x₂ y₂) (ν3a : Path x₂ x₃) (ν3b : Path y₂ y₃)
    (hγ₂_box : ∀ t, Z (γ₂ t).1 0 ≤ 4 * B + B / 8 ∧ -41 * B ≤ Z (γ₂ t).1 0 ∧
      sg * Z (γ₂ t).1 1 ≤ 32 * B + B / 8 ∧ -5 * B ≤ sg * Z (γ₂ t).1 1)
    (hν3a_t : ∀ t, ∃ u ∈ segment ℝ (![-40 * B, sg * (32 * B), 0] : Fin 3 → ℝ)
      (![-40 * B, sg * (120 * B), 0] : Fin 3 → ℝ), ‖coordinateToEuclidean (Z (ν3a t).1 - u)‖ < B / 8)
    (hν3b_t : ∀ t, ∃ u ∈ segment ℝ (![-40 * B, sg * (32 * B), 0] : Fin 3 → ℝ)
      (![-40 * B, sg * (120 * B), 0] : Fin 3 → ℝ), ‖coordinateToEuclidean (Z (ν3b t).1 - u)‖ < B / 8)
    (hp_x₃_acc : JoinedIn {q : M | q ∈ U ∧ ‖coordinateToEuclidean (Z q)‖ < 385 * B} p x₃.1)
    (hγ₃_acc : ∀ t, ((ν3a.symm.trans (γ₂.trans ν3b)) t).1 ∈
      {q : M | q ∈ U ∧ ‖coordinateToEuclidean (Z q)‖ < 385 * B})
    (hx₃_near : ‖coordinateToEuclidean (Z x₃.1 - ![-40 * B, sg * (120 * B), 0])‖ < r)
    (hy₃_near : ‖coordinateToEuclidean (Z y₃.1 - ![-40 * B, sg * (120 * B), 0])‖ < r)
    (hxy₃_sep : connectedComponentIn {q : (⟨U, hUopen⟩ : TopologicalSpace.Opens M) |
        ‖coordinateToEuclidean (Z q.1 - ![-40 * B, sg * (120 * B), 0])‖ < B} x₃ ≠
      connectedComponentIn {q : (⟨U, hUopen⟩ : TopologicalSpace.Opens M) |
        ‖coordinateToEuclidean (Z q.1 - ![-40 * B, sg * (120 * B), 0])‖ < B} y₃)
    {w_Z : Fin 3 → ℝ} (hwZ_2 : w_Z 2 = 0)
    (hwZ_norm : 1990 * B ≤ ‖coordinateToEuclidean w_Z‖)
    (hwZ_sq : (1990 * B) ^ 2 ≤ (w_Z 0) ^ 2 + (w_Z 1) ^ 2)
    (hsg_w1 : sg * w_Z 1 = |w_Z 1|)
    (hw0_pos : 0 < w_Z 0) (hns : |w_Z 1| ≤ |w_Z 0|) :
    let V : TopologicalSpace.Opens M := ⟨U, hUopen⟩
    let S_acc : Set M := {q : M | q ∈ U ∧ ‖coordinateToEuclidean (Z q)‖ < 385 * B}
    ∃ (p_k : Fin 3 → ℝ) (x_k y_k : V) (γ_k : Path x_k y_k),
      p_k 2 = 0 ∧ ‖coordinateToEuclidean p_k‖ ≤ 360 * B ∧
      ‖coordinateToEuclidean (Z x_k.1 - p_k)‖ < r ∧
      ‖coordinateToEuclidean (Z y_k.1 - p_k)‖ < r ∧
      JoinedIn S_acc p x_k.1 ∧
      (∀ t, (γ_k t).1 ∈ S_acc) ∧
      connectedComponentIn {q : V | ‖coordinateToEuclidean (Z q.1 - p_k)‖ < B} x_k ≠
        connectedComponentIn {q : V | ‖coordinateToEuclidean (Z q.1 - p_k)‖ < B} y_k ∧
      (let L_k := ‖coordinateToEuclidean (w_Z - p_k)‖
       let e_Z := L_k⁻¹ • (w_Z - p_k)
       ∀ t, ⟪coordinateToEuclidean (Z (γ_k t).1 - p_k), coordinateToEuclidean e_Z⟫ ≤ B / 5) := by
  intro V S_acc
  have hB : 0 < B := by linarith only [hr, hgap]
  have hsg_sq : sg ^ 2 = 1 := by rcases hsg_eq with rfl | rfl <;> norm_num
  have hsg_abs : |sg| = 1 := by rcases hsg_eq with rfl | rfl <;> norm_num
  let p₂ : Fin 3 → ℝ := ![-40 * B, sg * (32 * B), 0]
  let p₃ : Fin 3 → ℝ := ![-40 * B, sg * (120 * B), 0]
  let e₄ : Fin 3 → ℝ := ![3 / 5, sg * (4 / 5), 0]
  let p₄ : Fin 3 → ℝ := ![5 * B, sg * (180 * B), 0]
  let γ₃ : Path x₃ y₃ := ν3a.symm.trans (γ₂.trans ν3b)
  have he₄_unit : ‖coordinateToEuclidean e₄‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change √((3 / 5 : ℝ) ^ 2 + (sg * (4 / 5)) ^ 2 + 0 ^ 2) = 1
    have h : (3 / 5 : ℝ) ^ 2 + (sg * (4 / 5)) ^ 2 + 0 ^ 2 = 1 := by linear_combination (16 / 25 : ℝ) * hsg_sq
    rw [h, Real.sqrt_one]
  have hp₃_norm : ‖coordinateToEuclidean p₃‖ ≤ 375 * B :=
    cm1_route_norm_xy_le (by positivity) (by
      change (-40 * B) ^ 2 + (sg * (120 * B)) ^ 2 + 0 ^ 2 ≤ (375 * B) ^ 2
      have h1 : (sg * (120 * B)) ^ 2 = (120 * B) ^ 2 := by linear_combination (120 * B) ^ 2 * hsg_sq
      nlinarith only [h1, hB])
  have hp₄_eq : p₃ + (75 * B) • e₄ = p₄ := by ext i; fin_cases i <;> simp [p₃, e₄, p₄] <;> ring
  have hp₄_norm : ‖coordinateToEuclidean p₄‖ ≤ 375 * B :=
    cm1_route_norm_xy_le (by positivity) (by
      change (5 * B) ^ 2 + (sg * (180 * B)) ^ 2 + 0 ^ 2 ≤ (375 * B) ^ 2
      have h1 : (sg * (180 * B)) ^ 2 = (180 * B) ^ 2 := by linear_combination (180 * B) ^ 2 * hsg_sq
      nlinarith only [h1, hB])
  obtain ⟨x₄, y₄, ν4a, ν4b, hx₄_near, hy₄_near, hν4a_t, hν4b_t, -, -, -, hxy₄_sep⟩ :=
    cm1_halfspace_turn_step hZ_cont hZ_reg hZ_min hUopen Φ compactK hKU parameter image hr hgap hZ_thin
      (p₀ := p₃) (e := e₄) rfl rfl he₄_unit (L := 75 * B) (by linarith only [hB])
      (by rw [hp₄_eq]; exact hedge_Z_seg p₃ p₄ (hp₃_norm.trans (by linarith only [hB])) (hp₄_norm.trans (by linarith only [hB])))
      hx₃_near hy₃_near hxy₃_sep γ₃ fun t => by
        rcases cm1_route_concat_mem γ₂ ν3a ν3b t with (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩
        · rw [← hs, cm1_route_inner_horiz _ e₄ rfl]
          change (Z (γ₂ s).1 0 - -40 * B) * (3 / 5) + (Z (γ₂ s).1 1 - sg * (120 * B)) * (sg * (4 / 5)) ≤ B / 5
          have hb := hγ₂_box s
          have h2 : (Z (γ₂ s).1 1 - sg * (120 * B)) * (sg * (4 / 5)) =
              (sg * Z (γ₂ s).1 1 - 120 * B) * (4 / 5) := by linear_combination -(120 * B * (4 / 5)) * hsg_sq
          rw [h2]; linarith only [hb.1, hb.2.2.1, hB]
        · rw [← hs]
          refine (cm1_route_tube_inner_le he₄_unit ?_ (hν3a_t s)).trans (by linarith only [hB])
          rw [cm1_route_inner_horiz _ e₄ rfl]
          change (-40 * B - -40 * B) * (3 / 5) + (sg * (32 * B) - sg * (120 * B)) * (sg * (4 / 5)) ≤ 0
          have h : (sg * (32 * B) - sg * (120 * B)) * (sg * (4 / 5)) = -88 * B * (4 / 5) := by
            linear_combination -(88 * B * (4 / 5)) * hsg_sq
          linarith only [h, hB]
        · rw [← hs]
          refine (cm1_route_tube_inner_le he₄_unit ?_ (hν3b_t s)).trans (by linarith only [hB])
          rw [cm1_route_inner_horiz _ e₄ rfl]
          change (-40 * B - -40 * B) * (3 / 5) + (sg * (32 * B) - sg * (120 * B)) * (sg * (4 / 5)) ≤ 0
          have h : (sg * (32 * B) - sg * (120 * B)) * (sg * (4 / 5)) = -88 * B * (4 / 5) := by
            linear_combination -(88 * B * (4 / 5)) * hsg_sq
          linarith only [h, hB]
  rw [hp₄_eq] at hx₄_near hy₄_near hν4a_t hν4b_t hxy₄_sep
  let γ₄ : Path x₄ y₄ := ν4a.symm.trans (γ₃.trans ν4b)
  have hp_x₄_acc : JoinedIn S_acc p x₄.1 :=
    cm1_route_joined_trans_path hp_x₃_acc ν4a fun t => cm1_route_tube_acc hB hp₃_norm hp₄_norm (hν4a_t t)
  have hγ₄_acc : ∀ t, (γ₄ t).1 ∈ S_acc := fun t => by
    rcases cm1_route_concat_mem γ₃ ν4a ν4b t with (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩
    · rw [← hs]; exact hγ₃_acc s
    · rw [← hs]; exact cm1_route_tube_acc hB hp₃_norm hp₄_norm (hν4a_t s)
    · rw [← hs]; exact cm1_route_tube_acc hB hp₃_norm hp₄_norm (hν4b_t s)
  have hγ₄_box : ∀ t, Z (γ₄ t).1 0 ≤ 5 * B + B / 8 ∧
      sg * Z (γ₄ t).1 1 ≤ 180 * B + B / 8 ∧ -5 * B ≤ sg * Z (γ₄ t).1 1 := fun t => by
    have h34 : ∀ {a₁ a₂ q : Fin 3 → ℝ}, a₁ 0 ≤ 5 * B → a₂ 0 ≤ 5 * B →
        -4 * B ≤ sg * a₁ 1 → sg * a₁ 1 ≤ 180 * B → -4 * B ≤ sg * a₂ 1 → sg * a₂ 1 ≤ 180 * B →
        (∃ u ∈ segment ℝ a₁ a₂, ‖coordinateToEuclidean (q - u)‖ < B / 8) →
        q 0 ≤ 5 * B + B / 8 ∧ sg * q 1 ≤ 180 * B + B / 8 ∧ -5 * B ≤ sg * q 1 := by
      intro a₁ a₂ q ha10 ha20 ha1l ha1u ha2l ha2u hq
      obtain ⟨_, h0hi, h1lo, h1hi⟩ := cm1_route_tube_box hq
      refine ⟨by linarith only [h0hi, max_le ha10 ha20], ?_, ?_⟩
      · rcases hsg_eq with rfl | rfl
        · rw [one_mul] at ha1u ha2u ⊢; linarith only [h1hi, max_le ha1u ha2u]
        · rw [neg_one_mul] at ha1u ha2u ⊢
          linarith only [h1lo, le_min (by linarith only [ha1u] : -(180 * B) ≤ a₁ 1)
            (by linarith only [ha2u] : -(180 * B) ≤ a₂ 1)]
      · rcases hsg_eq with rfl | rfl
        · rw [one_mul] at ha1l ha2l ⊢; linarith only [h1lo, le_min ha1l ha2l, hB]
        · rw [neg_one_mul] at ha1l ha2l ⊢
          linarith only [h1hi, max_le (by linarith only [ha1l] : a₁ 1 ≤ 4 * B)
            (by linarith only [ha2l] : a₂ 1 ≤ 4 * B), hB]
    have hp2_sg : sg * p₂ 1 = 32 * B := by change sg * (sg * (32 * B)) = 32 * B; linear_combination (32 * B) * hsg_sq
    have hp3_sg : sg * p₃ 1 = 120 * B := by change sg * (sg * (120 * B)) = 120 * B; linear_combination (120 * B) * hsg_sq
    have hp4_sg : sg * p₄ 1 = 180 * B := by change sg * (sg * (180 * B)) = 180 * B; linear_combination (180 * B) * hsg_sq
    rcases cm1_route_concat_mem γ₃ ν4a ν4b t with (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩
    · rw [← hs]
      rcases cm1_route_concat_mem γ₂ ν3a ν3b s with (⟨u, hu⟩ | ⟨u, hu⟩) | ⟨u, hu⟩
      · rw [← hu]; have hb := hγ₂_box u
        exact ⟨by linarith only [hb.1, hB], by linarith only [hb.2.2.1, hB], hb.2.2.2⟩
      · rw [← hu]; exact h34 (by change -40 * B ≤ 5 * B; linarith only [hB])
          (by change -40 * B ≤ 5 * B; linarith only [hB])
          (by rw [hp2_sg]; linarith only [hB]) (by rw [hp2_sg]; linarith only [hB])
          (by rw [hp3_sg]; linarith only [hB]) (by rw [hp3_sg]; linarith only [hB]) (hν3a_t u)
      · rw [← hu]; exact h34 (by change -40 * B ≤ 5 * B; linarith only [hB])
          (by change -40 * B ≤ 5 * B; linarith only [hB])
          (by rw [hp2_sg]; linarith only [hB]) (by rw [hp2_sg]; linarith only [hB])
          (by rw [hp3_sg]; linarith only [hB]) (by rw [hp3_sg]; linarith only [hB]) (hν3b_t u)
    · rw [← hs]; exact h34 (by change -40 * B ≤ 5 * B; linarith only [hB])
        (by change 5 * B ≤ 5 * B; linarith only [hB])
        (by rw [hp3_sg]; linarith only [hB]) (by rw [hp3_sg]; linarith only [hB])
        (by rw [hp4_sg]; linarith only [hB]) hp4_sg.le (hν4a_t s)
    · rw [← hs]; exact h34 (by change -40 * B ≤ 5 * B; linarith only [hB])
        (by change 5 * B ≤ 5 * B; linarith only [hB])
        (by rw [hp3_sg]; linarith only [hB]) (by rw [hp3_sg]; linarith only [hB])
        (by rw [hp4_sg]; linarith only [hB]) hp4_sg.le (hν4b_t s)
  let p₅ : Fin 3 → ℝ := ![300 * B, sg * (180 * B), 0]
  have heE_unit : ‖coordinateToEuclidean (![1, 0, 0] : Fin 3 → ℝ)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
  have hp₅_eq : p₄ + (295 * B) • (![1, 0, 0] : Fin 3 → ℝ) = p₅ := by ext i; fin_cases i <;> simp [p₄, p₅]; ring
  have hp₅_355 : ‖coordinateToEuclidean p₅‖ ≤ 355 * B :=
    cm1_route_norm_xy_le (by positivity) (by
      change (300 * B) ^ 2 + (sg * (180 * B)) ^ 2 + 0 ^ 2 ≤ (355 * B) ^ 2
      have h1 : (sg * (180 * B)) ^ 2 = (180 * B) ^ 2 := by linear_combination (180 * B) ^ 2 * hsg_sq
      nlinarith only [h1, hB])
  obtain ⟨x₅, y₅, ν5a, ν5b, hx₅_near, hy₅_near, hν5a_t, hν5b_t, -, -, -, hxy₅_sep⟩ :=
    cm1_halfspace_turn_step hZ_cont hZ_reg hZ_min hUopen Φ compactK hKU parameter image hr hgap hZ_thin
      (p₀ := p₄) (e := ![1, 0, 0]) rfl rfl heE_unit (L := 295 * B) (by linarith only [hB])
      (by rw [hp₅_eq]; exact hedge_Z_seg p₄ p₅ (hp₄_norm.trans (by linarith only [hB])) (hp₅_355.trans (by linarith only [hB])))
      hx₄_near hy₄_near hxy₄_sep γ₄ fun t => by
        rw [cm1_route_inner_horiz _ _ rfl]
        change (Z (γ₄ t).1 0 - 5 * B) * 1 + (Z (γ₄ t).1 1 - sg * (180 * B)) * 0 ≤ B / 5
        linarith only [(hγ₄_box t).1, hB]
  rw [hp₅_eq] at hx₅_near hy₅_near hν5a_t hν5b_t hxy₅_sep
  let γ₅ : Path x₅ y₅ := ν5a.symm.trans (γ₄.trans ν5b)
  have hp_x₅_acc : JoinedIn S_acc p x₅.1 :=
    cm1_route_joined_trans_path hp_x₄_acc ν5a fun t =>
      cm1_route_tube_acc hB hp₄_norm (hp₅_355.trans (by linarith only [hB])) (hν5a_t t)
  have hγ₅_acc : ∀ t, (γ₅ t).1 ∈ S_acc := fun t => by
    rcases cm1_route_concat_mem γ₄ ν5a ν5b t with (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩
    · rw [← hs]; exact hγ₄_acc s
    · rw [← hs]; exact cm1_route_tube_acc hB hp₄_norm (hp₅_355.trans (by linarith only [hB])) (hν5a_t s)
    · rw [← hs]; exact cm1_route_tube_acc hB hp₄_norm (hp₅_355.trans (by linarith only [hB])) (hν5b_t s)
  exact ⟨p₅, x₅, y₅, γ₅, rfl, hp₅_355.trans (by linarith only [hB]),
    hx₅_near, hy₅_near, hp_x₅_acc, hγ₅_acc, hxy₅_sep,
    cm1_route_east_halfspace hB hsg_sq hsg_abs γ₄ ν5a ν5b hγ₄_box hν5a_t hν5b_t
      hwZ_2 hwZ_norm hwZ_sq hsg_w1 hw0_pos hns⟩

/-! ### 3. Public 360° attached compass router -/

/-- Routes the initial backward bridge `(x₀, y₀, γ₀)` from `backwardBridgeCenter B` to a launch
point `p_k` (`‖p_k‖ ≤ 360 * B`) facing an arbitrary horizontal target `w_Z` (`‖w_Z‖ ≥ 1990 * B`),
preserving `JoinedIn {q ∈ U | ‖X (Z q)‖ < 385 * B} p x_k.1`. -/
theorem cm1_propIII11_attach_compass_route
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Z : M → Fin 3 → ℝ} (hZ_cont : Continuous Z)
    (hZ_reg : ∀ q, RegularImmersionChart Z (chartAt ℂ q))
    (hZ_min : ∀ q, coordinateMeanCurvature (Z ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {U : Set M} (hUopen : IsOpen U) (Φ : ℂ ≃ₜ (⟨U, hUopen⟩ : TopologicalSpace.Opens M))
    {K : Set M} (compactK : IsCompact K) (hKU : interior K = U)
    {χ : Schoenflies.Plane → M} (parameter : IsOpenEmbedding χ) (image : range χ = U)
    {r B : ℝ} (hr : 0 < r) (hgap : 64 * r < B)
    (hZ_thin : ∀ q ∈ U, |Z q 2| ≤ r / 200)
    (hedge_Z_seg : ∀ a₁ a₂ : Fin 3 → ℝ,
      ‖coordinateToEuclidean a₁‖ ≤ 380 * B → ‖coordinateToEuclidean a₂‖ ≤ 380 * B →
      ∀ u ∈ segment ℝ a₁ a₂, ∀ q ∈ frontier K, B / 8 < ‖coordinateToEuclidean (Z q - u)‖)
    {p : M} {x₀ y₀ : (⟨U, hUopen⟩ : TopologicalSpace.Opens M)} (γ₀ : Path x₀ y₀)
    (hγ₀_box : ∀ t, -3 * B - 4 * r ≤ Z (γ₀ t).1 0 ∧ Z (γ₀ t).1 0 ≤ 4 * B ∧ |Z (γ₀ t).1 1| ≤ 4 * B ∧
      ‖coordinateToEuclidean (Z (γ₀ t).1)‖ < 6 * B)
    (hp_x₀_acc : JoinedIn {q : M | q ∈ U ∧ ‖coordinateToEuclidean (Z q)‖ < 385 * B} p x₀.1)
    (hx₀_near : ‖coordinateToEuclidean (Z x₀.1 - backwardBridgeCenter B)‖ < r)
    (hy₀_near : ‖coordinateToEuclidean (Z y₀.1 - backwardBridgeCenter B)‖ < r)
    (hxy₀_sepV : connectedComponentIn {q : (⟨U, hUopen⟩ : TopologicalSpace.Opens M) |
        ‖coordinateToEuclidean (Z q.1 - backwardBridgeCenter B)‖ < B} x₀ ≠
      connectedComponentIn {q : (⟨U, hUopen⟩ : TopologicalSpace.Opens M) |
        ‖coordinateToEuclidean (Z q.1 - backwardBridgeCenter B)‖ < B} y₀)
    {w_Z : Fin 3 → ℝ} (hwZ_2 : w_Z 2 = 0)
    (hwZ_norm : 1990 * B ≤ ‖coordinateToEuclidean w_Z‖) :
    let V : TopologicalSpace.Opens M := ⟨U, hUopen⟩
    let S_acc : Set M := {q : M | q ∈ U ∧ ‖coordinateToEuclidean (Z q)‖ < 385 * B}
    ∃ (p_k : Fin 3 → ℝ) (x_k y_k : V) (γ_k : Path x_k y_k),
      p_k 2 = 0 ∧ ‖coordinateToEuclidean p_k‖ ≤ 360 * B ∧
      ‖coordinateToEuclidean (Z x_k.1 - p_k)‖ < r ∧
      ‖coordinateToEuclidean (Z y_k.1 - p_k)‖ < r ∧
      JoinedIn S_acc p x_k.1 ∧
      (∀ t, (γ_k t).1 ∈ S_acc) ∧
      connectedComponentIn {q : V | ‖coordinateToEuclidean (Z q.1 - p_k)‖ < B} x_k ≠
        connectedComponentIn {q : V | ‖coordinateToEuclidean (Z q.1 - p_k)‖ < B} y_k ∧
      (let L_k := ‖coordinateToEuclidean (w_Z - p_k)‖
       let e_Z := L_k⁻¹ • (w_Z - p_k)
       ∀ t, ⟪coordinateToEuclidean (Z (γ_k t).1 - p_k), coordinateToEuclidean e_Z⟫ ≤ B / 5) := by
  intro V S_acc
  have hB : 0 < B := by linarith only [hr, hgap]
  have hwZ_sq : (1990 * B) ^ 2 ≤ (w_Z 0) ^ 2 + (w_Z 1) ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hwZ_norm 2
    rw [EuclideanSpace.norm_sq_eq] at h
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at h
    change (1990 * B) ^ 2 ≤ (w_Z 0) ^ 2 + (w_Z 1) ^ 2 + (w_Z 2) ^ 2 at h
    rw [hwZ_2] at h; linarith only [h]
  let p₀ : Fin 3 → ℝ := backwardBridgeCenter B
  let p₁ : Fin 3 → ℝ := ![-16 * B, 0, 0]
  have hp₀_norm : ‖coordinateToEuclidean p₀‖ ≤ 375 * B :=
    cm1_route_norm_xy_le (by positivity) (by change (-3 * B) ^ 2 + 0 ^ 2 + 0 ^ 2 ≤ _; nlinarith only [hB])
  have hp₁_norm : ‖coordinateToEuclidean p₁‖ ≤ 375 * B :=
    cm1_route_norm_xy_le (by positivity) (by change (-16 * B) ^ 2 + 0 ^ 2 + 0 ^ 2 ≤ _; nlinarith only [hB])
  have hp₁_eq : p₀ + (13 * B) • (![-1, 0, 0] : Fin 3 → ℝ) = p₁ := by
    ext i; fin_cases i <;> simp [p₀, backwardBridgeCenter, p₁]; ring
  have heW_unit : ‖coordinateToEuclidean (![-1, 0, 0] : Fin 3 → ℝ)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
  obtain ⟨x₁, y₁, ν1a, ν1b, hx₁_near, hy₁_near, hν1a_t, hν1b_t, -, -, -, hxy₁_sep⟩ :=
    cm1_halfspace_turn_step hZ_cont hZ_reg hZ_min hUopen Φ compactK hKU parameter image hr hgap hZ_thin
      (p₀ := p₀) (e := ![-1, 0, 0]) rfl rfl heW_unit (L := 13 * B) (by linarith only [hB])
      (by rw [hp₁_eq]; exact hedge_Z_seg p₀ p₁ (hp₀_norm.trans (by linarith only [hB])) (hp₁_norm.trans (by linarith only [hB])))
      hx₀_near hy₀_near hxy₀_sepV γ₀ fun t => by
        rw [cm1_route_inner_horiz _ _ rfl]
        change (Z (γ₀ t).1 0 - -3 * B) * (-1) + (Z (γ₀ t).1 1 - 0) * 0 ≤ B / 5
        linarith only [(hγ₀_box t).1, hr, hgap]
  rw [hp₁_eq] at hx₁_near hy₁_near hν1a_t hν1b_t hxy₁_sep
  let γ₁ : Path x₁ y₁ := ν1a.symm.trans (γ₀.trans ν1b)
  have hp_x₁_acc : JoinedIn S_acc p x₁.1 :=
    cm1_route_joined_trans_path hp_x₀_acc ν1a fun t => cm1_route_tube_acc hB hp₀_norm hp₁_norm (hν1a_t t)
  have hγ₁_acc : ∀ t, (γ₁ t).1 ∈ S_acc := fun t => by
    rcases cm1_route_concat_mem γ₀ ν1a ν1b t with (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩
    · rw [← hs]; exact ⟨(γ₀ s).2, (hγ₀_box s).2.2.2.trans (by linarith only [hB])⟩
    · rw [← hs]; exact cm1_route_tube_acc hB hp₀_norm hp₁_norm (hν1a_t s)
    · rw [← hs]; exact cm1_route_tube_acc hB hp₀_norm hp₁_norm (hν1b_t s)
  by_cases hwest : |w_Z 1| ≤ |w_Z 0| ∧ w_Z 0 ≤ 0
  · exact ⟨p₁, x₁, y₁, γ₁, rfl,
      cm1_route_norm_xy_le (by positivity) (by change (-16 * B) ^ 2 + 0 ^ 2 + 0 ^ 2 ≤ _; nlinarith only [hB]),
      hx₁_near, hy₁_near, hp_x₁_acc, hγ₁_acc, hxy₁_sep,
      cm1_route_west_halfspace hr hgap γ₀ ν1a ν1b hγ₀_box hν1a_t hν1b_t hwZ_2 hwZ_norm hwZ_sq hwest⟩
  · let sg : ℝ := if 0 ≤ w_Z 1 then 1 else -1
    have hsg_eq : sg = 1 ∨ sg = -1 := by dsimp [sg]; split_ifs <;> simp
    have hsg_sq : sg ^ 2 = 1 := by rcases hsg_eq with h | h <;> rw [h] <;> norm_num
    have hsg_abs : |sg| = 1 := by rcases hsg_eq with h | h <;> rw [h] <;> norm_num
    have hsg_w1 : sg * w_Z 1 = |w_Z 1| := by
      dsimp [sg]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
    let e₂ : Fin 3 → ℝ := ![-3 / 5, sg * (4 / 5), 0]
    let p₂ : Fin 3 → ℝ := ![-40 * B, sg * (32 * B), 0]
    have he₂_unit : ‖coordinateToEuclidean e₂‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      change √((-3 / 5 : ℝ) ^ 2 + (sg * (4 / 5)) ^ 2 + 0 ^ 2) = 1
      have h : (-3 / 5 : ℝ) ^ 2 + (sg * (4 / 5)) ^ 2 + 0 ^ 2 = 1 := by linear_combination (16 / 25 : ℝ) * hsg_sq
      rw [h, Real.sqrt_one]
    have hp₂_eq : p₁ + (40 * B) • e₂ = p₂ := by ext i; fin_cases i <;> simp [p₁, e₂, p₂] <;> ring
    have hp₂_norm : ‖coordinateToEuclidean p₂‖ ≤ 375 * B :=
      cm1_route_norm_xy_le (by positivity) (by
        change (-40 * B) ^ 2 + (sg * (32 * B)) ^ 2 + 0 ^ 2 ≤ (375 * B) ^ 2
        have h1 : (sg * (32 * B)) ^ 2 = (32 * B) ^ 2 := by linear_combination (32 * B) ^ 2 * hsg_sq
        nlinarith only [h1, hB])
    obtain ⟨x₂, y₂, ν2a, ν2b, hx₂_near, hy₂_near, hν2a_t, hν2b_t, -, -, -, hxy₂_sep⟩ :=
      cm1_halfspace_turn_step hZ_cont hZ_reg hZ_min hUopen Φ compactK hKU parameter image hr hgap hZ_thin
        (p₀ := p₁) (e := e₂) rfl rfl he₂_unit (L := 40 * B) (by linarith only [hB])
        (by rw [hp₂_eq]; exact hedge_Z_seg p₁ p₂ (hp₁_norm.trans (by linarith only [hB])) (hp₂_norm.trans (by linarith only [hB])))
        hx₁_near hy₁_near hxy₁_sep γ₁ fun t => by
          rcases cm1_route_concat_mem γ₀ ν1a ν1b t with (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩
          · rw [← hs, cm1_route_inner_horiz _ e₂ rfl]
            change (Z (γ₀ s).1 0 - -16 * B) * (-3 / 5) + (Z (γ₀ s).1 1 - 0) * (sg * (4 / 5)) ≤ B / 5
            have hbox := hγ₀_box s
            have hsg1 : |Z (γ₀ s).1 1 * sg| ≤ 4 * B := by rw [abs_mul, hsg_abs, mul_one]; exact hbox.2.2.1
            have hterm : (Z (γ₀ s).1 1 - 0) * (sg * (4 / 5)) = (Z (γ₀ s).1 1 * sg) * (4 / 5) := by ring
            rw [hterm]; linarith only [hbox.1, (abs_le.mp hsg1).2, hr, hgap]
          · rw [← hs]
            refine (cm1_route_tube_inner_le he₂_unit ?_ (hν1a_t s)).trans (by linarith only [hB])
            rw [cm1_route_inner_horiz _ e₂ rfl]
            change (-3 * B - -16 * B) * (-3 / 5) + (0 - 0) * (sg * (4 / 5)) ≤ 0
            linarith only [hB]
          · rw [← hs]
            refine (cm1_route_tube_inner_le he₂_unit ?_ (hν1b_t s)).trans (by linarith only [hB])
            rw [cm1_route_inner_horiz _ e₂ rfl]
            change (-3 * B - -16 * B) * (-3 / 5) + (0 - 0) * (sg * (4 / 5)) ≤ 0
            linarith only [hB]
    rw [hp₂_eq] at hx₂_near hy₂_near hν2a_t hν2b_t hxy₂_sep
    let γ₂ : Path x₂ y₂ := ν2a.symm.trans (γ₁.trans ν2b)
    have hp_x₂_acc : JoinedIn S_acc p x₂.1 :=
      cm1_route_joined_trans_path hp_x₁_acc ν2a fun t => cm1_route_tube_acc hB hp₁_norm hp₂_norm (hν2a_t t)
    have hγ₂_acc : ∀ t, (γ₂ t).1 ∈ S_acc := fun t => by
      rcases cm1_route_concat_mem γ₁ ν2a ν2b t with (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩
      · rw [← hs]; exact hγ₁_acc s
      · rw [← hs]; exact cm1_route_tube_acc hB hp₁_norm hp₂_norm (hν2a_t s)
      · rw [← hs]; exact cm1_route_tube_acc hB hp₁_norm hp₂_norm (hν2b_t s)
    have hγ₂_box : ∀ t, Z (γ₂ t).1 0 ≤ 4 * B + B / 8 ∧ -41 * B ≤ Z (γ₂ t).1 0 ∧
        sg * Z (γ₂ t).1 1 ≤ 32 * B + B / 8 ∧ -5 * B ≤ sg * Z (γ₂ t).1 1 := fun t => by
      have hsg_box : ∀ {q : Fin 3 → ℝ}, (∃ u ∈ segment ℝ p₁ p₂, ‖coordinateToEuclidean (q - u)‖ < B / 8) →
          q 0 ≤ 4 * B + B / 8 ∧ -41 * B ≤ q 0 ∧ sg * q 1 ≤ 32 * B + B / 8 ∧ -5 * B ≤ sg * q 1 := by
        intro q hq
        obtain ⟨h0lo, h0hi, h1lo, h1hi⟩ := cm1_route_tube_box hq
        have hp10 : p₁ 0 = -16 * B := rfl; have hp20 : p₂ 0 = -40 * B := rfl
        have hp11 : p₁ 1 = 0 := rfl; have hp21 : p₂ 1 = sg * (32 * B) := rfl
        rw [hp10, hp20] at h0lo h0hi; rw [hp11, hp21] at h1lo h1hi
        refine ⟨by linarith only [h0hi, max_le (by linarith only [hB] : -16 * B ≤ 4 * B) (by linarith only [hB] : -40 * B ≤ 4 * B), hB],
          by linarith only [h0lo, le_min (by linarith only [hB] : -40 * B ≤ -16 * B) le_rfl, hB], ?_, ?_⟩
        · rcases hsg_eq with h | h <;> rw [h] at h1lo h1hi ⊢
          · rw [one_mul] at h1hi ⊢; linarith only [h1hi, max_le (by linarith only [hB] : (0 : ℝ) ≤ 32 * B) le_rfl]
          · rw [neg_one_mul] at h1lo ⊢; linarith only [h1lo, le_min (by linarith only [hB] : -(32 * B) ≤ 0) le_rfl]
        · rcases hsg_eq with h | h <;> rw [h] at h1lo h1hi ⊢
          · rw [one_mul] at h1lo ⊢; linarith only [h1lo, le_min le_rfl (by linarith only [hB] : (0 : ℝ) ≤ 32 * B), hB]
          · rw [neg_one_mul] at h1hi ⊢; linarith only [h1hi, max_le le_rfl (by linarith only [hB] : -(32 * B) ≤ 0), hB]
      have h1_box : ∀ {q : Fin 3 → ℝ}, (∃ u ∈ segment ℝ p₀ p₁, ‖coordinateToEuclidean (q - u)‖ < B / 8) →
          q 0 ≤ 4 * B + B / 8 ∧ -41 * B ≤ q 0 ∧ sg * q 1 ≤ 32 * B + B / 8 ∧ -5 * B ≤ sg * q 1 := by
        intro q hq
        obtain ⟨h0lo, h0hi, h1lo, h1hi⟩ := cm1_route_tube_box hq
        have h1a : p₀ 0 = -3 * B := rfl; have h1b : p₁ 0 = -16 * B := rfl
        have h2a : p₀ 1 = 0 := rfl; have h2b : p₁ 1 = 0 := rfl
        rw [h1a, h1b] at h0lo h0hi; rw [h2a, h2b] at h1lo h1hi
        have habs : |q 1| ≤ B / 8 := abs_le.mpr ⟨by simpa using h1lo, by simpa using h1hi⟩
        have hsg1 : |sg * q 1| ≤ B / 8 := by rw [abs_mul, hsg_abs, one_mul]; exact habs
        exact ⟨by linarith only [h0hi, max_le (by linarith only [hB] : -3 * B ≤ 4 * B) (by linarith only [hB] : -16 * B ≤ 4 * B)],
          by linarith only [h0lo, le_min (by linarith only [hB] : -16 * B ≤ -3 * B) le_rfl, hB],
          by linarith only [(abs_le.mp hsg1).2, hB], by linarith only [(abs_le.mp hsg1).1, hB]⟩
      rcases cm1_route_concat_mem γ₁ ν2a ν2b t with (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩
      · rw [← hs]
        rcases cm1_route_concat_mem γ₀ ν1a ν1b s with (⟨u, hu⟩ | ⟨u, hu⟩) | ⟨u, hu⟩
        · rw [← hu]; have hb := hγ₀_box u
          have h1 : |sg * Z (γ₀ u).1 1| ≤ 4 * B := by rw [abs_mul, hsg_abs, one_mul]; exact hb.2.2.1
          exact ⟨by linarith only [hb.2.1, hB], by linarith only [hb.1, hr, hgap, hB],
            by linarith only [(abs_le.mp h1).2, hB], by linarith only [(abs_le.mp h1).1, hB]⟩
        · rw [← hu]; exact h1_box (hν1a_t u)
        · rw [← hu]; exact h1_box (hν1b_t u)
      · rw [← hs]; exact hsg_box (hν2a_t s)
      · rw [← hs]; exact hsg_box (hν2b_t s)
    let e₃ : Fin 3 → ℝ := ![0, sg, 0]
    let p₃ : Fin 3 → ℝ := ![-40 * B, sg * (120 * B), 0]
    have he₃_unit : ‖coordinateToEuclidean e₃‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [e₃, Fin.sum_univ_three, hsg_sq]
    have hp₃_eq : p₂ + (88 * B) • e₃ = p₃ := by
      ext i; fin_cases i
      · simp [p₂, e₃, p₃]
      · simp [p₂, e₃, p₃]; ring
      · simp [p₂, e₃, p₃]
    have hp₃_130 : ‖coordinateToEuclidean p₃‖ ≤ 130 * B :=
      cm1_route_norm_xy_le (by positivity) (by
        change (-40 * B) ^ 2 + (sg * (120 * B)) ^ 2 + 0 ^ 2 ≤ (130 * B) ^ 2
        have h1 : (sg * (120 * B)) ^ 2 = (120 * B) ^ 2 := by linear_combination (120 * B) ^ 2 * hsg_sq
        nlinarith only [h1, hB])
    obtain ⟨x₃, y₃, ν3a, ν3b, hx₃_near, hy₃_near, hν3a_t, hν3b_t, -, -, -, hxy₃_sep⟩ :=
      cm1_halfspace_turn_step hZ_cont hZ_reg hZ_min hUopen Φ compactK hKU parameter image hr hgap hZ_thin
        (p₀ := p₂) (e := e₃) rfl rfl he₃_unit (L := 88 * B) (by linarith only [hB])
        (by rw [hp₃_eq]; exact hedge_Z_seg p₂ p₃ (hp₂_norm.trans (by linarith only [hB])) (hp₃_130.trans (by linarith only [hB])))
        hx₂_near hy₂_near hxy₂_sep γ₂ fun t => by
          rw [cm1_route_inner_horiz _ e₃ rfl]
          change (Z (γ₂ t).1 0 - -40 * B) * 0 + (Z (γ₂ t).1 1 - sg * (32 * B)) * sg ≤ B / 5
          have h1 : (Z (γ₂ t).1 1 - sg * (32 * B)) * sg = sg * Z (γ₂ t).1 1 - 32 * B := by
            linear_combination -(32 * B) * hsg_sq
          linarith only [h1, (hγ₂_box t).2.2.1, hB]
    rw [hp₃_eq] at hx₃_near hy₃_near hν3a_t hν3b_t hxy₃_sep
    let γ₃ : Path x₃ y₃ := ν3a.symm.trans (γ₂.trans ν3b)
    have hp_x₃_acc : JoinedIn S_acc p x₃.1 :=
      cm1_route_joined_trans_path hp_x₂_acc ν3a fun t =>
        cm1_route_tube_acc hB hp₂_norm (hp₃_130.trans (by linarith only [hB])) (hν3a_t t)
    have hγ₃_acc : ∀ t, (γ₃ t).1 ∈ S_acc := fun t => by
      rcases cm1_route_concat_mem γ₂ ν3a ν3b t with (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩
      · rw [← hs]; exact hγ₂_acc s
      · rw [← hs]; exact cm1_route_tube_acc hB hp₂_norm (hp₃_130.trans (by linarith only [hB])) (hν3a_t s)
      · rw [← hs]; exact cm1_route_tube_acc hB hp₂_norm (hp₃_130.trans (by linarith only [hB])) (hν3b_t s)
    by_cases hns : |w_Z 0| < |w_Z 1|
    · exact ⟨p₃, x₃, y₃, γ₃, rfl, hp₃_130.trans (by linarith only [hB]),
        hx₃_near, hy₃_near, hp_x₃_acc, hγ₃_acc, hxy₃_sep,
        cm1_route_ns_halfspace hB hsg_sq γ₂ ν3a ν3b hγ₂_box hν3a_t hν3b_t
          hwZ_2 hwZ_norm hwZ_sq hsg_w1 hns⟩
    · push Not at hns
      have hw0_pos : 0 < w_Z 0 := by
        by_contra hle; push Not at hle; exact hwest ⟨hns, hle⟩
      exact cm1_route_east_steps hZ_cont hZ_reg hZ_min hUopen Φ compactK hKU parameter image
        hr hgap hsg_eq hZ_thin hedge_Z_seg γ₂ ν3a ν3b hγ₂_box hν3a_t hν3b_t
        hp_x₃_acc hγ₃_acc hx₃_near hy₃_near hxy₃_sep hwZ_2 hwZ_norm hwZ_sq hsg_w1 hw0_pos hns

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_propIII11_attach_compass_route
