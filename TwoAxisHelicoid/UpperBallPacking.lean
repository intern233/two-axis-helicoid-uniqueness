import TwoAxisHelicoid.FreeSheetOrdering
import TwoAxisHelicoid.HalfStablePacking

/-!
# CM II Lemma 2.15: the packing bound `ν ≤ C R³` for the points of `V_B`

For `p ∈ V_B` (normal segment `(Y p, Y p + ρ ν(p))` free, `ν(p) = ±N p`) the upper ball is
`U(p) = B_η(Y p + h₀ ν(p))`.

* `nearby_normals_sign`: the normals at two points within `ρ` agree up to sign and `δ`
  (same sheet: `normal_change`; disjoint sheets: the tilt bound (2.12)).
* `upper_balls_disjoint`: if `p, p' ∈ V_B` and `p'` is not on the sheet of `p` within parameter
  radius `s`, then `U(p) ∩ U(p') = ∅`. If the upper balls met:
  - with opposite orientations, `Y p'` would lie in the empty region above `p`
    (`upper_region_empty`);
  - with the same orientation, `p'` is on the sheet of `p` (`free_points_same_orientation_same_sheet`)
    at parameter `< 2η + h₀ δ ≤ s`.
* `upper_ball_packing`: a family of such points in `B_R` has at most `((R + h₀ + η)/η)³`
  members (`disjoint_balls_card_le`).
* `upper_ball_maximal_family`: a maximal such family exists; every point of `V_B ∩ B_R` lies
  on the sheet of a member within parameter radius `s` (or a member lies on its sheet).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Metric Filter Topology Complex Function
open scoped Topology ContDiff RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
  {N : M → SurfaceEuclideanSpace}

/-- **Normals at nearby points agree up to sign.** -/
theorem nearby_normals_sign {p p' : M} {B R₁ r τ ρ δ : ℝ}
    (G : UniformTangentGraph Y N p B R₁) (G' : UniformTangentGraph Y N p' B r)
    (embedded : IsEmbedding Y) (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (unit : ∀ q, ‖N q‖ = 1) (Bp : 0 ≤ B) (rpos : 0 < r) (hrR : r ≤ R₁)
    (close : ‖coordinateToEuclidean (Y p') - coordinateToEuclidean (Y p)‖ ≤ ρ)
    (fits : 4 * r + ρ < R₁)
    (hτ : 0 < τ) (hρτ : ρ ≤ τ) (hBτ : 8 * B * τ ≤ 1) (room : 4 * τ < r)
    (hδ₁ : 4 * B * ρ ≤ δ) (hδ₂ : 2 * ((ρ + 10 * (8 * B) * τ ^ 2) / τ) ^ 2 ≤ δ ^ 2)
    (hδ0 : 0 ≤ δ) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ‖N p' - σ • N p‖ ≤ δ := by
  rcases uniformTangentGraph_same_sheet_or_disjoint G G' embedded regular (unit p) rpos close
    fits with disj | same
  · let Gr := G.restrict hrR
    have tilt := uniformTangentGraph_sheet_tilt Gr G' embedded embedded regular regular
      perpendicular perpendicular (unit p) (unit p') Bp
      (fun a ha b hb h => disj a (ball_subset_ball hrR ha) b hb (embedded.injective h))
      hτ hρτ hBτ room close
    obtain ⟨σ, hσ, hsq⟩ := unit_normal_sign_near (unit p) (unit p')
    have hdiv : ‖N p - ⟪N p, N p'⟫ • N p'‖ ≤ (ρ + 10 * (8 * B) * τ ^ 2) / τ := by
      rw [le_div_iff₀ hτ, mul_comm]
      exact tilt
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hdiv 2
    have h3 : ‖N p - σ • N p'‖ ^ 2 ≤ δ ^ 2 := by linarith
    have h4 : ‖N p - σ • N p'‖ ≤ δ :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) hδ0 (by norm_num)).mp h3
    refine ⟨σ, hσ, ?_⟩
    have swap : ‖N p' - σ • N p‖ = ‖N p - σ • N p'‖ := by
      rcases hσ with h | h <;> rw [h]
      · rw [one_smul, one_smul, norm_sub_rev]
      · rw [neg_one_smul, neg_one_smul, sub_neg_eq_add, sub_neg_eq_add, add_comm]
    rw [swap]
    exact h4
  · obtain ⟨a, ha, hap⟩ := same
    refine ⟨1, Or.inl rfl, ?_⟩
    rw [one_smul, ← hap]
    have hproj := G.projection a ha
    have anorm : ‖a‖ ≤ ρ := by
      calc ‖a‖ = ‖(normalReferencePlane (N p)).orthogonalProjectionOnto
            (coordinateToEuclidean (Y (G.parameter a)) - coordinateToEuclidean (Y p))‖ := by
            rw [hproj]
        _ ≤ ‖coordinateToEuclidean (Y (G.parameter a)) - coordinateToEuclidean (Y p)‖ :=
            (normalReferencePlane (N p)).norm_orthogonalProjectionOnto_apply_le _
        _ ≤ ρ := by rw [hap]; exact close
    calc ‖N (G.parameter a) - N p‖ ≤ 4 * B * ‖a‖ := G.normal_change a ha
      _ ≤ 4 * B * ρ := mul_le_mul_of_nonneg_left anorm (by linarith)
      _ ≤ δ := hδ₁

/-- **Upper balls of sheet-separated points of `V_B` are disjoint.** -/
theorem upper_balls_disjoint {p p' : M} {B R₁ r r' τ ρ η h₀ δ s ε ε' : ℝ}
    (G : UniformTangentGraph Y N p B R₁)
    (sheet : ∀ q : M, ‖coordinateToEuclidean (Y q) - coordinateToEuclidean (Y p)‖ ≤ ρ →
      UniformTangentGraph Y N q B r)
    (embedded : IsEmbedding Y) (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (unit : ∀ q, ‖N q‖ = 1) (Bp : 0 ≤ B)
    (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1)
    (free : ∀ s ∈ Ioo 0 ρ, ∀ m : M,
      coordinateToEuclidean (Y m) ≠ coordinateToEuclidean (Y p) + s • (ε • N p))
    (free' : ∀ s ∈ Ioo 0 ρ, ∀ m : M,
      coordinateToEuclidean (Y m) ≠ coordinateToEuclidean (Y p') + s • (ε' • N p'))
    (hrR : r ≤ R₁) (fits : 4 * r + ρ < R₁) (rpos : 0 < r)
    (hτ : 0 < τ) (hρτ : ρ ≤ τ) (hBτ : 8 * B * τ ≤ 1) (room : 4 * τ < r)
    (tiltSmall : 2 * ((ρ + 10 * (8 * B) * τ ^ 2) / τ) ^ 2 ≤ (1 / 4) ^ 2)
    (small : 4 * B * r ≤ 1 / 4) (small' : 200 * B * r ≤ 1)
    (hη : 0 < η) (hh₀ : 0 ≤ h₀)
    (hδ₁ : 4 * B * ρ ≤ δ) (hδ₂ : 2 * ((ρ + 10 * (8 * B) * τ ^ 2) / τ) ^ 2 ≤ δ ^ 2)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (reach : 2 * η + 2 * h₀ ≤ ρ)
    (hr' : 2 * η + h₀ * δ < r') (room' : 2 * r' < r / 2)
    (lowR : 4 * (2 * η + h₀ * δ) ≤ 2 * h₀ - 2 * η - h₀ * δ)
    (highR : 2 * h₀ + 2 * η + h₀ * δ ≤ ρ - 2 * (2 * η + h₀ * δ))
    (sameFits : 102 * (2 * η + h₀ * δ) < r) (sameReach : 3 * (2 * η + h₀ * δ) < ρ)
    (hs : 2 * η + h₀ * δ ≤ s)
    (notClose : ∀ a ∈ ball (0 : normalReferencePlane (N p)) R₁, G.parameter a = p' → s ≤ ‖a‖) :
    Disjoint (ball (coordinateToEuclidean (Y p) + h₀ • (ε • N p)) η)
      (ball (coordinateToEuclidean (Y p') + h₀ • (ε' • N p')) η) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have unitp := unit p
  have unitp' := unit p'
  have hε2 : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have hεabs : |ε| = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have hε'abs : |ε'| = 1 := by rcases hε' with h | h <;> rw [h] <;> norm_num
  have unitν : ‖ε • N p‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, hεabs, unitp, one_mul]
  have unitν' : ‖ε' • N p'‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, hε'abs, unitp', one_mul]
  obtain ⟨c, hc⟩ : ∃ c, c = coordinateToEuclidean (Y p) + h₀ • (ε • N p) := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c', c' = coordinateToEuclidean (Y p') + h₀ • (ε' • N p') := ⟨_, rfl⟩
  rw [← hc] at hx
  rw [← hc'] at hx'
  have hcc : ‖c' - c‖ < 2 * η := by
    have h1 := mem_ball.mp hx
    have h2 := mem_ball.mp hx'
    calc ‖c' - c‖ = dist c' c := (dist_eq_norm _ _).symm
      _ ≤ dist c' x + dist x c := dist_triangle _ _ _
      _ < η + η := by rw [dist_comm] at h2; linarith
      _ = 2 * η := by ring
  have diffEq : coordinateToEuclidean (Y p') - coordinateToEuclidean (Y p) =
      (c' - c) - h₀ • (ε' • N p') + h₀ • (ε • N p) := by
    rw [hc, hc']; abel
  have closeρ : ‖coordinateToEuclidean (Y p') - coordinateToEuclidean (Y p)‖ ≤ ρ := by
    rw [diffEq]
    calc ‖(c' - c) - h₀ • (ε' • N p') + h₀ • (ε • N p)‖
        ≤ ‖(c' - c) - h₀ • (ε' • N p')‖ + ‖h₀ • (ε • N p)‖ := norm_add_le _ _
      _ ≤ ‖c' - c‖ + ‖h₀ • (ε' • N p')‖ + ‖h₀ • (ε • N p)‖ := by
          linarith [norm_sub_le (c' - c) (h₀ • (ε' • N p'))]
      _ = ‖c' - c‖ + h₀ + h₀ := by
          rw [norm_smul h₀ (ε' • N p'), norm_smul h₀ (ε • N p), unitν, unitν',
            Real.norm_of_nonneg hh₀, mul_one]
      _ ≤ ρ := by linarith
  let G' := sheet p' closeρ
  obtain ⟨σ, hσ, hσN⟩ := nearby_normals_sign G G' embedded regular perpendicular unit Bp rpos
    hrR closeρ fits hτ hρτ hBτ room hδ₁ hδ₂ hδ0
  have orientν : ‖ε' • N p' - (σ * ε * ε') • (ε • N p)‖ ≤ δ := by
    have e : ε' • N p' - (σ * ε * ε') • (ε • N p) = ε' • (N p' - σ • N p) := by
      rw [smul_sub, smul_smul, smul_smul,
        show σ * ε * ε' * ε = ε' * σ by linear_combination σ * ε' * hε2]
    rw [e, norm_smul, Real.norm_eq_abs, hε'abs, one_mul]
    exact hσN
  have hsign : σ * ε * ε' = 1 ∨ σ * ε * ε' = -1 := by
    rcases hσ with h | h <;> rcases hε with h' | h' <;> rcases hε' with h'' | h'' <;>
      rw [h, h', h''] <;> norm_num
  have PN : (normalReferencePlane (N p)).orthogonalProjectionOnto (ε • N p) = 0 := by
    apply Subtype.ext
    rw [upperRegion_projection_eq unitp, real_inner_smul_left, real_inner_self_eq_norm_sq, unitp]
    simp
  rcases hsign with hs1 | hs1
  · -- the same orientation: `p'` is on the sheet of `p` close to `p`
    rw [hs1, one_smul] at orientν
    have close₀ : ‖coordinateToEuclidean (Y p') - coordinateToEuclidean (Y p)‖ ≤
        2 * η + h₀ * δ := by
      have e : coordinateToEuclidean (Y p') - coordinateToEuclidean (Y p) =
          (c' - c) - h₀ • (ε' • N p' - ε • N p) := by
        rw [diffEq, smul_sub]; abel
      rw [e]
      calc ‖(c' - c) - h₀ • (ε' • N p' - ε • N p)‖
          ≤ ‖c' - c‖ + ‖h₀ • (ε' • N p' - ε • N p)‖ := norm_sub_le _ _
        _ = ‖c' - c‖ + h₀ * ‖ε' • N p' - ε • N p‖ := by
            rw [norm_smul, Real.norm_of_nonneg hh₀]
        _ ≤ 2 * η + h₀ * δ := by
            have := mul_le_mul_of_nonneg_left orientν hh₀
            linarith
    have fits₀ : 4 * r + (2 * η + h₀ * δ) < R₁ := by
      linarith [mul_le_mul_of_nonneg_left hδ hh₀]
    obtain ⟨a, ha, hap⟩ := free_points_same_orientation_same_sheet G G' embedded regular minimal
      perpendicular unit Bp rpos hrR small' close₀ fits₀ sameFits sameReach hε hε' free free' hδ
      orientν
    have sa := notClose a ha hap
    have hproj := G.projection a ha
    have anorm : ‖a‖ ≤ ‖coordinateToEuclidean (Y p') - coordinateToEuclidean (Y p)‖ := by
      calc ‖a‖ = ‖(normalReferencePlane (N p)).orthogonalProjectionOnto
            (coordinateToEuclidean (Y (G.parameter a)) - coordinateToEuclidean (Y p))‖ := by
            rw [hproj]
        _ ≤ ‖coordinateToEuclidean (Y (G.parameter a)) - coordinateToEuclidean (Y p)‖ :=
            (normalReferencePlane (N p)).norm_orthogonalProjectionOnto_apply_le _
        _ = _ := by rw [hap]
    have strict : ‖coordinateToEuclidean (Y p') - coordinateToEuclidean (Y p)‖ <
        2 * η + h₀ * δ := by
      have e : coordinateToEuclidean (Y p') - coordinateToEuclidean (Y p) =
          (c' - c) - h₀ • (ε' • N p' - ε • N p) := by
        rw [diffEq, smul_sub]; abel
      rw [e]
      calc ‖(c' - c) - h₀ • (ε' • N p' - ε • N p)‖
          ≤ ‖c' - c‖ + ‖h₀ • (ε' • N p' - ε • N p)‖ := norm_sub_le _ _
        _ = ‖c' - c‖ + h₀ * ‖ε' • N p' - ε • N p‖ := by
            rw [norm_smul, Real.norm_of_nonneg hh₀]
        _ < 2 * η + h₀ * δ := by
            have := mul_le_mul_of_nonneg_left orientν hh₀
            linarith
    linarith
  · -- opposite orientations: `Y p'` is in the empty region above `p`
    rw [hs1, neg_one_smul, sub_neg_eq_add] at orientν
    have hη₂ : 0 < 2 * η + h₀ * δ := by
      have := mul_nonneg hh₀ hδ0
      linarith
    refine upper_region_empty G sheet embedded regular perpendicular unit Bp hε hη₂ free hrR
      fits rpos hτ hρτ hBτ room tiltSmall small hr' room' p' ?_ ?_
    · have e : (normalReferencePlane (N p)).orthogonalProjectionOnto
          (coordinateToEuclidean (Y p') - coordinateToEuclidean (Y p)) =
          (normalReferencePlane (N p)).orthogonalProjectionOnto (c' - c) -
            h₀ • (normalReferencePlane (N p)).orthogonalProjectionOnto
              (ε' • N p' + ε • N p) := by
        have e' : coordinateToEuclidean (Y p') - coordinateToEuclidean (Y p) =
            (c' - c) - h₀ • (ε' • N p' + ε • N p) + (2 * h₀) • (ε • N p) := by
          rw [diffEq, smul_add, two_mul, add_smul]; abel
        rw [e', map_add, map_sub, map_smul, map_smul, PN, smul_zero, add_zero]
      rw [e]
      calc ‖(normalReferencePlane (N p)).orthogonalProjectionOnto (c' - c) -
            h₀ • (normalReferencePlane (N p)).orthogonalProjectionOnto (ε' • N p' + ε • N p)‖
          ≤ ‖(normalReferencePlane (N p)).orthogonalProjectionOnto (c' - c)‖ +
            ‖h₀ • (normalReferencePlane (N p)).orthogonalProjectionOnto
              (ε' • N p' + ε • N p)‖ := norm_sub_le _ _
        _ ≤ ‖c' - c‖ + h₀ * ‖ε' • N p' + ε • N p‖ := by
            rw [norm_smul, Real.norm_of_nonneg hh₀]
            have h1 := (normalReferencePlane (N p)).norm_orthogonalProjectionOnto_apply_le
              (c' - c)
            have h2 := (normalReferencePlane (N p)).norm_orthogonalProjectionOnto_apply_le
              (ε' • N p' + ε • N p)
            have h3 := mul_le_mul_of_nonneg_left h2 hh₀
            linarith
        _ < 2 * η + h₀ * δ := by
            have := mul_le_mul_of_nonneg_left orientν hh₀
            linarith
    · have e : ⟪coordinateToEuclidean (Y p') - coordinateToEuclidean (Y p), ε • N p⟫ =
          ⟪c' - c, ε • N p⟫ - h₀ * ⟪ε' • N p' + ε • N p, ε • N p⟫ + 2 * h₀ := by
        have e' : coordinateToEuclidean (Y p') - coordinateToEuclidean (Y p) =
            (c' - c) - h₀ • (ε' • N p' + ε • N p) + (2 * h₀) • (ε • N p) := by
          rw [diffEq, smul_add, two_mul, add_smul]; abel
        rw [e', inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, unitν]
        ring
      have b1 : |⟪c' - c, ε • N p⟫| < 2 * η := by
        calc |⟪c' - c, ε • N p⟫| ≤ ‖c' - c‖ * ‖ε • N p‖ := abs_real_inner_le_norm _ _
          _ < 2 * η := by rw [unitν, mul_one]; exact hcc
      have b2 : |⟪ε' • N p' + ε • N p, ε • N p⟫| ≤ δ := by
        calc |⟪ε' • N p' + ε • N p, ε • N p⟫| ≤ ‖ε' • N p' + ε • N p‖ * ‖ε • N p‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ δ := by rw [unitν, mul_one]; exact orientν
      have b3 := mul_le_mul_of_nonneg_left (abs_le.mp b2).2 hh₀
      have b4 := mul_le_mul_of_nonneg_left (abs_le.mp b2).1 hh₀
      rw [mul_neg] at b4
      rw [abs_lt] at b1
      rw [e]
      exact ⟨by linarith, by linarith⟩

/-- **The packing bound for sheet-separated points of `V_B`.** -/
theorem upper_ball_packing {F : Finset M} {Q : Set M} {B R₁ r r' τ ρ η h₀ δ s R : ℝ}
    (G : ∀ q : M, q ∈ Q → UniformTangentGraph Y N q B R₁)
    (FQ : ∀ p ∈ F, p ∈ Q)
    (Qnear : ∀ p ∈ F, ∀ q : M,
      ‖coordinateToEuclidean (Y q) - coordinateToEuclidean (Y p)‖ ≤ ρ → q ∈ Q)
    (embedded : IsEmbedding Y) (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (unit : ∀ q, ‖N q‖ = 1) (Bp : 0 ≤ B) {ν : M → SurfaceEuclideanSpace}
    (orient : ∀ p ∈ F, ν p = N p ∨ ν p = -N p)
    (free : ∀ p ∈ F, ∀ s ∈ Ioo 0 ρ, ∀ m : M,
      coordinateToEuclidean (Y m) ≠ coordinateToEuclidean (Y p) + s • ν p)
    (hrR : r ≤ R₁) (fits : 4 * r + ρ < R₁) (rpos : 0 < r)
    (hτ : 0 < τ) (hρτ : ρ ≤ τ) (hBτ : 8 * B * τ ≤ 1) (room : 4 * τ < r)
    (tiltSmall : 2 * ((ρ + 10 * (8 * B) * τ ^ 2) / τ) ^ 2 ≤ (1 / 4) ^ 2)
    (small : 4 * B * r ≤ 1 / 4) (small' : 200 * B * r ≤ 1)
    (hη : 0 < η) (hh₀ : 0 ≤ h₀)
    (hδ₁ : 4 * B * ρ ≤ δ) (hδ₂ : 2 * ((ρ + 10 * (8 * B) * τ ^ 2) / τ) ^ 2 ≤ δ ^ 2)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (reach : 2 * η + 2 * h₀ ≤ ρ)
    (hr' : 2 * η + h₀ * δ < r') (room' : 2 * r' < r / 2)
    (lowR : 4 * (2 * η + h₀ * δ) ≤ 2 * h₀ - 2 * η - h₀ * δ)
    (highR : 2 * h₀ + 2 * η + h₀ * δ ≤ ρ - 2 * (2 * η + h₀ * δ))
    (sameFits : 102 * (2 * η + h₀ * δ) < r) (sameReach : 3 * (2 * η + h₀ * δ) < ρ)
    (hs : 2 * η + h₀ * δ ≤ s)
    (separated : ∀ p (hp : p ∈ F), ∀ p' ∈ F, p ≠ p' →
      ∀ a ∈ ball (0 : normalReferencePlane (N p)) R₁, (G p (FQ p hp)).parameter a = p' →
        s ≤ ‖a‖)
    (inside : ∀ p ∈ F, ‖coordinateToEuclidean (Y p)‖ < R) (hR : 0 < R) :
    (F.card : ℝ) * η ^ 3 ≤ (R + h₀ + η) ^ 3 := by
  classical
  have sign : ∀ p ∈ F, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ν p = ε • N p := by
    intro p hp
    rcases orient p hp with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, one_smul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h, neg_one_smul]⟩
  let cen : M → SurfaceEuclideanSpace := fun p => coordinateToEuclidean (Y p) + h₀ • ν p
  have disjoint : ∀ p ∈ F, ∀ p' ∈ F, p ≠ p' → Disjoint (ball (cen p) η) (ball (cen p') η) := by
    intro p hp p' hp' hne
    obtain ⟨ε, hε, hνp⟩ := sign p hp
    obtain ⟨ε', hε', hνp'⟩ := sign p' hp'
    have freeP : ∀ s ∈ Ioo 0 ρ, ∀ m : M,
        coordinateToEuclidean (Y m) ≠ coordinateToEuclidean (Y p) + s • (ε • N p) := by
      rw [← hνp]; exact free p hp
    have freeP' : ∀ s ∈ Ioo 0 ρ, ∀ m : M,
        coordinateToEuclidean (Y m) ≠ coordinateToEuclidean (Y p') + s • (ε' • N p') := by
      rw [← hνp']; exact free p' hp'
    have d := upper_balls_disjoint (G p (FQ p hp))
      (fun q hq => (G q (Qnear p hp q hq)).restrict hrR) embedded regular minimal perpendicular
      unit Bp hε hε' freeP freeP' hrR fits rpos hτ hρτ hBτ room tiltSmall small small' hη hh₀
      hδ₁ hδ₂ hδ0 hδ reach hr' room' lowR highR sameFits sameReach hs
      (separated p hp p' hp' hne)
    show Disjoint (ball (coordinateToEuclidean (Y p) + h₀ • ν p) η)
      (ball (coordinateToEuclidean (Y p') + h₀ • ν p') η)
    rw [hνp, hνp']
    exact d
  have inj : Set.InjOn cen F := by
    intro p hp p' hp' heq
    by_contra hne
    have d := disjoint p hp p' hp' hne
    rw [heq] at d
    exact Set.disjoint_left.mp d (mem_ball_self hη) (mem_ball_self hη)
  have card : (F.image cen).card = F.card := Finset.card_image_of_injOn inj
  have pairwise : ((F.image cen : Finset SurfaceEuclideanSpace) : Set SurfaceEuclideanSpace).PairwiseDisjoint
      (fun c => ball c η) := by
    intro x hx y hy hxy
    rw [Finset.coe_image] at hx hy
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨p', hp', rfl⟩ := hy
    have hne : p ≠ p' := fun h => hxy (by rw [h])
    exact disjoint p hp p' hp' hne
  have insideB : ∀ c ∈ F.image cen, ball c η ⊆ ball (0 : SurfaceEuclideanSpace) (R + h₀ + η) := by
    intro c hc
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
    apply ball_subset_ball'
    have hν : ‖ν p‖ = 1 := by
      rcases orient p hp with h | h <;> rw [h]
      · exact unit p
      · rw [norm_neg]; exact unit p
    have : dist (cen p) 0 ≤ ‖coordinateToEuclidean (Y p)‖ + h₀ := by
      rw [dist_zero_right]
      calc ‖coordinateToEuclidean (Y p) + h₀ • ν p‖
          ≤ ‖coordinateToEuclidean (Y p)‖ + ‖h₀ • ν p‖ := norm_add_le _ _
        _ = ‖coordinateToEuclidean (Y p)‖ + h₀ := by
            rw [norm_smul, hν, mul_one, Real.norm_of_nonneg hh₀]
    linarith [inside p hp]
  have bound := disjoint_balls_card_le hη (by linarith : (0 : ℝ) < R + h₀ + η) pairwise insideB
  rw [card] at bound
  exact bound

/-- **A maximal sheet-separated family of points of `V_B` exists; its size is `≤ C R³`.** -/
theorem upper_ball_maximal_family {S Q : Set M} {B R₁ r r' τ ρ η h₀ δ s R : ℝ}
    (G : ∀ q : M, q ∈ Q → UniformTangentGraph Y N q B R₁)
    (SQ : ∀ p ∈ S, p ∈ Q)
    (Qnear : ∀ p ∈ S, ∀ q : M,
      ‖coordinateToEuclidean (Y q) - coordinateToEuclidean (Y p)‖ ≤ ρ → q ∈ Q)
    (embedded : IsEmbedding Y) (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (unit : ∀ q, ‖N q‖ = 1) (Bp : 0 ≤ B) {ν : M → SurfaceEuclideanSpace}
    (orient : ∀ p ∈ S, ν p = N p ∨ ν p = -N p)
    (free : ∀ p ∈ S, ∀ s ∈ Ioo 0 ρ, ∀ m : M,
      coordinateToEuclidean (Y m) ≠ coordinateToEuclidean (Y p) + s • ν p)
    (hrR : r ≤ R₁) (fits : 4 * r + ρ < R₁) (rpos : 0 < r)
    (hτ : 0 < τ) (hρτ : ρ ≤ τ) (hBτ : 8 * B * τ ≤ 1) (room : 4 * τ < r)
    (tiltSmall : 2 * ((ρ + 10 * (8 * B) * τ ^ 2) / τ) ^ 2 ≤ (1 / 4) ^ 2)
    (small : 4 * B * r ≤ 1 / 4) (small' : 200 * B * r ≤ 1)
    (hη : 0 < η) (hh₀ : 0 ≤ h₀)
    (hδ₁ : 4 * B * ρ ≤ δ) (hδ₂ : 2 * ((ρ + 10 * (8 * B) * τ ^ 2) / τ) ^ 2 ≤ δ ^ 2)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (reach : 2 * η + 2 * h₀ ≤ ρ)
    (hr' : 2 * η + h₀ * δ < r') (room' : 2 * r' < r / 2)
    (lowR : 4 * (2 * η + h₀ * δ) ≤ 2 * h₀ - 2 * η - h₀ * δ)
    (highR : 2 * h₀ + 2 * η + h₀ * δ ≤ ρ - 2 * (2 * η + h₀ * δ))
    (sameFits : 102 * (2 * η + h₀ * δ) < r) (sameReach : 3 * (2 * η + h₀ * δ) < ρ)
    (hs : 2 * η + h₀ * δ ≤ s)
    (inside : ∀ p ∈ S, ‖coordinateToEuclidean (Y p)‖ < R) (hR : 0 < R) :
    ∃ F : Finset M, (F : Set M) ⊆ S ∧ (F.card : ℝ) * η ^ 3 ≤ (R + h₀ + η) ^ 3 ∧
      ∀ x ∈ S, x ∈ F ∨ ∃ y ∈ F,
        (∃ hx : x ∈ Q, ∃ a ∈ ball (0 : normalReferencePlane (N x)) s, (G x hx).parameter a = y) ∨
        (∃ hy : y ∈ Q, ∃ a ∈ ball (0 : normalReferencePlane (N y)) s, (G y hy).parameter a = x) := by
  classical
  let close : M → M → Prop := fun x y =>
    ∃ hx : x ∈ Q, ∃ a ∈ ball (0 : normalReferencePlane (N x)) s, (G x hx).parameter a = y
  have packing : ∀ F : Finset M, (F : Set M) ⊆ S →
      (F : Set M).Pairwise (fun x y => ¬ close x y) → (F.card : ℝ) * η ^ 3 ≤ (R + h₀ + η) ^ 3 := by
    intro F hFS hsep
    refine upper_ball_packing (F := F) G (fun p hp => SQ p (hFS hp))
      (fun p hp => Qnear p (hFS hp)) embedded regular minimal perpendicular unit Bp
      (fun p hp => orient p (hFS hp)) (fun p hp => free p (hFS hp)) hrR fits rpos hτ hρτ hBτ
      room tiltSmall small small' hη hh₀ hδ₁ hδ₂ hδ0 hδ reach hr' room' lowR highR sameFits
      sameReach hs ?_ (fun p hp => inside p (hFS hp)) hR
    intro p hp p' hp' hne a ha hap
    by_contra hlt
    exact hsep hp hp' hne ⟨SQ p (hFS hp), a, mem_ball_zero_iff.mpr (lt_of_not_ge hlt), hap⟩
  have hη3 : 0 < η ^ 3 := pow_pos hη 3
  obtain ⟨F, hFS, hsep, hmax⟩ := exists_maximal_separated_finset S close
    (K := ⌊(R + h₀ + η) ^ 3 / η ^ 3⌋₊) (fun F hFS hsep => by
      apply Nat.le_floor
      rw [le_div_iff₀ hη3]
      exact packing F hFS hsep)
  exact ⟨F, hFS, packing F hFS hsep, hmax⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.upper_balls_disjoint
#print axioms TwoAxisHelicoid.upper_ball_packing
#print axioms TwoAxisHelicoid.upper_ball_maximal_family
