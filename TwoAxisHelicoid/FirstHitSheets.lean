import TwoAxisHelicoid.SheetDichotomy

/-!
# The hit sheet of the first-hit function is tilted only slightly

For the first-hit function of CM II Lemma 2.15 the hit point `p₂` lies at height `t ≠ 0` on the
normal line of the base point `p₁`. It is then not on the base sheet (`normal_hit_not_on_sheet`).
By the "same sheet or disjoint sheets" dichotomy, the curvature-scale sheets at `p₁` and `p₂`
are disjoint, so the tilt bound (2.12) (`uniformTangentGraph_sheet_tilt`) applies
(`first_hit_normal_tilt`):

  `‖N p₁ - σ N p₂‖² ≤ 2 ((ρ + 80 B τ²)/τ)²`.

This is the tilt `d` of `normal_graph_small_of_tilt` (smallness of the first-hit function) and of
`exists_transversal_equiv` (transversality of the hit).

`UniformTangentGraph.restrict` shrinks a sheet to a smaller radius.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Metric Filter Topology Complex
open scoped Topology ContDiff RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
  {N : M → SurfaceEuclideanSpace}

/-- A curvature-scale sheet restricted to a smaller radius. -/
def UniformTangentGraph.restrict {p : M} {B r r' : ℝ} (G : UniformTangentGraph Y N p B r)
    (h : r' ≤ r) : UniformTangentGraph Y N p B r' where
  parameter := G.parameter
  center := G.center
  continuous := G.continuous.mono (ball_subset_ball h)
  injective := G.injective.mono (ball_subset_ball h)
  smooth := fun u hu => G.smooth u (ball_subset_ball h hu)
  travel := fun u hu => G.travel u (ball_subset_ball h hu)
  normal_change := fun u hu => G.normal_change u (ball_subset_ball h hu)
  projection := fun u hu => G.projection u (ball_subset_ball h hu)
  graph := fun u hu => G.graph u (ball_subset_ball h hu)
  speed := fun u hu => G.speed u (ball_subset_ball h hu)
  normal_speed := fun u hu => G.normal_speed u (ball_subset_ball h hu)
  hessian := fun u hu => G.hessian u (ball_subset_ball h hu)

/-- **The hit sheet is disjoint from the base sheet.** -/
theorem first_hit_sheets_disjoint {p₁ p₂ : M} {B R₁ r t : ℝ}
    (G₁ : UniformTangentGraph Y N p₁ B R₁) (G₂ : UniformTangentGraph Y N p₂ B r)
    (embedded : IsEmbedding Y) (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (unit₁ : ‖N p₁‖ = 1) (rpos : 0 < r) (ht : t ≠ 0)
    (hit : coordinateToEuclidean (Y p₂) = coordinateToEuclidean (Y p₁) + t • N p₁)
    (fits : 4 * r + |t| < R₁) :
    ∀ a ∈ ball (0 : normalReferencePlane (N p₁)) R₁,
      ∀ b ∈ ball (0 : normalReferencePlane (N p₂)) r, G₁.parameter a ≠ G₂.parameter b := by
  have close : ‖coordinateToEuclidean (Y p₂) - coordinateToEuclidean (Y p₁)‖ ≤ |t| := by
    rw [hit, add_sub_cancel_left, norm_smul, unit₁, mul_one, Real.norm_eq_abs]
  rcases uniformTangentGraph_same_sheet_or_disjoint G₁ G₂ embedded regular unit₁ rpos close fits
    with h | h
  · exact h
  · exact absurd h (normal_hit_not_on_sheet G₁ unit₁ ht hit)

/-- **The tilt between the base and hit normals (CM II (2.12)).** -/
theorem first_hit_normal_tilt {p₁ p₂ : M} {B R₁ r t τ : ℝ}
    (G₁ : UniformTangentGraph Y N p₁ B R₁) (G₂ : UniformTangentGraph Y N p₂ B r)
    (embedded : IsEmbedding Y) (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (unit₁ : ‖N p₁‖ = 1) (unit₂ : ‖N p₂‖ = 1) (Bp : 0 ≤ B) (rpos : 0 < r) (hrR : r ≤ R₁)
    (ht : t ≠ 0)
    (hit : coordinateToEuclidean (Y p₂) = coordinateToEuclidean (Y p₁) + t • N p₁)
    (fits : 4 * r + |t| < R₁)
    (hτ : 0 < τ) (htτ : |t| ≤ τ) (hBτ : 8 * B * τ ≤ 1) (room : 4 * τ < r) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ‖N p₁ - σ • N p₂‖ ^ 2 ≤ 2 * ((|t| + 10 * (8 * B) * τ ^ 2) / τ) ^ 2 := by
  have disjoint := first_hit_sheets_disjoint G₁ G₂ embedded regular unit₁ rpos ht hit fits
  let G₁r := G₁.restrict hrR
  have close : ‖coordinateToEuclidean (Y p₂) - coordinateToEuclidean (Y p₁)‖ ≤ |t| := by
    rw [hit, add_sub_cancel_left, norm_smul, unit₁, mul_one, Real.norm_eq_abs]
  have tilt := uniformTangentGraph_sheet_tilt G₁r G₂ embedded embedded regular regular
    perpendicular perpendicular unit₁ unit₂ Bp
    (fun a ha b hb h => disjoint a (ball_subset_ball hrR ha) b hb (embedded.injective h))
    hτ htτ hBτ room close
  obtain ⟨σ, hσ, hsq⟩ := unit_normal_sign_near unit₁ unit₂
  refine ⟨σ, hσ, hsq.trans ?_⟩
  have hdiv : ‖N p₁ - ⟪N p₁, N p₂⟫ • N p₂‖ ≤ (|t| + 10 * (8 * B) * τ ^ 2) / τ := by
    rw [le_div_iff₀ hτ, mul_comm]
    exact tilt
  have h0 : 0 ≤ ‖N p₁ - ⟪N p₁, N p₂⟫ • N p₂‖ := norm_nonneg _
  have := pow_le_pow_left₀ h0 hdiv 2
  linarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.first_hit_normal_tilt
