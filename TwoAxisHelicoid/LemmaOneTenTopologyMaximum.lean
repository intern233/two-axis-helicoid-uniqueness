import TwoAxisHelicoid.RegularMinimalDistanceMaximum
import TwoAxisHelicoid.MinimalCurvatureProjectionSection

/-!
# CM II Lemma 1.10, topology T5: the convex hull property in a non-conformal parameter

CM II, proof of Lemma 1.10 (`external-search/colding-minicozzi-multivalued-graphs.txt`, p. 4):
"Since `x₁² + x₂²` is subharmonic on the disk `B_{8s}`, these circles bound disks in `B_{8s}`".
We need the maximum principle in the Gauss polar parameter, which is not conformal. It comes from
`regular_minimal_no_local_distance_max` (the distance to a point has no interior local maximum on
a regular minimal parametrization; the isothermal chart is constructed there):

* `lemma110_top_distance_frontier_max`: on a compact parameter set `K`, the distance to a point
  is maximal on `frontier K`.
* `lemma110_top_cylinder_hull`: if `F(frontier K)` lies in the solid cylinder
  `‖Π_e (x - c)‖ ≤ ρ`, so does `F(K)`. A point outside the cylinder is separated from the compact
  set `F(frontier K)` by a ball with a far away center `c - R a` (this is the perturbation
  `ℓ ∘ F + ε |F|²` of a linear function: `|x - c + R a|² = R² + 2R(ℓ(x) + |x - c|²/(2R))`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Metric Topology
open scoped ContDiff Topology RealInnerProductSpace

/-- **Maximum principle for the distance to a point.** -/
theorem lemma110_top_distance_frontier_max {F : ℂ → Fin 3 → ℝ} {U K : Set ℂ} (openU : IsOpen U)
    (smooth : ∀ z ∈ U, ContDiffAt ℝ 2 F z) (immersion : ∀ z ∈ U, Injective (fderiv ℝ F z))
    (minimal : ∀ z ∈ U, coordinateMeanCurvature F z = 0) (compact : IsCompact K) (sub : K ⊆ U)
    (c : SurfaceEuclideanSpace) {z : ℂ} (hz : z ∈ K) :
    ∃ w ∈ frontier K,
      dist (coordinateToEuclidean (F z)) c ≤ dist (coordinateToEuclidean (F w)) c := by
  have continuousOnK : ContinuousOn (fun v => dist (coordinateToEuclidean (F v)) c) K := by
    intro v hv
    have hc := (smooth v (sub hv)).continuousAt
    exact ContinuousAt.continuousWithinAt
      ((coordinateToEuclidean.continuous.continuousAt.comp hc).dist continuousAt_const)
  obtain ⟨w, hwK, hmax⟩ := compact.exists_isMaxOn ⟨z, hz⟩ continuousOnK
  refine ⟨w, ?_, hmax hz⟩
  by_contra hw
  have interiorW : w ∈ interior K := by
    by_contra hi
    exact hw ⟨subset_closure hwK, hi⟩
  apply regular_minimal_no_local_distance_max (smooth w (sub hwK)) (immersion w (sub hwK))
    (Filter.eventually_of_mem (openU.mem_nhds (sub hwK)) (fun v hv => minimal v hv)) c
  exact Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp interiorW)
    (fun v hv => hmax hv)

/-- **Cylinder hull.** A compact piece of a regular minimal parametrization whose frontier lies
in the solid cylinder `‖Π_e (x - c)‖ ≤ ρ` lies in it. -/
theorem lemma110_top_cylinder_hull {F : ℂ → Fin 3 → ℝ} {U K : Set ℂ} (openU : IsOpen U)
    (smooth : ∀ z ∈ U, ContDiffAt ℝ 2 F z) (immersion : ∀ z ∈ U, Injective (fderiv ℝ F z))
    (minimal : ∀ z ∈ U, coordinateMeanCurvature F z = 0) (compact : IsCompact K) (sub : K ⊆ U)
    {e c : SurfaceEuclideanSpace} (unit : ‖e‖ = 1) {ρ : ℝ} (nonneg : 0 ≤ ρ)
    (edge : ∀ z ∈ frontier K,
      ‖fixedNormalProjection e (coordinateToEuclidean (F z) - c)‖ ≤ ρ) :
    ∀ z ∈ K, ‖fixedNormalProjection e (coordinateToEuclidean (F z) - c)‖ ≤ ρ := by
  intro z₁ hz₁
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨y₁, hy₁⟩ : ∃ y, y = coordinateToEuclidean (F z₁) - c := ⟨_, rfl⟩
  obtain ⟨P₁, hP₁⟩ : ∃ P, P = fixedNormalProjection e y₁ := ⟨_, rfl⟩
  rw [← hy₁, ← hP₁] at hlt
  have mpos : 0 < ‖P₁‖ := nonneg.trans_lt hlt
  -- a bound for `F` on the frontier
  have compactFrontier : IsCompact (frontier K) :=
    compact.of_isClosed_subset isClosed_frontier compact.isClosed.frontier_subset
  have continuousFrontier :
      ContinuousOn (fun v => coordinateToEuclidean (F v) - c) (frontier K) := by
    intro v hv
    have hc := (smooth v (sub (compact.isClosed.frontier_subset hv))).continuousAt
    exact ((coordinateToEuclidean.continuous.continuousAt.comp hc).sub
      continuousAt_const).continuousWithinAt
  obtain ⟨M, hM⟩ := compactFrontier.exists_bound_of_continuousOn continuousFrontier
  -- the far center
  obtain ⟨R, hR⟩ : ∃ R, R = (M ^ 2 + 1) / (‖P₁‖ - ρ) := ⟨_, rfl⟩
  have gap : 0 < ‖P₁‖ - ρ := by linarith
  have Rpos : 0 < R := by
    rw [hR]
    exact div_pos (by positivity) gap
  have key : 2 * R * (‖P₁‖ - ρ) = 2 * (M ^ 2 + 1) := by
    rw [hR]
    field_simp
  obtain ⟨w, hw, hdist⟩ := lemma110_top_distance_frontier_max openU smooth immersion minimal
    compact sub (c - (R / ‖P₁‖) • P₁) hz₁
  -- inner products with `P₁`
  have eP : ⟪e, P₁⟫ = 0 := by
    rw [hP₁, fixedNormalProjection_apply, projectedTangentVelocity, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, unit, real_inner_comm]
    ring
  have innerProj : ∀ y, ⟪y, P₁⟫ = ⟪fixedNormalProjection e y, P₁⟫ := by
    intro y
    rw [fixedNormalProjection_apply, projectedTangentVelocity, inner_sub_left,
      real_inner_smul_left, eP, mul_zero, sub_zero]
  have shape : ∀ v, coordinateToEuclidean (F v) - (c - (R / ‖P₁‖) • P₁) =
      (coordinateToEuclidean (F v) - c) + (R / ‖P₁‖) • P₁ := by
    intro v
    abel
  have normSq : ∀ y, ‖y + (R / ‖P₁‖) • P₁‖ ^ 2 = ‖y‖ ^ 2 + 2 * (R / ‖P₁‖) * ⟪y, P₁⟫ + R ^ 2 := by
    intro y
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos Rpos mpos)]
    field_simp
  -- at the frontier point `w`
  have pw : ⟪coordinateToEuclidean (F w) - c, P₁⟫ ≤ ρ * ‖P₁‖ := by
    rw [innerProj]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (edge w hw) (norm_nonneg _))
  have dw : dist (coordinateToEuclidean (F w)) (c - (R / ‖P₁‖) • P₁) ^ 2 ≤
      M ^ 2 + 2 * R * ρ + R ^ 2 := by
    rw [dist_eq_norm, shape, normSq]
    have h₁ : (R / ‖P₁‖) * ⟪coordinateToEuclidean (F w) - c, P₁⟫ ≤ (R / ‖P₁‖) * (ρ * ‖P₁‖) :=
      mul_le_mul_of_nonneg_left pw (div_pos Rpos mpos).le
    have h₂ : (R / ‖P₁‖) * (ρ * ‖P₁‖) = R * ρ := by
      field_simp
    have h₃ : ‖coordinateToEuclidean (F w) - c‖ ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hM w hw) 2
    nlinarith
  -- at the point `z₁` outside the cylinder
  have p₁ : ⟪y₁, P₁⟫ = ‖P₁‖ ^ 2 := by
    rw [innerProj, ← hP₁, real_inner_self_eq_norm_sq]
  have d₁ : 2 * R * ‖P₁‖ + R ^ 2 ≤
      dist (coordinateToEuclidean (F z₁)) (c - (R / ‖P₁‖) • P₁) ^ 2 := by
    rw [dist_eq_norm, shape, ← hy₁, normSq, p₁]
    have h₁ : 2 * (R / ‖P₁‖) * ‖P₁‖ ^ 2 = 2 * R * ‖P₁‖ := by
      field_simp
    nlinarith [sq_nonneg ‖y₁‖]
  have mono : dist (coordinateToEuclidean (F z₁)) (c - (R / ‖P₁‖) • P₁) ^ 2 ≤
      dist (coordinateToEuclidean (F w)) (c - (R / ‖P₁‖) • P₁) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hdist 2
  nlinarith [sq_nonneg M]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.lemma110_top_distance_frontier_max
#print axioms TwoAxisHelicoid.lemma110_top_cylinder_hull
