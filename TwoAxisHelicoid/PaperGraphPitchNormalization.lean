import TwoAxisHelicoid.PaperGeneralGraphEnd

/-! # Undoing the pitch normalization in the general graph-end theorem -/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology Bornology Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- The physical normalization is a positive similarity, including for negative
pitch; it carries the specified reference helicoid to `H₁`. -/
theorem pitch_normalization_similarity {α : ℝ} (ha : α ≠ 0) :
    ∃ V : E3 ≃ᵢ E3,
      (∀ v : Fin 3 → ℝ, |α| • V (coordinateToEuclidean v) =
        coordinateToEuclidean (axisSpatialNormalization ha ![0, 0, 0] v)) ∧
      (fun x => |α| • V x) '' helicoidSurface α⁻¹ = helicoidSurface 1 := by
  classical
  let N := axisSpatialNormalization ha ![0, 0, 0]
  have hN (v : Fin 3 → ℝ) : N v = ![-(α * v 0), -(α * v 1), α * v 2] := by
    rw [show N v = axisSpatialNormalization ha ![0, 0, 0] v from rfl,
      axisSpatialNormalization_apply]
    funext j
    fin_cases j <;> simp
  have habs : 0 < |α| := abs_pos.mpr ha
  let ε := α / |α|
  have hε : ε * ε = 1 := by
    change (α / |α|) * (α / |α|) = 1
    rw [div_mul_div_comm, ← sq, ← sq, sq_abs, div_self (pow_ne_zero 2 ha)]
  have hεα : |α| * ε = α := by
    change |α| * (α / |α|) = α
    rw [mul_div_cancel₀ α habs.ne']
  let Llin : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun v => ![-(ε * v 0), -(ε * v 1), ε * v 2]
      map_add' := fun x y => by funext j; fin_cases j <;> simp <;> ring
      map_smul' := fun k x => by funext j; fin_cases j <;> simp <;> ring }
  have hinv : ∀ v, Llin (Llin v) = v := fun v => by
    funext j
    fin_cases j
    · show -(ε * -(ε * v 0)) = v 0
      linear_combination v 0 * hε
    · show -(ε * -(ε * v 1)) = v 1
      linear_combination v 1 * hε
    · show ε * (ε * v 2) = v 2
      linear_combination v 2 * hε
  let L₀ : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    (LinearEquiv.ofInvolutive Llin hinv).toContinuousLinearEquiv
  have hL₀ (v : Fin 3 → ℝ) : L₀ v = ![-(ε * v 0), -(ε * v 1), ε * v 2] := rfl
  have orth : ∀ u v, L₀ u ⬝ᵥ L₀ v = u ⬝ᵥ v := by
    intro u v
    simp only [hL₀, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    linear_combination (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * hε
  let F : HelicoidSpatialFrame := ⟨L₀, orth, 0⟩
  let V := F.isometry
  have hT (v : Fin 3 → ℝ) : |α| • V (coordinateToEuclidean v) = coordinateToEuclidean (N v) := by
    change |α| • coordinateToEuclidean ((0 : Fin 3 → ℝ) + L₀ v) = _
    rw [zero_add, ← map_smul, hN, hL₀]
    congr 1
    ext j
    fin_cases j
    · show |α| * -(ε * v 0) = -(α * v 0)
      linear_combination -(v 0) * hεα
    · show |α| * -(ε * v 1) = -(α * v 1)
      linear_combination -(v 1) * hεα
    · show |α| * (ε * v 2) = α * v 2
      linear_combination v 2 * hεα
  refine ⟨V, hT, ?_⟩
  have hmap (b : ℝ × ℝ) :
      |α| • V (helicoidMap α⁻¹ b) = helicoidMap 1 (-(α * b.1), b.2) := by
    unfold helicoidMap
    rw [hT, hN]
    congr 1
    ext j
    fin_cases j <;> simp <;> field_simp [ha]
  ext x
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨(-(α * b.1), b.2), (hmap b).symm⟩
  · rintro ⟨b, rfl⟩
    refine ⟨helicoidMap α⁻¹ (-(α⁻¹ * b.1), b.2), ⟨_, rfl⟩, ?_⟩
    change |α| • V (helicoidMap α⁻¹ (-(α⁻¹ * b.1), b.2)) = helicoidMap 1 b
    rw [hmap]
    congr 1
    apply Prod.ext
    · change -(α * -(α⁻¹ * b.1)) = b.1
      field_simp [ha]
    · rfl

/-- A graph proved after physical normalization is a graph over the original
specified helicoid, with exactly the definition of the final paper. -/
theorem graph_end_of_normalized_image {M : Type*} [TopologicalSpace M]
    (X : M → Fin 3 → ℝ) {α : ℝ} (ha : α ≠ 0)
    (hg : HasC1GraphEndOverStandard
      (range (coordinateToEuclidean ∘ axisSpatialNormalization ha ![0, 0, 0] ∘ X)) 1) :
    HasC1GraphEnd (range (coordinateToEuclidean ∘ X)) (helicoidSurface α⁻¹) := by
  obtain ⟨V, hV, hH⟩ := pitch_normalization_similarity ha
  have hM : (fun x => |α| • V x) '' range (coordinateToEuclidean ∘ X) =
      range (coordinateToEuclidean ∘ axisSpatialNormalization ha ![0, 0, 0] ∘ X) := by
    rw [← range_comp]
    apply congrArg range
    funext q
    exact hV (X q)
  apply graph_end_of_similarity (abs_pos.mpr ha) V
  rw [hM, hH]
  refine ⟨IsometryEquiv.refl E3, 1, one_ne_zero, (image_id _).symm, ?_⟩
  rw [show (IsometryEquiv.refl E3).symm ''
      range (coordinateToEuclidean ∘ axisSpatialNormalization ha ![0, 0, 0] ∘ X) =
      range (coordinateToEuclidean ∘ axisSpatialNormalization ha ![0, 0, 0] ∘ X)
      from image_id _]
  exact hg

/-- Proposition 4.4 for a helicoid in its standard placement and arbitrary
nonzero signed pitch.  The topology has exactly one end, with no genus bound. -/
theorem proposition_4_4_standard {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (X : M → Fin 3 → ℝ) (cl : IsClosedEmbedding X)
    (sm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ X)
    (di : ∀ q, Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) X q))
    (minimal : ∀ q, coordinateMeanCurvature (X ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (one : HasExactlyOneEnd M)
    {K : Set M} (kc : IsCompact K) {C : ℝ} (nonneg : 0 ≤ C)
    (bound : ∀ q ∉ K, |chartGaussianCurvature (X ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)| ≤ C)
    {p : ℝ} (hp : p ≠ 0)
    (pos : DistTendsToZero (range (coordinateToEuclidean ∘ X)) (helicoidSurface p)) :
    HasC1GraphEnd (range (coordinateToEuclidean ∘ X)) (helicoidSurface p) := by
  have hpos : ApproachesSetAtInfinity (range X) (range (axisRuledHelicoid I p⁻¹ 0)) := by
    rw [← helicoid_preimage p hp]
    intro ε hε
    obtain ⟨R, hR⟩ := pos ε hε
    refine ⟨R, ?_⟩
    rintro _ ⟨q, rfl⟩ hq
    have h1 := hR _ ⟨q, rfl⟩ (hq.trans (norm_le_norm_coord _))
    obtain ⟨y, hy, hdy⟩ := (infDist_lt_iff (Set.range_nonempty (helicoidMap p))).mp h1
    refine ⟨WithLp.ofLp y, show coordinateToEuclidean (WithLp.ofLp y) ∈ helicoidSurface p from hy, ?_⟩
    calc dist (X q) (WithLp.ofLp y) = ‖X q - WithLp.ofLp y‖ := dist_eq_norm _ _
      _ ≤ ‖coordinateToEuclidean (X q - WithLp.ofLp y)‖ := norm_le_norm_coord _
      _ = dist (coordinateToEuclidean (X q)) y := by rw [map_sub, dist_eq_norm]; rfl
      _ < ε := hdy
  have hg := normalized_image_graph_of_gaussian_bound X cl sm di minimal one kc nonneg bound
    (inv_ne_zero hp) hpos
  simpa only [inv_inv] using graph_end_of_normalized_image X (inv_ne_zero hp) hg

end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.pitch_normalization_similarity
#print axioms TwoAxisHelicoid.Paper.proposition_4_4_standard
