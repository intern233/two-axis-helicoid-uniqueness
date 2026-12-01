import TwoAxisHelicoid.PaperTheorem15
import TwoAxisHelicoid.PaperOneEndTopology
import TwoAxisHelicoid.UnmarkedPositionalGraph
import TwoAxisHelicoid.ManuscriptC1GraphAdmissibility

/-!
# The image-level graph conclusion of Proposition 4.4

These bridges have an arbitrary surface as their domain.  In particular they do
not use `PaperSurface`, the punctured-torus topology, or straight axes.  They
identify the geometric end theorem's actual single-sheeted graph with the
literal graph definition of the final paper.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology Bornology Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- The existing actual single-sheeted tube graph is a graph of the actual
surface image in the precise sense of Definition 3.1, without a genus assumption. -/
theorem graph_end_over_one_of_tube_graph {M : Type*} [TopologicalSpace M]
    (X : M → Fin 3 → ℝ) (cl : IsClosedEmbedding X)
    (hg : HasHelicoidC1End (coordinateToTube ∘ X)) :
    HasC1GraphEndOverStandard (range (coordinateToEuclidean ∘ X)) 1 := by
  classical
  let Y : M → E3 := coordinateToEuclidean ∘ X
  have hY : IsClosedEmbedding Y :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph.isClosedEmbedding).comp cl
  obtain ⟨S, hSc, R, -, E, u, hu, hform, hdec⟩ := hg.manuscript_graph
  let K := Y '' Sᶜ
  let W := exteriorPlaneBase R
  have hWc : Wᶜ = closedBall (0 : ℝ × ℝ) R := by
    ext b
    simp [W, exteriorPlaneBase, not_lt, mem_closedBall, dist_zero_right]
  let φ := hY.isEmbedding.toHomeomorph
  have hφ (y : M) : (φ y : E3) = Y y := rfl
  have notK (y : M) (hy : y ∈ S) : Y y ∉ K := by
    rintro ⟨y', hy', he⟩
    exact hy' (hY.injective he ▸ hy)
  let e : W ≃ₜ (range Y \ K : Set E3) :=
    { toFun := fun b => ⟨Y (E.symm b), ⟨_, rfl⟩, notK _ (E.symm b).2⟩
      invFun := fun z => E ⟨φ.symm ⟨z.1, z.2.1⟩, by
        by_contra hn
        apply z.2.2
        refine ⟨_, hn, ?_⟩
        rw [← hφ, φ.apply_symm_apply]⟩
      left_inv := fun b => by
        have h1 : (⟨Y (E.symm b), ⟨_, rfl⟩⟩ : range Y) = φ (E.symm b) := rfl
        simp only [h1, φ.symm_apply_apply]
        exact E.apply_symm_apply b
      right_inv := fun z => by
        apply Subtype.ext
        simp only [Homeomorph.symm_apply_apply]
        rw [← hφ, φ.apply_symm_apply]
      continuous_toFun := continuous_induced_rng.2
        (hY.continuous.comp (continuous_subtype_val.comp E.symm.continuous))
      continuous_invFun := E.continuous.comp (continuous_induced_rng.2
        (φ.symm.continuous.comp (continuous_induced_rng.2 continuous_subtype_val))) }
  have hext (b : W) : extendOpenScalar u b.1 = u b := by simp [extendOpenScalar]
  refine ⟨K, W, extendOpenScalar u, hSc.image hY.continuous, ?_, exteriorPlaneBase_isOpen R,
    by rw [hWc]; exact isCompact_closedBall _ _, hu, ⟨e, fun b => ?_⟩, ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact ⟨y, rfl⟩
  · change Y (E.symm b) = _
    rw [hext]
    exact tube_to_paper _ (u b) b.1.1 b.1.2 (hform b).2
  · rw [← Filter.subtype_coe_map_comap, tendsto_map'_iff]
    refine hdec.congr fun b => ?_
    simp only [Function.comp, hext]
    congr 1
    unfold helicoidGradNorm helicoidGraphGradientNorm
    rw [helicoidQ, Real.sq_sqrt (by positivity)]
    congr 3
    ring

/-- Similarity invariance is reversible for the exact graph definition. -/
theorem graph_end_of_similarity {M H : Set E3} {c : ℝ} (hc : 0 < c) (V : E3 ≃ᵢ E3)
    (h : HasC1GraphEnd ((fun x => c • V x) '' M) ((fun x => c • V x) '' H)) :
    HasC1GraphEnd M H := by
  have h' := graphEnd_isometry V.symm (graphEnd_smul' (inv_pos.mpr hc) h)
  have cancel (A : Set E3) :
      V.symm '' ((fun x => c⁻¹ • x) '' ((fun x => c • V x) '' A)) = A := by
    rw [image_image, image_image]
    have hf : (fun x : E3 => V.symm (c⁻¹ • (c • V x))) = id := by
      funext x
      rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul, V.symm_apply_apply]
      rfl
    rw [hf, image_id]
  rwa [cancel M, cancel H] at h'

/-- The normalized image in the general positional theorem already has the
literal graph-end conclusion of Proposition 4.4.  This intermediate result does
not yet undo the pitch normalization or the placement of a general helicoid. -/
theorem normalized_image_graph_of_gaussian_bound {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (X : M → Fin 3 → ℝ) (cl : IsClosedEmbedding X)
    (sm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ X)
    (di : ∀ q, Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) X q))
    (minimal : ∀ q, coordinateMeanCurvature (X ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (one : HasExactlyOneEnd M)
    {K : Set M} (kc : IsCompact K) {C : ℝ} (nonneg : 0 ≤ C)
    (bound : ∀ q ∉ K, |chartGaussianCurvature (X ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)| ≤ C)
    {α : ℝ} (ha : α ≠ 0)
    (pos : ApproachesSetAtInfinity (range X) (range (axisRuledHelicoid I α 0))) :
    HasC1GraphEndOverStandard
      (range (coordinateToEuclidean ∘ axisSpatialNormalization ha ![0, 0, 0] ∘ X)) 1 := by
  exact graph_end_over_one_of_tube_graph _
    ((axisSpatialNormalization ha ![0, 0, 0]).isClosedEmbedding.comp cl)
    (one_ended_positional_graph_of_gaussian_bound X cl sm di minimal
      one.connected_compact_tails kc nonneg bound ha pos)

end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.graph_end_over_one_of_tube_graph
#print axioms TwoAxisHelicoid.Paper.graph_end_of_similarity
#print axioms TwoAxisHelicoid.Paper.normalized_image_graph_of_gaussian_bound
