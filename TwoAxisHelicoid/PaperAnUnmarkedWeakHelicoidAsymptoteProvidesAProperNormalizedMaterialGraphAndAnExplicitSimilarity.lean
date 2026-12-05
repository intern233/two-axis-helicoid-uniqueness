import TwoAxisHelicoid.PaperEveryWeakHelicoidAsymptoteOfAnUnmarkedOriginalPuncturedTorusIsTheSameStrongGraphEnd
import TwoAxisHelicoid.GeometricGraphEndProposition
import TwoAxisHelicoid.HelicoidEndReparameterization
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace unitInterval

theorem the_original_unit_positional_asymptote_yields_an_actual_normalized_tube_parameterization
    (s : PaperSurface) (near : DistTendsToZero s.image (helicoidSurface 1)) :
    HasHelicoidC1End (coordinateToTube ∘ axisSpatialNormalization (show (1:ℝ) ≠ 0 from one_ne_zero) ![0,0,0] ∘ s.position) := by
  let X := coordinateToEuclidean ∘ s.position
  obtain ⟨B,C,cp,bound⟩ := a_positional_unit_helicoid_asymptote_bounds_all_original_end_curvatures_without_any_contained_line s near
  have proper : IsProperMap X := (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isProperMap
  have pos : ApproachesSetAtInfinity (range s.position) (range (axisRuledHelicoid Complex.I 1 0)) := by
    have weak := approaches_of_dist s (range_nonempty (helicoidMap 1)) near
    change ApproachesSetAtInfinity (range s.position) (coordinateToEuclidean ⁻¹' helicoidSurface 1) at weak
    simpa only [helicoid_preimage 1 one_ne_zero,inv_one] using weak
  refine one_ended_positional_graph_of_gaussian_bound s.position s.closedEmbedding s.smooth s.immersion s.minimal
    (punctured_handle_connected_tails s.topologicalType) (proper.isCompact_preimage (isCompact_closedBall 0 B))
    (sq_nonneg C) ?_ one_ne_zero pos
  intro p outside
  have far : B ≤ ‖X p‖ := le_of_lt (lt_of_not_ge (fun hp => outside (mem_closedBall_zero_iff.mpr hp)))
  have k := regular_minimal_chart_gaussian_nonpositive (s.regular_charts p) ((chartAt ℂ p).map_source (mem_chart_source ℂ p)) (s.minimal p)
  rw [abs_of_nonpos k, ←show (surfaceCurvatureScale s.position p)^2 =
    -chartGaussianCurvature (s.position ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) from Real.sq_sqrt (neg_nonneg.mpr k)]
  exact pow_le_pow_left₀ (surfaceCurvatureScale_nonnegative _ _) (bound p far) 2

/-- One positive scale and one Euclidean frame carry the same original
material points to an actual helicoidal tube graph. -/
theorem every_unmarked_original_weak_helicoid_asymptote_has_a_normalized_material_graph_in_a_genuine_similarity
    (s : PaperSurface) {H : Set E3} (hh : IsHelicoid H) (near : DistTendsToZero s.image H) :
    ∃ (c : ℝ) (cp : 0<c) (F : HelicoidSpatialFrame),
      HasHelicoidC1End (coordinateToTube ∘ axisSpatialNormalization (show (1:ℝ) ≠ 0 from one_ne_zero) ![0,0,0] ∘
        ((s.transport F).scale c cp).position) := by
  obtain ⟨_,U,p,hp,rfl,_⟩ := hh
  obtain ⟨V,_,model⟩ := pitch_normalization_similarity (inv_ne_zero hp)
  rw [inv_inv] at model
  let W := U.symm.trans V
  let c := |p⁻¹|
  have cp : 0 < c := abs_pos.mpr (inv_ne_zero hp)
  let L := fun x : E3 => c • W x
  have imageH : L '' (U '' helicoidSurface p) = helicoidSurface 1 := by
    rw [image_image]
    simpa only [L,W,IsometryEquiv.trans_apply,U.symm_apply_apply] using model
  have dressed := positive_scaling_preserves_positional_approach
    (((range_nonempty (helicoidMap p)).image U).image W) (dist_isometry_image' W near) cp
  rw [image_image,image_image] at dressed
  change DistTendsToZero (L '' s.image) (L '' (U '' helicoidSurface p)) at dressed
  rw [imageH] at dressed
  obtain ⟨F,hF⟩ := frame_of_isometry W.symm
  let t := (s.transport F).scale c cp
  have imt : t.image = L '' s.image := by
    rw [PaperSurface.scale_image]
    have rigid : (s.transport F).image = W '' s.image := by
      change range (coordinateToEuclidean ∘ (F.homeo ∘ s.position)) = W '' range (coordinateToEuclidean ∘ s.position)
      rw [←range_comp]
      congr 1
      funext q
      exact hF (s.position q)
    rw [rigid,image_image]
  exact ⟨c,cp,F,the_original_unit_positional_asymptote_yields_an_actual_normalized_tube_parameterization t (imt.symm ▸ dressed)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_original_unit_positional_asymptote_yields_an_actual_normalized_tube_parameterization
#print axioms TwoAxisHelicoid.Paper.every_unmarked_original_weak_helicoid_asymptote_has_a_normalized_material_graph_in_a_genuine_similarity
