import TwoAxisHelicoid.PaperAWeakPositionalHelicoidAsymptoteControlsTheEntireFarCurvatureOfAnUnmarkedOriginalSurface
import TwoAxisHelicoid.PaperSpecifiedAsymptoteGraph
import TwoAxisHelicoid.PaperEndTopology
import TwoAxisHelicoid.PaperStandardPosition
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace unitInterval

theorem positive_scaling_preserves_positional_approach {M H : Set E3}
    (hn : H.Nonempty) (near : DistTendsToZero M H) {c : ℝ} (cp : 0 < c) :
    DistTendsToZero ((fun x => c • x) '' M) ((fun x => c • x) '' H) := by
  intro ε ep
  obtain ⟨R,raw⟩ := near (ε/c) (div_pos ep cp)
  refine ⟨c*R,?_⟩
  rintro _ ⟨x,xm,rfl⟩ far
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos cp] at far
  obtain ⟨y,yh,dy⟩ := (infDist_lt_iff hn).mp (raw x xm ((mul_le_mul_iff_right₀ cp).mp far))
  apply (infDist_lt_iff (hn.image _)).mpr
  refine ⟨c • y,mem_image_of_mem _ yh,?_⟩
  rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos cp,←dist_eq_norm,mul_comm]
  exact (lt_div_iff₀ cp).mp dy

theorem a_weak_unit_helicoid_asymptote_of_an_original_surface_gives_the_same_C1_end
    (s : PaperSurface) (near : DistTendsToZero s.image (helicoidSurface 1)) :
    HasC1GraphEnd s.image (helicoidSurface 1) := by
  let X := coordinateToEuclidean ∘ s.position
  obtain ⟨B,C,cp,bound⟩ := a_positional_unit_helicoid_asymptote_bounds_all_original_end_curvatures_without_any_contained_line s near
  let K := X ⁻¹' closedBall 0 B
  have proper : IsProperMap X := (surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isProperMap
  let _ : LocallyCompactSpace s.carrier := ChartedSpace.locallyCompactSpace ℂ _
  let _ : LocallyConnectedSpace s.carrier := ChartedSpace.locallyConnectedSpace ℂ _
  let _ : SecondCountableTopology s.carrier := s.closedEmbedding.isEmbedding.secondCountableTopology
  have one : HasExactlyOneEnd s.carrier := (exactly_one_end_iff_connected_compact_tails (CompactExhaustion.choice s.carrier)).mpr
    (punctured_handle_connected_tails s.topologicalType)
  apply proposition_4_4_standard s.position s.closedEmbedding s.smooth s.immersion s.minimal one
    (proper.isCompact_preimage (isCompact_closedBall 0 B)) (sq_nonneg C) _ one_ne_zero near
  intro p outside
  have far : B ≤ ‖X p‖ := le_of_lt (lt_of_not_ge (fun hp => outside (mem_closedBall_zero_iff.mpr hp)))
  have h := bound p far
  have k := regular_minimal_chart_gaussian_nonpositive (s.regular_charts p) ((chartAt ℂ p).map_source (mem_chart_source ℂ p)) (s.minimal p)
  rw [abs_of_nonpos k]
  have eq : (surfaceCurvatureScale s.position p)^2 = -chartGaussianCurvature (s.position ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) := Real.sq_sqrt (neg_nonneg.mpr k)
  rw [←eq]
  exact pow_le_pow_left₀ (surfaceCurvatureScale_nonnegative _ _) h 2

/-- For an arbitrary original surface, each weak helicoidal asymptote of
the paper is its actual single-layer normal graph with the stated C¹ decay. -/
theorem every_weak_helicoid_asymptote_of_an_unmarked_original_punctured_torus_is_a_C1_graph_end_over_that_helicoid
    (s : PaperSurface) {H : Set E3} (hh : IsHelicoid H) (near : DistTendsToZero s.image H) :
    HasC1GraphEnd s.image H := by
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
  have graph := a_weak_unit_helicoid_asymptote_of_an_original_surface_gives_the_same_C1_end t (imt.symm ▸ dressed)
  rw [imt,←imageH] at graph
  exact graph_end_of_similarity cp W graph
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_weak_unit_helicoid_asymptote_of_an_original_surface_gives_the_same_C1_end
#print axioms TwoAxisHelicoid.Paper.every_weak_helicoid_asymptote_of_an_unmarked_original_punctured_torus_is_a_C1_graph_end_over_that_helicoid
