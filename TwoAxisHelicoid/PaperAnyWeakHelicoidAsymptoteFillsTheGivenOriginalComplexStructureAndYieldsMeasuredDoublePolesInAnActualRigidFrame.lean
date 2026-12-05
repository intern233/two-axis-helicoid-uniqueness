import TwoAxisHelicoid.PaperAnUnmarkedWeakHelicoidAsymptoteProvidesAProperNormalizedMaterialGraphAndAnExplicitSimilarity
import TwoAxisHelicoid.PaperInducedConformalEnd
import TwoAxisHelicoid.UnmarkedHelicoidGraphDifferential
import TwoAxisHelicoid.PaperGeometricUnitNormalCore
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace unitInterval

/-- On the actual normal-induced complex atlas the weak, positional
asymptote alone supplies an analytic compactification and a measured
exterior height coordinate. The spatial motion used in the normalized
differentials is an actual rigid frame, with no marking of the surface. -/
theorem a_single_weak_helicoid_asymptote_gives_the_prescribed_conformal_filling_and_rigid_frame_end_poles
    (s : PaperSurface) {M : Set E3} (hs : s.image = M) {N : E3 → E3}
    (normal : IsGeometricUnitNormalField M N) {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    {H : Set E3} (hh : IsHelicoid H) (near : DistTendsToZero M H) :
    letI := S
    ∃ (F : HelicoidSpatialFrame) (α : ℝ), 0 < α ∧
      let W := fun q : M => F.homeo (WithLp.ofLp (q:E3))
      ∃ D : GeometricExteriorCoordinate W, D.pitch = α ∧ D.correction 0 = 0 ∧
      ∃ E : GeometricDoublePoleEnd W,
        (let _ := compactifiedEndAtlas E.endChart
         IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧
          ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some : M → OnePoint M)) ∧
        ∀ᶠ z in 𝓝[≠] (0:ℂ), immersionGaussLogDerivative (W ∘ E.endChart.coord.symm) z -
          Complex.I*(α:ℂ)*immersionComplexCoefficient (W ∘ E.endChart.coord.symm) z 2 =
          deriv D.correction z := by
  let _ := S
  let _ := hS.1
  obtain ⟨c,cp,F,graph⟩ := every_unmarked_original_weak_helicoid_asymptote_has_a_normalized_material_graph_in_a_genuine_similarity s hh (hs.symm ▸ near)
  let C := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have emb : IsClosedEmbedding (coordinateToEuclidean ∘ s.position) := C.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j : s.carrier ≃ₜ M := emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  let top := j.symm.trans s.topologicalType
  let X : M → Fin 3 → ℝ := fun x => WithLp.ofLp (x:E3)
  have fj (x : M) : s.position (j.symm x) = X x := by
    have hx : (j (j.symm x):E3)=(x:E3) := congrArg Subtype.val (j.apply_symm_apply x)
    exact congrArg WithLp.ofLp hx
  have clM : IsClosed M := hs ▸ emb.isClosed_range
  have cl : IsClosedEmbedding X := C.toHomeomorph.isClosedEmbedding.comp clM.isClosedEmbedding_subtypeVal
  let _ := punctured_complex_curve_noncompact (0:PeriodTorus s.modelTorus)
  let _ : NoncompactSpace M := ⟨fun h => noncompact_univ (PuncturedPeriodTorus s.modelTorus)
    (by simpa only [image_univ,top.surjective.range_eq] using h.image top.continuous)⟩
  have charts : ∀ e ∈ atlas ℂ M, HarmonicImmersionChart X e := by
    intro e he w hw
    obtain ⟨reg,harm⟩ := paper_induced_atlas_harmonic ⟨s,hs⟩ hS normal.continuous normal.unit e he
    exact ⟨fun k => (harm w hw).1.comp_CLM (ContinuousLinearMap.proj k),(harm w hw).2,(reg w hw).2⟩
  let W := F.homeo ∘ X
  have cw : ∀ e ∈ atlas ℂ M, HarmonicImmersionChart W e :=
    orthogonal_affine_harmonic_charts X charts F.linear.toLinearEquiv F.orthogonal F.offset
  have eq : (coordinateToTube ∘ axisSpatialNormalization (show (1:ℝ) ≠ 0 from one_ne_zero) ![0,0,0] ∘
        ((s.transport F).scale c cp).position) ∘ j.symm =
      coordinateToTube ∘ axisSpatialNormalization cp.ne' ![0,0,0] ∘ W := by
    funext x
    change coordinateToTube (axisSpatialNormalization _ _ (c • F.homeo (s.position (j.symm x)))) =
      coordinateToTube (axisSpatialNormalization _ _ (F.homeo (X x)))
    rw [fj]
    congr 1
    funext k
    fin_cases k <;> simp [axisSpatialNormalization_apply]
  have tube := eq ▸ graph.comp_homeomorph j.symm
  obtain ⟨D,pitch,val,E,filled,measured⟩ := graph_end_at_physical_pitch W (F.homeo.isClosedEmbedding.comp cl) cw cp.ne' tube
  exact ⟨F,c,cp,D,pitch,val,E,filled,measured⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_single_weak_helicoid_asymptote_gives_the_prescribed_conformal_filling_and_rigid_frame_end_poles
