import TwoAxisHelicoid.PaperOutsideTrueAreaConcentrationTheEntireMaterialTraceOfAnyCurvatureRegularCenteredOriginalZoomGenuinelyEqualsTheSingleSpatialAnalyticDiskGermAtItsMark
import TwoAxisHelicoid.PaperEveryNearbyPointOfAnyPrescribedLevelOfAHarmonicHeightOnAComplexParameterDiskCanBeJoinedToItsMarkedPointByAnExactLevelPathRemainingInAnyPrescribedNeighborhood
import TwoAxisHelicoid.PaperEveryCurvatureRegularPointOfTheEntireGenuineSpatialTraceOfArbitrarilyRecenteredOriginalSurfacesCarriesACenteredTrueAnalyticDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff ENNReal
/-- Exact physical level sets of the entire material trace are locally
path connected off curvature singularities and actual area concentration,
even when the height differential of the marked limit disk vanishes. -/
theorem any_two_sufficiently_nearby_equal_height_points_of_the_true_spatial_trace_are_joined_to_its_mark_by_an_exact_level_path_inside_any_requested_window_around_a_regular_nonconcentration_point
    (s:PaperSurface)(q:ℕ→s.carrier){b:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(bp:∀i,0<b i)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)(x:E3)(n:E3):
    let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
    let Z:=fun i v=>coordinateToEuclidean (Y i v)
    let L:=materialSetTrace l (fun i=>range (Z i))
    let C:=areaConcentrationSet (fun i U=>(ENNReal.ofReal (b i))^2*s.physicalRiemannianArea (Z i ⁻¹' U)) (l:Filter ℕ)
    x∈L → (∃R>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,dist (Z i v) x<R → surfaceCurvatureScale (Y i) v≤B) →
    x∉C → ∀U∈𝓝 x,∀ᶠ y in 𝓝[L] x,inner ℝ n y=inner ℝ n x →
      JoinedIn (L ∩ U ∩ {z:E3|inner ℝ n z=inner ℝ n x}) x y := by
  intro Y Z L C hit reg no U nu
  obtain ⟨Q,eq⟩:=every_curvature_regular_spatial_point_in_the_true_material_trace_of_arbitrary_original_translations_and_dilations_is_the_center_of_a_genuine_analytic_limit_disk s q finer bp x hit reg
  let F:=coordinateToEuclidean ∘ Q.position
  have at0:F 0=x:=eq
  have inside:(0:ℂ)∈ball (0:ℂ) Q.radius:=mem_ball_self Q.positive
  have reg':∃R>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,dist (Z i v) (F 0)<R → surfaceCurvatureScale (Y i) v≤B:=at0 ▸ reg
  have no':F 0∉C:=at0 ▸ no
  have germ:=Q.at_a_curvature_regular_point_outside_actual_area_concentration_the_whole_material_spatial_trace_has_exactly_its_analytic_disk_germ finer bp normal inside reg' no'
  change 𝓝[L] (F 0)=Filter.map F (𝓝 (0:ℂ)) at germ
  rw [at0] at germ
  rw [germ,Filter.eventually_map]
  let V:=ball (0:ℂ) Q.radius ∩ F ⁻¹' U
  have fc:ContinuousOn F (ball 0 Q.radius):=coordinateToEuclidean.continuous.comp_continuousOn Q.analytic.continuousOn
  have vb:V∈𝓝 (0:ℂ):=inter_mem (isOpen_ball.mem_nhds inside) ((fc.continuousAt (isOpen_ball.mem_nhds inside)).preimage_mem_nhds (at0 ▸ nu))
  let H:=fun z:ℂ=>inner ℝ n (F z)
  have harm:HarmonicAt H 0:=(Q.harmonic 0 inside).comp_CLM ((innerSL ℝ n).comp coordinateToEuclidean)
  filter_upwards [every_sufficiently_nearby_point_on_the_exact_level_of_a_harmonic_height_is_joined_to_its_given_mark_inside_any_prescribed_neighborhood H harm vb] with y go
  intro level
  have hF:= (go (show H y=H 0 by change inner ℝ n (F y)=inner ℝ n (F 0);rw [at0];exact level)).map (f:=F) (fc.mono (fun _ hz=>hz.1.1))
  rw [←at0]
  apply hF.mono
  rintro _ ⟨z,⟨⟨iw,iu⟩,same⟩,rfl⟩
  refine ⟨⟨?_,iu⟩,same⟩
  exact materialSetTrace_contains_marked_limit (z:=fun i=>Z i (Q.parameter i z))
    (Eventually.of_forall fun _=>mem_range_self _) (coordinateToEuclidean.continuous.continuousAt.tendsto.comp (Q.values.tendsto_at iw))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_two_sufficiently_nearby_equal_height_points_of_the_true_spatial_trace_are_joined_to_its_mark_by_an_exact_level_path_inside_any_requested_window_around_a_regular_nonconcentration_point
