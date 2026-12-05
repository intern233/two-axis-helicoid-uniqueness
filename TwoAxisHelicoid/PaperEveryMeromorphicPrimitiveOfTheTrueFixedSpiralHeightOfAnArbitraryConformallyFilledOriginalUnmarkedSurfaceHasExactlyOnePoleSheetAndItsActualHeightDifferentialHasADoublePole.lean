import TwoAxisHelicoid.PaperAboveEveryFixedFloorOneActualPositiveSuperlevelComponentOfAnUnmarkedOriginalSurfaceCapturesAllSufficientlyDistantMaterialOfEveryPositiveHeightConeAboutItsFixedPlaneNormal
import TwoAxisHelicoid.PaperAnyMultiplePhysicalHeightPoleOnAConformallyFilledOriginalEndWithOneConeCapturingSuperlevelComponentHasAProperIndependentHalfPlaneSheetOfUniformlySublinearTrueHeight
import TwoAxisHelicoid.PaperAnyGenuineProperUpperHeightBranchWithUniformlySublinearPhysicalHeightHasAnInjectivePunctureAvoidingTransverseProjectionAndRelativeModulusWithoutAnyMaterialAxis
import TwoAxisHelicoid.PaperEveryUniformlySublinearGenuineUpperHeightPoleBranchSuppliesAllMacroscopicTransverseTransportSeedsFromSmallRelativeConformalPunctureMotionOnEquatorialMarks
import TwoAxisHelicoid.PaperAConformallyFilledUnmarkedOriginalSurfaceHasMacroscopicTransverseTransportWithArbitrarilySmallRelativePunctureMotionThroughEverySufficientlyFarEquatorialMarkOfItsTruePlane
import TwoAxisHelicoid.PaperEveryOriginalUnmarkedSurfaceHasUniformlySmallGaussTiltInAPositivePhysicalEquatorialConeAboutItsFixedSpiralPlaneWithNoAxialOrSymmetryHypotheses
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology unitInterval RealInnerProductSpace Manifold ContDiff

/-- There is exactly one inverse height sheet, on an arbitrary original
unmarked end, whenever the true height has a meromorphic pole. -/
theorem on_every_conformally_filled_unmarked_original_punctured_torus_every_pole_of_the_true_fixed_spiral_height_has_degree_exactly_one
    (s:PaperSurface){M:Set E3}(hs:s.image=M)(j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3}(normal:IsGeometricUnitNormalField M N){S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (E:PuncturedComplexEnd M)(atlas:letI:=S;E.coord∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    {m:E3}(mu:‖m‖=1)(fixed:originalPlaneNormalLimitAtAllScales (coordinateToEuclidean ∘ s.position) (N ∘ coordinateToEuclidean ∘ s.position) m)
    (F:ℂ→ℂ)(mer:MeromorphicAt F 0){n:ℕ}(np:0<n)(ord:meromorphicOrderAt F 0=((-(n:ℤ):ℤ):WithTop ℤ))
    (trueRe:∀ᶠ z in 𝓝[≠] (0:ℂ),(F z).re=inner ℝ (E.coord.symm z:E3) m):n=1:=by
  by_contra bad
  have high:1<n:=by omega
  let X:=coordinateToEuclidean ∘ s.position
  let h:=fun p:M=>inner ℝ (p:E3) m
  have ch:Continuous h:=(continuous_subtype_val:Continuous (Subtype.val:M→E3)).inner continuous_const
  have capture(b:ℝ):∃o:M,b<h o ∧ ∀K:ℝ,∃T>0,∀p:M,T≤h p → ‖(p:E3)‖≤K*h p → p∈connectedComponentIn {v:M|b<h v} o:=by
    obtain ⟨c,hc,every⟩:=above_every_fixed_height_floor_one_original_superlevel_component_of_an_unmarked_surface_contains_all_sufficiently_high_material_in_every_positive_cone_around_the_fixed_spiral_axis s (hs ▸ normal) mu fixed b
    refine ⟨j c,by change b < inner ℝ (j c:E3) m;rw [jp];exact hc,?_⟩
    intro K
    obtain ⟨T,tp,all⟩:=every K
    refine ⟨T,tp,?_⟩
    intro p ph pr
    let q:=j.symm p
    have eq:X q=(p:E3):=(jp _).symm.trans (congrArg Subtype.val (j.apply_symm_apply p))
    let U:={v:s.carrier|b < inner ℝ (X v) m}
    have joined:q∈connectedComponentIn U c:=all q (by change T ≤ inner ℝ (X q) m;rwa [eq]) (by change ‖X q‖≤K*inner ℝ (X q) m;rwa [eq])
    have into:j '' U⊆{v:M|b<h v}:=by rintro _ ⟨v,hv,rfl⟩;change b < inner ℝ (j v:E3) m;rwa [jp]
    have copied:=connectedComponentIn_mono _ into (j.continuous.continuousOn.mapsTo_connectedComponentIn (show c∈U from hc) joined)
    simpa only [q,j.apply_symm_apply] using copied
  obtain ⟨B,J,bp,loc,ij,proper,law,sub⟩:=if_one_positive_component_above_every_floor_captures_the_ends_of_all_cones_then_a_multiple_physical_height_pole_has_a_genuine_proper_halfplane_sheet_of_uniformly_sublinear_height E h ch F mer high ord trueRe (fun p:M=>‖(p:E3)‖) capture
  let P:=concentrationPlaneProjection mu
  have iso(v:E3):‖fixedNormalProjection m v‖=‖P v‖:=(the_oriented_normal_plane_coordinate_preserves_projection_lengths_and_removes_the_axial_component mu v).1.symm
  have tilt:=every_unmarked_original_surface_has_uniformly_small_actual_gauss_line_tilt_in_a_positive_equatorial_cone_about_its_fixed_spiral_plane s hs j jp normal mu fixed (1/2) (by norm_num)
  obtain ⟨D,bd,_,_,_,modulus⟩:=the_transverse_projection_of_a_true_sublinear_upper_halfplane_sheet_is_proper_univalent_and_relatively_equicontinuous_at_its_actual_height_scale s hs j jp normal hS E.coord atlas mu P iso tilt bp J ij proper (fun w hw=>⟨(law w hw).1,(law w hw).2.1,(law w hw).2.2.2⟩) sub
  have move:=every_distant_low_material_mark_of_an_arbitrary_conformally_filled_unmarked_original_surface_moves_by_a_fixed_macroscopic_projected_factor_with_arbitrarily_small_relative_conformal_puncture_motion s hs j jp normal hS E atlas mu fixed
  have transport:=a_true_upper_height_ray_of_uniformly_sublinear_height_supplies_all_macroscopic_transverse_transport_seeds_from_the_relative_puncture_motion_of_equatorial_marks E mu P iso bp J (fun w hw=>(law w hw).2.1) sub move
  exact an_extra_proper_upper_height_branch_is_impossible_under_actual_relative_puncture_transport E h F mer ord trueRe (fun p=>P (p:E3)) J bp bd loc (proper D bd) (fun w hw=>⟨(law w hw).1,(law w hw).2.1,(law w hw).2.2.1⟩) modulus transport
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_every_conformally_filled_unmarked_original_punctured_torus_every_pole_of_the_true_fixed_spiral_height_has_degree_exactly_one
