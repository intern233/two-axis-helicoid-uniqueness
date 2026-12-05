import TwoAxisHelicoid.PaperUncountablyManyConnectedParallelSectionsOnTheUnmarkedOriginalSurfaceGiveThePrescribedComplexPunctureAndEveryHighConnectedFamilyDeterminesTheMeasuredHeightPole
import TwoAxisHelicoid.PaperARealOriginalMaterialCurvatureBoundOnOneSignedNormalLatitudeControlsThePhysicalGaussianCurvatureOfTheSameLatitudeInEveryCompatiblePunctureChart
import TwoAxisHelicoid.PaperOnEveryOriginalSurfaceTheLiteralPrescribedGenusOneFillingAndProperlyRotatedEndFormsAreEquivalentToPositionalHelicoidExistence
import TwoAxisHelicoid.PaperPurelyGeometricCriterionForTheFullProperlyRotatedWeierstrassConclusionOnAnUnmarkedFilledEnd

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- Material cross-sections and curvature on one actual normal latitude suffice
for the prescribed filling, the two measured rotated paper forms with their
common principal part, and the positional helicoid of the original image. -/
theorem arbitrarily_high_uncountable_sets_of_connected_original_sections_and_bounded_material_curvature_on_one_signed_latitude_give_the_literal_genus_one_filling_rotated_forms_and_helicoid
    (s : PaperSurface) {M : Set E3} (hs : s.image = M) {N : E3 → E3}
    (normal : IsGeometricUnitNormalField M N) {S : ChartedSpace ℂ M}
    (hS : IsComplexStructureOf M N S) (n : E3) (unit : ‖n‖ = 1)
    (many : ∀ k : ℝ, ¬ {c : ℝ | k < c ∧ IsPreconnected {p : M | inner ℝ (p:E3) n = c}}.Countable)
    {ν b C : ℝ} (lat : ν ∈ Ioo (-1:ℝ) 1)
    (bound : ∀ p : s.carrier, b < ‖coordinateToEuclidean (s.position p)‖ →
      inner ℝ (N (coordinateToEuclidean (s.position p))) n = ν → surfaceCurvatureScale s.position p ≤ C) :
    PrescribedGenusOneFillingWithRotatedPaperForms s M N S ∧
      ∃ H : Set E3, IsHelicoid H ∧ DistTendsToZero M H := by
  let _ := S
  let _ := hS.1
  have raw : IsEmbeddedMinimalPuncturedTorus M := ⟨s,hs⟩
  obtain ⟨E,hol⟩ := uncountably_many_connected_whole_parallel_physical_sections_force_a_true_puncture_in_the_given_original_complex_structure
    s hs normal hS n unit (fun cnt => many 0 (cnt.mono (fun _ hx => hx.2)))
  obtain ⟨R,det,align⟩ := paper_proper_rotation_with_prescribed_physical_height_axis n unit
  obtain ⟨rawP,np,T,hT,D,hd,phys⟩ := a_proper_rotation_transports_the_prescribed_normal_and_original_filled_chart_exactly raw normal hS R det E hol
  let _ := T
  let _ := hT.1
  obtain ⟨B,count,t,force⟩ := one_connected_high_section_and_one_bounded_normal_latitude_give_all_actual_end_weierstrass_poles rawP np hT D hd
  obtain ⟨c,high,generic,connected⟩ := cofinal_uncountable_families_of_connected_original_sections_supply_a_connected_generic_high_level_in_any_frame_aligning_their_normal R align many count t
  let X := fun p : M => WithLp.ofLp (p:E3)
  let V := fun z => WithLp.ofLp (R (E.coord.symm z:E3))
  let Z := (fun p : R '' M => WithLp.ofLp (p:E3)) ∘ D.coord.symm
  have zv : Z=V := funext fun z => congrArg WithLp.ofLp (phys z)
  have curv := an_original_curvature_bound_on_a_single_material_normal_latitude_bounds_the_chart_gaussian_curvature_on_that_exact_latitude s hs normal hS n bound E hol
  have poles := force c high generic connected ν lat ⟨C ^ 2,sq_nonneg _,curv.mono (fun z bounded level => by
    have level' : inner ℝ (N (E.coord.symm z:E3)) n = ν := by
      change (R (N (R.symm (D.coord.symm z:E3)))) 2 = ν at level
      rw [phys,R.symm_apply_apply] at level
      rw [←align,←R.inner_map_map,R.apply_symm_apply,inner_e3]
      exact level
    change |chartGaussianCurvature Z z| ≤ C ^ 2
    rw [zv]
    have same : chartGaussianCurvature V z = chartGaussianCurvature (X ∘ E.coord.symm) z := by
      change chartGaussianCurvature (fun w => (paperRotationCoordinates R) ((X ∘ E.coord.symm) w)) z = _
      simpa only [zero_add] using chartGaussianCurvature_orthogonal_affine (X:=X ∘ E.coord.symm) (z:=z) (paperRotationCoordinates R) (paperRotationCoordinates_inner R) 0
    rw [same]
    exact bounded level')⟩ D hd
  obtain ⟨hm,ho,_,wm,wo,_⟩ := poles
  have target : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∈ D.coord.target := by
    rw [D.target_eq]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ D.radius_pos)) self_mem_nhdsWithin
  have he : paperChartHeight (fun y => R (N (R.symm y))) D.coord =ᶠ[𝓝[≠] (0:ℂ)] fun z => immersionComplexCoefficient Z z 2 :=
    target.mono fun z hz => (paper_chart_coefficients_actual rawP hT np.continuous np.unit D.coord hd z hz).1.self_of_nhds
  have we : paperChartOmega (fun y => R (N (R.symm y))) D.coord =ᶠ[𝓝[≠] (0:ℂ)] immersionGaussLogDerivative Z :=
    target.mono fun z hz => (paper_chart_coefficients_actual rawP hT np.continuous np.unit D.coord hd z hz).2.2
  let F : HelicoidSpatialFrame := ⟨paperRotationCoordinates R,paperRotationCoordinates_inner R,0⟩
  have law : (F.homeo ∘ X) ∘ E.coord.symm = Z := by
    rw [zv]
    funext z
    exact zero_add _
  have A : GeometricDoublePoleEnd (F.homeo ∘ X) :=
    ⟨E,hol,law.symm ▸ hm.congr he,law.symm ▸ ((meromorphicOrderAt_congr he).symm.trans ho),
      law.symm ▸ wm.congr we,law.symm ▸ ((meromorphicOrderAt_congr we).symm.trans wo)⟩
  have harmonic : ∀ e ∈ atlas ℂ M, HarmonicImmersionChart X e := by
    intro e he z hz
    obtain ⟨reg,h⟩ := paper_induced_atlas_harmonic raw hS normal.continuous normal.unit e he
    exact ⟨fun i => (h z hz).1.comp_CLM (ContinuousLinearMap.proj i),(h z hz).2,(reg z hz).2⟩
  obtain ⟨model⟩ := compactDoublePoles_of_geometricEnd harmonic F A
  have emb := surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  let j := emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hs)
  obtain ⟨actual⟩ := compact_double_pole_reparametrize j (fun _ => rfl) model
  obtain ⟨B,_,_,_⟩ := s.compactDoublePoles_parts23 actual
  have asym : ∃ H : Set E3, IsHelicoid H ∧ DistTendsToZero M H :=
    hs ▸ paper_construction_2_9_part_4_of_parts_2_3 s B
  exact ⟨(on_each_original_surface_positional_helicoid_existence_iff_the_prescribed_genus_one_filling_and_rotated_paper_forms s hs normal hS).mp asym,asym⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.arbitrarily_high_uncountable_sets_of_connected_original_sections_and_bounded_material_curvature_on_one_signed_latitude_give_the_literal_genus_one_filling_rotated_forms_and_helicoid
