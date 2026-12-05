import TwoAxisHelicoid.PaperAtEveryGenuineSecondaryCurvaturePointThereAreAnnularOriginalMarksWhoseWholeFixedRadiusConnectedMaterialComponentHasArbitrarilySmallTrueNormalHeight
import TwoAxisHelicoid.PaperOnTheOriginalUltrafilterShrinkingHeightOfOneWholeActualAnnularMaterialComponentSelectsOneRegularHeightMarkWithAUniformNeighborhoodOfVanishingComponentOscillation
import TwoAxisHelicoid.PaperEveryMaterialSequenceWhoseTranslatedSecondaryPositionsConvergeToARegularPointHasATrueCenteredLimitDiskThroughTheSameMarkedSequence
import TwoAxisHelicoid.PaperAUniformRadiusOriginalMaterialComponentOfVanishingTrueHeightForcesEveryCenteredImmersedHarmonicLimitDiskBasedInThatComponentToCarryAnActualFlatGerm
import TwoAxisHelicoid.PaperInEverySecondaryZoomNearANonzeroOriginalFirstMergerFlatLevelTheEntireTrueCurvatureSingularSetIsOneProperClosedBilipschitzGraphOverItsTrueNormalHeights
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- A genuine open planar limit disk, centered away from the unique
singularity of its height, is constructed from actual sheets. -/
theorem every_actual_secondary_curvature_singularity_of_a_material_centered_zoom_at_a_nonzero_first_merger_flat_level_has_a_genuine_regular_horizontal_limit_germ_in_its_fixed_unit_annulus
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∀x∈S,∃y:E3,1/2≤dist y x ∧ dist y x≤3 ∧
      inner ℝ n y=inner ℝ n x ∧ y∉S ∧ HasCenteredOriginalFlatGerm s p (fun i=>a i/t i) D.l n (inner ℝ n x) y := by
  intro o S ow x xs
  let Z:=fun i (q:s.carrier)=>(t i)⁻¹ • (a i • coordinateToEuclidean (s.position q)-o i)
  let b:=fun i=>a i/t i
  let Y:=fun i=>centeredCurvatureDilation s.position (p i) (b i)
  have phys(i:ℕ)(q:s.carrier):coordinateToEuclidean (Y i q)=Z i q:=by
    dsimp only [Y,Z,centeredCurvatureDilation,b,o]
    rw [map_smul,map_sub,←smul_sub,smul_smul,div_eq_inv_mul]
  have tpos:∀ᶠ i in (D.l:Filter ℕ),0<t i:=Eventually.of_forall tp
  have tests:=near_every_true_secondary_curvature_singularity_one_whole_fixed_radius_material_component_in_its_unit_annulus_has_arbitrarily_small_true_height D nz wh flat normal tpos tz ow xs
  obtain ⟨v,y,lo,hi,planar,hit,thin⟩:=arbitrarily_small_height_on_whole_fixed_radius_material_components_of_a_uniform_annulus_selects_one_marked_limit_of_the_exact_prescribed_height core D.l D.finer Z x n (r:=1/16) (by norm_num) tests
  rw [inner_sub_left,sub_eq_zero] at planar
  have h:inner ℝ n y=inner ℝ n x:=by simpa only [real_inner_comm n] using planar
  obtain ⟨_,_,graph⟩:=the_entire_genuine_curvature_concentration_set_in_every_secondary_zoom_about_a_nonzero_flat_level_of_a_first_merger_is_a_single_proper_closed_lipschitz_graph_over_its_normal_heights
  have inj:= (graph D nz wh flat normal tpos tz ow).2.2.1
  have regular:y∉S:=by
    intro ys
    have eq:y=x:=inj ys xs planar
    rw [eq,dist_self] at lo
    norm_num at lo
  have arrive:Tendsto (fun i=>coordinateToEuclidean (Y i (v i))) (D.l:Filter ℕ) (𝓝 y):=by simpa only [phys] using hit
  obtain ⟨Q,at0,raw⟩:=at_any_point_outside_the_true_secondary_curvature_set_every_convergent_marked_sequence_yields_a_centered_original_analytic_limit_disk_with_the_same_centers s p v D.l a t D.marks.positive tp regular arrive
  refine ⟨y,lo,hi,h,regular,at0 ▸ ?_⟩
  apply vanishing_height_on_a_fixed_radius_original_material_component_through_the_centers_of_a_genuine_limit_disk_gives_a_flat_germ_at_the_exact_limit_point Q (fun i=>div_pos (D.marks.positive i) (tp i)) raw n x (r:=1/16) (by norm_num)
  have eqZ(i:ℕ):(fun z=>coordinateToEuclidean (Y i z))=Z i:=funext (phys i)
  change ∀ε>0,∀ᶠ i in (D.l:Filter ℕ),∀q∈connectedComponentIn ((fun z=>coordinateToEuclidean (Y i z)) ⁻¹' ball (coordinateToEuclidean (Y i (v i))) (1/16)) (v i),|inner ℝ (coordinateToEuclidean (Y i q)-x) n|<ε
  simpa only [eqZ,phys] using thin
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_actual_secondary_curvature_singularity_of_a_material_centered_zoom_at_a_nonzero_first_merger_flat_level_has_a_genuine_regular_horizontal_limit_germ_in_its_fixed_unit_annulus
