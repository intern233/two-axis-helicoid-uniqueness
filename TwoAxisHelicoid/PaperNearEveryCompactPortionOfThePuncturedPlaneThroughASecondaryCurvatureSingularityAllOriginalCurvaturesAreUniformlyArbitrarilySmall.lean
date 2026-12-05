import TwoAxisHelicoid.PaperAllCurvaturesOfTheOriginalMaterialThroughARegularPointOnAnyTrueFlatLimitGermTendToZeroInTheTranslatedSecondaryScale
import TwoAxisHelicoid.PaperEachActualSecondaryCurvatureSingularityAtANonzeroFirstMergerFlatLevelCarriesGenuineHorizontalLimitDisksAtEveryPointOfItsPuncturedPlane
import TwoAxisHelicoid.PaperRawUniformNearbyUnorientedNormals
import TwoAxisHelicoid.PaperCompactSurfaceSingleSheetNeighborhoods
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold
theorem every_compact_subset_of_a_true_secondary_singular_plane_away_from_its_singular_point_has_a_neighborhood_with_uniformly_arbitrarily_small_curvature_on_all_original_sheets
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let Y:=fun i=>centeredCurvatureDilation s.position (p i) (a i/t i)
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∀x∈S,∀K:Set E3,IsCompact K →
    (∀y∈K,inner ℝ n y=inner ℝ n x ∧ y≠x) → ∀ε>0,∃U:Set E3,IsOpen U ∧ K⊆U ∧
      ∀ᶠ i in (D.l:Filter ℕ),∀q:s.carrier,coordinateToEuclidean (Y i q)∈U → surfaceCurvatureScale (Y i) q<ε := by
  intro o S Y ow x xs K compact plane ε ep
  let Z:=fun i q=>coordinateToEuclidean (Y i q)
  let H:=fun i (y:E3)=>∀q:s.carrier,Z i q=y → surfaceCurvatureScale (Y i) q<ε
  obtain ⟨_,_,graph⟩:=the_entire_genuine_curvature_concentration_set_in_every_secondary_zoom_about_a_nonzero_flat_level_of_a_first_merger_is_a_single_proper_closed_lipschitz_graph_over_its_normal_heights
  have inj:=(graph D nz wh flat normal (Eventually.of_forall tp) tz ow).2.2.1
  obtain ⟨U,op,sub,ev⟩:=compact_eventual_physical_neighborhood (l:=(D.l:Filter ℕ)) compact H (by
    intro y hy
    obtain ⟨level,ne⟩:=plane y hy
    have free:y∉S:=fun ys=>ne (inj ys xs (by simpa only [real_inner_comm n] using level))
    have germ:=at_every_actual_secondary_curvature_singularity_of_a_first_merger_genuine_horizontal_minimal_limit_germs_fill_its_whole_punctured_affine_plane D nz wh flat normal p tp tz ow x xs y level ne
    obtain ⟨r,rp,bound⟩:=uniform_physical_neighborhood_of_all_selected_points D.finer Z (fun i q=>surfaceCurvatureScale (Y i) q<ε) (x:=y) (by
      intro v cv
      exact (all_original_material_curvatures_at_marks_converging_to_a_regular_point_of_any_genuine_centered_planar_germ_tend_to_zero_in_the_secondary_scale s p v D.l a t D.marks.positive tp free cv flat.1 germ).eventually_lt_const ep)
    refine ⟨r,rp,bound.mono ?_⟩
    intro i good z hz q equal
    exact good q (equal ▸ mem_ball.mp hz))
  exact ⟨U,op,sub,ev.mono (fun i good q inside=>good _ inside q rfl)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_compact_subset_of_a_true_secondary_singular_plane_away_from_its_singular_point_has_a_neighborhood_with_uniformly_arbitrarily_small_curvature_on_all_original_sheets
