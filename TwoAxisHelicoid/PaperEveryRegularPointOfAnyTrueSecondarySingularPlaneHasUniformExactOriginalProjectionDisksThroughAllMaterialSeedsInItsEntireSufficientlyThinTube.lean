import TwoAxisHelicoid.PaperOneLocalPatchOfGenuineFlatGermsSufficesForUniformProjectionWindowsThroughEveryLowMaterialSeedInHalfOfTheGuardedBall
import TwoAxisHelicoid.PaperEveryCompactStarShapedPatchOfLocalLowSeedWindowsCarriesOneActualShallowMaterialSectionBasedAtItsPrescribedPhysicalCenterWithNoConditionOutsideThatPatch
import TwoAxisHelicoid.PaperEveryGenuinePlanarGermOnAnIntermediateFirstMergerZoomLiesAtTheExactHeightOfATrueCurvatureSingularityWithoutAnyPriorRestrictionOnTheNormalOfTheGerm
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff unitInterval

/-- A single punctured singular plane gives uniformly sized projection
disks through all original seeds near each point of that plane. -/
theorem at_each_punctured_point_of_each_genuine_secondary_singular_plane_all_original_material_seeds_in_one_low_window_have_uniform_exact_projected_disks_for_every_smaller_height_tolerance
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let Z:=fun i q=>coordinateToEuclidean (centeredCurvatureDilation s.position (p i) (b i) q)
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let H:=fun y:E3=>inner ℝ n y
    let P:=concentrationPlaneProjection flat.1
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∀z∈S,∀y:E3,H y=H z → y≠z →
    ∃r>0,∃d>0,∀ε>0,∃η>0,∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,dist (Z i u) y<r →
      |H (Z i u)-H z|<η → ∃g:ℂ→s.carrier,
        ContinuousOn g (ball (P (Z i u)) d) ∧ g (P (Z i u))=u ∧
          ∀v∈ball (P (Z i u)) d,P (Z i (g v))=v ∧ |H (Z i (g v))-H z|<ε := by
  intro o b Z S H P here z zs y yh yn
  have bp(i:ℕ):0<b i:=div_pos (D.marks.positive i) (tp i)
  have germs:=at_every_actual_secondary_curvature_singularity_of_a_first_merger_genuine_horizontal_minimal_limit_germs_fill_its_whole_punctured_affine_plane D nz wh flat normal p tp tz here z zs
  let Y:=fun i=>centeredCurvatureDilation s.position (p i) (b i)
  obtain ⟨_,_,graph⟩:=the_entire_genuine_curvature_concentration_set_in_every_secondary_zoom_about_a_nonzero_flat_level_of_a_first_merger_is_a_single_proper_closed_lipschitz_graph_over_its_normal_heights
  have free:y∉S:=fun ss=>yn ((graph D nz wh flat normal (Eventually.of_forall tp) tz here).2.2.1 ss zs (by simpa only [H,real_inner_comm n] using yh))
  obtain ⟨A,op,sub,B,_,bounds⟩:=every_compact_subset_away_from_the_true_curvature_concentrations_of_an_arbitrary_secondary_zoom_has_a_single_open_neighborhood_with_a_uniform_original_material_curvature_bound s a t o D.l (isCompact_singleton (x:=y)) (fun u hu=>by rw [mem_singleton_iff.mp hu];exact free)
  obtain ⟨R,rp,ballA⟩:=Metric.isOpen_iff.mp op y (sub (mem_singleton y))
  let r:=min R (dist z y)
  have distpos:=dist_pos.mpr yn.symm
  have rpos:0<r:=lt_min rp distpos
  have planes:∀v∈closedBall y (r/2),H v=H z→HasCenteredOriginalFlatGerm s p b D.l n (H z) v:=by
    intro v inside level
    apply germs v level
    rintro rfl
    exact ((mem_closedBall.mp inside).trans_lt ((half_lt_self rpos).trans_le (min_le_right _ _))).false
  have cap:∀ᶠ i in (D.l:Filter ℕ),∀u:s.carrier,dist (Z i u) y<r→surfaceCurvatureScale (Y i) u≤B:=by
    filter_upwards [bounds] with i bd
    intro u close
    have phys:Z i u=(t i)⁻¹ • (a i • coordinateToEuclidean (s.position u)-o i):=by
      dsimp only [Z,centeredCurvatureDilation,b,o]
      rw [map_smul,map_sub,←smul_sub,smul_smul,div_eq_inv_mul]
    have hit:=bd u (ballA (mem_ball.mpr (phys ▸ close.trans_le (min_le_left _ _))))
    change t i*surfaceCurvatureScale (fun v=>a i • s.position v) u≤B at hit
    rw [centeredCurvatureDilation_curvature s.regular_charts s.minimal (p i) u (bp i)]
    have scale:=positive_surface_dilation_curvature s.regular_charts s.minimal (D.marks.positive i) 0 u
    simp only [sub_zero] at scale
    rw [scale] at hit
    convert hit using 1
    dsimp only [b];field_simp
  exact ⟨r/2,half_pos rpos,a_local_flat_patch_alone_supplies_uniform_projected_original_seed_disks_at_every_smaller_height_tolerance s p b D.l D.finer bp flat.1 (H z) y rpos B planes cap⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_each_punctured_point_of_each_genuine_secondary_singular_plane_all_original_material_seeds_in_one_low_window_have_uniform_exact_projected_disks_for_every_smaller_height_tolerance
