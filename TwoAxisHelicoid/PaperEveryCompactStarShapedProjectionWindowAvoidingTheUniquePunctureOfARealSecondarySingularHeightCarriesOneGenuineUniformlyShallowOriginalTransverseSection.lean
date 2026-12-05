import TwoAxisHelicoid.PaperOneLocalPatchOfGenuineFlatGermsSufficesForUniformProjectionWindowsThroughEveryLowMaterialSeedInHalfOfTheGuardedBall
import TwoAxisHelicoid.PaperEveryCompactStarShapedPatchOfLocalLowSeedWindowsCarriesOneActualShallowMaterialSectionBasedAtItsPrescribedPhysicalCenterWithNoConditionOutsideThatPatch
import TwoAxisHelicoid.PaperEveryGenuinePlanarGermOnAnIntermediateFirstMergerZoomLiesAtTheExactHeightOfATrueCurvatureSingularityWithoutAnyPriorRestrictionOnTheNormalOfTheGerm
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff unitInterval

/-- Uniformly low actual material sections cover every compact star-shaped
piece of a singular level whose projection avoids its unique puncture. The
center of the tested region can be any ordinary physical point of that level. -/
theorem every_compact_star_shaped_piece_of_a_true_secondary_singular_level_avoiding_its_puncture_has_an_actual_transverse_material_section_with_arbitrarily_small_height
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
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∀z∈S,∀(W:Set ℂ),IsCompact W → P z∉W →
    ∀(x:E3),H x=H z → P x∈W → (∀v∈W,∀u:unitInterval,P x+(u:ℝ) • (v-P x)∈W) →
    ∀ε>0,∀ᶠ i in (D.l:Filter ℕ),∃F:C(W,s.carrier),∀v:W,
      P (Z i (F v))=v.val ∧ |H (Z i (F v))-H z|<ε ∧ F v∈OriginalProjectionChartRegion (P ∘ Z i) := by
  intro o b Z S H P here z zs W wc avoid x xh xc star
  let _:T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  have bp(i:ℕ):0<b i:=div_pos (D.marks.positive i) (tp i)
  have germs:=at_every_actual_secondary_curvature_singularity_of_a_first_merger_genuine_horizontal_minimal_limit_germs_fill_its_whole_punctured_affine_plane D nz wh flat normal p tp tz here z zs
  obtain ⟨q,qlim⟩:=any_genuine_flat_germ_of_the_translated_original_sequence_has_a_marked_physical_sequence_converging_to_its_exact_spatial_point (germs x xh (fun eq=>avoid (eq ▸ xc)))
  let Y:=fun i=>centeredCurvatureDilation s.position (p i) (b i)
  have emb(i:ℕ):IsEmbedding (Z i):=surfaceCartesianEquiv.symm.toHomeomorph.isEmbedding.comp (centeredCurvatureDilation_closedEmbedding s.closedEmbedding (p i) (bp i)).isEmbedding
  apply every_compact_star_shaped_patch_of_local_low_seed_windows_carries_one_continuous_original_material_section (D.l:Filter ℕ) Z emb flat.1 (H z) q x xh qlim W wc xc star
  intro y yh yc
  obtain ⟨_,_,graph⟩:=the_entire_genuine_curvature_concentration_set_in_every_secondary_zoom_about_a_nonzero_flat_level_of_a_first_merger_is_a_single_proper_closed_lipschitz_graph_over_its_normal_heights
  have yn:y≠z:=fun eq=>avoid (eq ▸ yc)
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
#print axioms TwoAxisHelicoid.Paper.every_compact_star_shaped_piece_of_a_true_secondary_singular_level_avoiding_its_puncture_has_an_actual_transverse_material_section_with_arbitrarily_small_height
