import TwoAxisHelicoid.PaperEveryActualCurvatureSingularityInASecondaryMaterialCenteredZoomAtANonzeroFirstMergerFlatLevelHasAGenuineRegularHorizontalAnalyticLimitGermOnItsUnitAnnulus
import TwoAxisHelicoid.PaperEveryActualFlatGermSpreadsOverEachPreconnectedPartOfItsAffinePlaneWhereTheMovingOriginalSurfacesHaveTrueLocalCurvatureBounds
import TwoAxisHelicoid.PaperAtEveryHorizontalLevelDisjointFromAllActualSecondaryCurvatureSingularitiesOneGenuineMaterialPlanarGermOrHeightExtremumGivesAWholePlaneOfTrueFlatLimitPatches
import TwoAxisHelicoid.PaperPhysicalPlanarDiskFamily
import Mathlib.Analysis.Normed.Module.Connected
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

theorem the_affine_plane_of_a_unit_normal_punctured_at_its_mark_is_preconnected (x n:E3)(un:‖n‖=1):
    IsPreconnected {y:E3|inner ℝ n y=inner ℝ n x ∧ y≠x} := by
  let J:=concentrationPlaneInclusion un
  let f:=fun z:ℂ=>x+J z
  have eq:f '' ({0}ᶜ:Set ℂ)={y:E3|inner ℝ n y=inner ℝ n x ∧ y≠x}:=by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      have jperp:inner ℝ (J z) n=0:=(normalReferencePlane_mem _ _).mp ((normalReferencePlaneCoordinates un z).property)
      constructor
      · change inner ℝ n (x+J z)=inner ℝ n x
        rw [inner_add_right,show inner ℝ n (J z)=0 from (real_inner_comm _ _).trans jperp,add_zero]
      · intro same
        have zero:J z=0:=add_left_cancel (show x+J z=x+0 by simpa only [add_zero] using same)
        have zn:‖z‖=0:=by rw [←(concentrationPlaneProjection_properties un).2.2.2 z,show concentrationPlaneInclusion un z=0 from zero,norm_zero]
        exact hz (norm_eq_zero.mp zn)
    · rintro ⟨level,ne⟩
      have mem:y-x∈normalReferencePlane n:=(normalReferencePlane_mem n _).mpr (by rw [real_inner_comm,inner_sub_right,level,sub_self])
      let v:normalReferencePlane n:=⟨y-x,mem⟩
      let z:ℂ:=(normalReferencePlaneCoordinates un).symm v
      have jz:J z=y-x:=congrArg Subtype.val ((normalReferencePlaneCoordinates un).apply_symm_apply v)
      refine ⟨z,?_,by change x+J z=y;rw [jz];abel⟩
      intro zero
      have zz:z=0:=zero
      exact ne (sub_eq_zero.mp (by rw [←jz,zz,map_zero]))
  rw [←eq]
  exact (isConnected_compl_singleton_of_one_lt_rank (E:=ℂ) (by simp) 0).isPreconnected.image _ (continuous_const.add J.continuous).continuousOn

theorem one_material_flat_germ_propagates_across_any_preconnected_region_of_its_plane_disjoint_from_the_actual_secondary_curvature_concentrations
    (s:PaperSurface)(p:ℕ→s.carrier)(l:Ultrafilter ℕ)(a t:ℕ→ℝ)(ap:∀i,0<a i)(tp:∀i,0<t i)
    {n:E3}(unit:‖n‖=1)(h:ℝ)(P:Set E3)(connected:IsPreconnected P)(level:∀z∈P,inner ℝ n z=h):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let S:=ActualSecondaryCurvatureConcentrations s a t o (l:Filter ℕ)
    (∀y∈P,y∉S) →
    ∀{x:E3},x∈P → HasCenteredOriginalFlatGerm s p b l n h x →
      ∀y∈P,HasCenteredOriginalFlatGerm s p b l n h y := by
  intro o b S free x xh seed
  have bp(i:ℕ):0<b i:=div_pos (ap i) (tp i)
  apply one_true_planar_germ_propagates_through_every_preconnected_portion_of_its_affine_plane_where_the_translated_original_material_has_local_curvature_bounds s p b l bp unit h P connected level _ xh seed
  intro y yh
  obtain ⟨U,op,sub,B,_,bounds⟩:=every_compact_subset_away_from_the_true_curvature_concentrations_of_an_arbitrary_secondary_zoom_has_a_single_open_neighborhood_with_a_uniform_original_material_curvature_bound s a t o l (isCompact_singleton (x:=y)) (fun z hz=>by rw [mem_singleton_iff.mp hz];exact free y yh)
  obtain ⟨R,rp,ballU⟩:=Metric.isOpen_iff.mp op y (sub (mem_singleton y))
  refine ⟨R,rp,B,?_⟩
  filter_upwards [bounds] with i bd
  intro z close
  let Y:=centeredCurvatureDilation s.position (p i) (b i)
  have phys:coordinateToEuclidean (Y z)=(t i)⁻¹ • (a i • coordinateToEuclidean (s.position z)-o i):=by
    dsimp only [Y,centeredCurvatureDilation,b,o]
    rw [map_smul,map_sub,←smul_sub,smul_smul,div_eq_inv_mul]
  have hit:=bd z (ballU (mem_ball.mpr (phys ▸ close)))
  change t i*surfaceCurvatureScale (fun w=>a i • s.position w) z≤B at hit
  rw [centeredCurvatureDilation_curvature s.regular_charts s.minimal (p i) z (bp i)]
  have scale:=positive_surface_dilation_curvature s.regular_charts s.minimal (ap i) 0 z
  simp only [sub_zero] at scale
  rw [scale] at hit
  convert hit using 1
  dsimp only [b];field_simp

/-- These are actual germs of common-index harmonic material disks at every point
of the level except its unique point of curvature concentration. -/
theorem at_every_actual_secondary_curvature_singularity_of_a_first_merger_genuine_horizontal_minimal_limit_germs_fill_its_whole_punctured_affine_plane
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∀x∈S,∀y:E3,inner ℝ n y=inner ℝ n x → y≠x →
      HasCenteredOriginalFlatGerm s p (fun i=>a i/t i) D.l n (inner ℝ n x) y := by
  intro o S ow x xs
  obtain ⟨z,_,_,same,reg,seed⟩:=every_actual_secondary_curvature_singularity_of_a_material_centered_zoom_at_a_nonzero_first_merger_flat_level_has_a_genuine_regular_horizontal_limit_germ_in_its_fixed_unit_annulus D nz wh flat normal p tp tz ow x xs
  obtain ⟨_,_,graph⟩:=the_entire_genuine_curvature_concentration_set_in_every_secondary_zoom_about_a_nonzero_flat_level_of_a_first_merger_is_a_single_proper_closed_lipschitz_graph_over_its_normal_heights
  have inj:=(graph D nz wh flat normal (Eventually.of_forall tp) tz ow).2.2.1
  let P:Set E3:={y:E3|inner ℝ n y=inner ℝ n x ∧ y≠x}
  have no:∀y∈P,y∉S:=by
    intro y yp ys
    exact yp.2 (inj ys xs (by simpa only [real_inner_comm n] using yp.1))
  have zx:z≠x:=fun eq=>reg (eq ▸ xs)
  intro y yh yx
  exact one_material_flat_germ_propagates_across_any_preconnected_region_of_its_plane_disjoint_from_the_actual_secondary_curvature_concentrations s p D.l a t D.marks.positive tp flat.1 (inner ℝ n x) P (the_affine_plane_of_a_unit_normal_punctured_at_its_mark_is_preconnected x n flat.1) (fun _ h=>h.1) no ⟨same,zx⟩ seed y ⟨yh,yx⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_every_actual_secondary_curvature_singularity_of_a_first_merger_genuine_horizontal_minimal_limit_germs_fill_its_whole_punctured_affine_plane
