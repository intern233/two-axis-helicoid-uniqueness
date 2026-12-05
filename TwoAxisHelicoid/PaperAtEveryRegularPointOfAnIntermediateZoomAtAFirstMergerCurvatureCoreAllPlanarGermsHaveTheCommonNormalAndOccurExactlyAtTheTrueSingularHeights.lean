import TwoAxisHelicoid.PaperWhenAllSingularHeightsCarryTheirPuncturedHorizontalPlaneEveryFlatGermAtEveryRegularPointOfAnArbitraryTranslatedOriginalLimitHasTheSameUnorientedNormal
import TwoAxisHelicoid.PaperEveryActualPlanarGermOrLocalHeightExtremumInAnIntermediateZoomAtARemoteConcentratingOriginalCoreForcesATrueCurvatureSingularityOnItsOwnEntireHorizontalLevel
import TwoAxisHelicoid.PaperEachActualSecondaryCurvatureSingularityAtANonzeroFirstMergerFlatLevelCarriesGenuineHorizontalLimitDisksAtEveryPointOfItsPuncturedPlane

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff

theorem an_actual_planar_germ_is_also_flat_for_the_opposite_unit_normal
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{m x:E3}
    (germ:HasCenteredOriginalFlatGerm s q b l m (inner ℝ m x) x):
    HasCenteredOriginalFlatGerm s q b l (-m) (inner ℝ (-m) x) x := by
  obtain ⟨Q,u,hu,atx,g⟩:=germ
  refine ⟨Q,u,hu,atx,?_⟩
  exact g.mono fun z hz=>by simp only [inner_neg_left,hz]

/-- Actual flat material germs of the translated dilation are completely
determined at its regular points by the secondary singular heights.
Every such germ has the normal of the parent central plane. -/
theorem all_flat_germs_at_regular_points_of_an_intermediate_first_merger_zoom_are_horizontal_and_occur_exactly_at_its_actual_singular_heights
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (q:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (q i))
    let b:=fun i=>a i/t i
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let H:=fun x:E3=>inner ℝ n x
    Tendsto o (D.l:Filter ℕ) (𝓝 w) →
    Tendsto (fun i=>t i*surfaceCurvatureScale (fun z=>a i • s.position z) (q i)) (D.l:Filter ℕ) atTop →
    ∀x∉S,
      (∀m:E3,‖m‖=1→HasCenteredOriginalFlatGerm s q b D.l m (inner ℝ m x) x→
        (n=m ∨ n= -m) ∧ H x∈H '' S) ∧
      (H x∈H '' S→HasCenteredOriginalFlatGerm s q b D.l n (H x) x) := by
  intro o b S H ow high
  obtain ⟨_,_,graph⟩:=the_entire_genuine_curvature_concentration_set_in_every_secondary_zoom_about_a_nonzero_flat_level_of_a_first_merger_is_a_single_proper_closed_lipschitz_graph_over_its_normal_heights
  have G:=graph D nz wh flat normal (Eventually.of_forall tp) tz ow
  have eqH:(fun z:E3=>inner ℝ z n)=H:=funext fun z=>real_inner_comm _ _
  have hc:IsClosed (H '' S):=eqH ▸ G.2.2.2.2.2
  have inj:InjOn H S:=eqH ▸ G.2.2.1
  have punct:=at_every_actual_secondary_curvature_singularity_of_a_first_merger_genuine_horizontal_minimal_limit_germs_fill_its_whole_punctured_affine_plane D nz wh flat normal q tp tz ow
  have origin:(0:E3)∈S:=by
    intro ε ep B
    filter_upwards [high.eventually_gt_atTop B] with i large
    exact ⟨q i,by simp only [o,sub_self,smul_zero,dist_self];exact ep,large⟩
  have bp(i:ℕ):0<b i:=div_pos (D.marks.positive i) (tp i)
  let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
  have reg(y:E3)(free:y∉S):∃R>0,∃B:ℝ,∀ᶠ i in (D.l:Filter ℕ),∀p:s.carrier,
      dist (coordinateToEuclidean (Y i p)) y<R→surfaceCurvatureScale (Y i) p≤B:=by
    obtain ⟨U,op,sub,B,_,cap⟩:=every_compact_subset_away_from_the_true_curvature_concentrations_of_an_arbitrary_secondary_zoom_has_a_single_open_neighborhood_with_a_uniform_original_material_curvature_bound s a t o D.l (isCompact_singleton (x:=y)) (fun z hz=>by rw [mem_singleton_iff.mp hz];exact free)
    obtain ⟨R,rp,inside⟩:=Metric.isOpen_iff.mp op y (sub (mem_singleton y))
    refine ⟨R,rp,B,?_⟩
    filter_upwards [cap] with i cap
    intro p close
    have phys:coordinateToEuclidean (Y i p)=(t i)⁻¹ • (a i • coordinateToEuclidean (s.position p)-o i):=by
      dsimp only [Y,centeredCurvatureDilation,b,o]
      rw [map_smul,map_sub,←smul_sub,smul_smul,div_eq_inv_mul]
    have bd:=cap p (inside (mem_ball.mpr (phys ▸ close)))
    change t i*surfaceCurvatureScale (fun z=>a i • s.position z) p≤B at bd
    rw [centeredCurvatureDilation_curvature s.regular_charts s.minimal (q i) p (bp i)]
    have ks:=positive_surface_dilation_curvature s.regular_charts s.minimal (D.marks.positive i) 0 p
    simp only [sub_zero] at ks
    rw [ks] at bd
    convert bd using 1
    dsimp only [b];field_simp
  intro x regular
  constructor
  · intro m mu g
    have orientation:=each_planar_germ_at_a_regular_point_has_the_common_unoriented_normal_when_every_singular_height_carries_its_actual_punctured_plane s q b D.l bp flat.1 S ⟨0,origin⟩ hc inj reg (fun o os y ne level=>punct o os y level ne) regular mu g
    refine ⟨orientation,?_⟩
    have horizontal:HasCenteredOriginalFlatGerm s q b D.l n (H x) x:=by
      rcases orientation with eq|eq
      · rw [show H x=inner ℝ n x from rfl,eq];exact g
      · rw [show H x=inner ℝ n x from rfl,eq]
        exact an_actual_planar_germ_is_also_flat_for_the_opposite_unit_normal g
    exact every_flat_germ_at_an_intermediate_zoom_of_a_true_off_origin_core_forces_some_secondary_curvature_concentration_at_its_exact_height s D.l D.finer a t D.marks.positive tp (D.marks.shrinks.mono_left D.finer) tz q nz ow high flat.1 rfl horizontal
  · rintro ⟨z,zs,eq⟩
    rw [←eq]
    exact punct z zs x eq.symm (fun same=>regular (same ▸ zs))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_flat_germs_at_regular_points_of_an_intermediate_first_merger_zoom_are_horizontal_and_occur_exactly_at_its_actual_singular_heights
