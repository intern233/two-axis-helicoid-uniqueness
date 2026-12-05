import TwoAxisHelicoid.PaperTheLocalOriginalCurvatureRegularityOfEveryPointOfAMaterialCenteredSecondaryZoomIsEquivalentToItsExclusionFromTheTrueSecondaryConcentrationSet
import TwoAxisHelicoid.PaperEveryConnectedExactHeightContinuumOfTheTrueSecondaryMaterialTraceWhichAvoidsBothCurvatureSingularitiesAndAreaConcentrationJoinsAllItsMarksByTrueEqualHeightPathsFollowingOneAnalyticLeaf
import TwoAxisHelicoid.PaperTheWholeHorizontalPlaneOfEachGenuineSecondaryCurvatureSingularityIncludingItsPunctureBelongsToTheTrueAreaConcentrationSetForTheActualMovingOriginalRiemannianMeasures
import TwoAxisHelicoid.PaperTheSameOriginalClippedHeightComponentsThroughAnyRemoteSecondaryMaterialSequenceHaveACompactConnectedTraceJoiningItsMarkedPointToTheWindowFrontierAtItsExactLimitingAffineHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff ENNReal unitInterval
/-- A true nonplanar hot mark has only three possibilities. At its exact
height a genuine curvature singularity must be the hot mark itself. If no
such singularity exists but true area concentrates on that level, a real
nonflat disk on that level has infinite actual normal multiplicity.
Otherwise the hot mark's own exact analytic-leaf level reaches every sphere. -/
theorem each_nonplanar_hot_mark_of_a_true_concentrating_secondary_first_merger_zoom_is_itself_singular_or_has_a_nonflat_infinite_sheet_disk_at_its_exact_height_or_reaches_every_sphere_on_its_own_regular_horizontal_leaf_level
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p v:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let Y:=fun i=>centeredCurvatureDilation s.position (p i) (b i)
    let Z:=fun i u=>coordinateToEuclidean (Y i u)
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let L:=materialSetTrace D.l (fun i=>range (Z i))
    let C:=areaConcentrationSet (fun i U=>(ENNReal.ofReal (b i))^2*s.physicalRiemannianArea (Z i ⁻¹' U)) (D.l:Filter ℕ)
    let H:=fun u:E3=>inner ℝ n u
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → Tendsto (fun i=>t i*surfaceCurvatureScale (fun q=>a i • s.position q) (p i)) (D.l:Filter ℕ) atTop →
    ∀{z:E3},Tendsto (fun i=>Z i (v i)) (D.l:Filter ℕ) (𝓝 z) →
    (z∈S ∨ ∀m:E3,‖m‖=1 → ∀h:ℝ,¬HasCenteredOriginalFlatGerm s p b D.l m h z) →
    z∈S ∨
      (∃u∈L, u∈C\S ∧ H u=H z ∧ (∀m:E3,‖m‖=1 → ∀h:ℝ,¬HasCenteredOriginalFlatGerm s p b D.l m h u) ∧
        ∃Q:CenteredOriginalLimitDisk s p b D.l,coordinateToEuclidean (Q.position 0)=u ∧
          UnboundedHeightMultiplicity (D.l:Filter ℕ) (fun i h=>u+h • euclideanUnitChartNormal Q.position 0∈range (Z i))) ∨
      ((∀u:E3,H u=H z → u∉S ∧ u∉C) ∧ ∀R>0,∀η>0,∃u:E3,dist u z=R ∧ ∃γ:Path z u,
        (∀j:I,γ j∈L ∧ H (γ j)=H z ∧ dist (γ j) z<R+η) ∧
        ∀j:I,∃Q:CenteredOriginalLimitDisk s p b D.l,coordinateToEuclidean (Q.position 0)=γ j ∧
          Filter.map γ (𝓝 j) ≤ Filter.map (coordinateToEuclidean ∘ Q.position) (𝓝 (0:ℂ))) := by
  classical
  intro o b Y Z S L C H here blow z zoom hot
  rcases hot with marked|nonflat
  · exact Or.inl marked
  by_cases sh:∃u∈S,H u=H z
  · obtain ⟨u,us,level⟩:=sh
    by_cases eq:z=u
    · exact Or.inl (eq ▸ us)
    · have plane:=at_every_actual_secondary_curvature_singularity_of_a_first_merger_genuine_horizontal_minimal_limit_germs_fill_its_whole_punctured_affine_plane D nz wh flat normal p tp tz here u us z level.symm eq
      exact False.elim (nonflat n flat.1 (H u) plane)
  have noS(u:E3)(h:H u=H z):u∉S:=fun s'=>sh ⟨u,s',h⟩
  have bp(i:ℕ):0<b i:=div_pos (D.marks.positive i) (tp i)
  let Reg:={u:E3|∃R>0,∃B:ℝ,∀ᶠ i in (D.l:Filter ℕ),∀v:s.carrier,dist (Z i v) u<R → surfaceCurvatureScale (Y i) v≤B}
  have reg(u:E3):u∉S→u∈Reg:=(a_point_of_a_genuine_material_centered_secondary_zoom_has_a_true_uniform_original_curvature_window_iff_it_is_outside_its_secondary_curvature_concentration_set s p D.marks.positive tp D.l u).mpr
  by_cases cm:∃u∈C,H u=H z
  · obtain ⟨u,cm,lev⟩:=cm
    have free:=noS u lev
    have uL:u∈L:=by
      intro U un
      have pos:=(cm U un).eventually (Ioi_mem_nhds (by simp:(0:ℝ≥0∞)<⊤))
      filter_upwards [pos] with i big
      by_contra empty
      have miss:Z i ⁻¹' U=∅:=eq_empty_iff_forall_notMem.mpr (fun v yes=>empty ⟨Z i v,mem_range_self v,yes⟩)
      change 0<(ENNReal.ofReal (b i))^2*s.physicalRiemannianArea (Z i ⁻¹' U) at big
      rw [miss,measure_empty,mul_zero] at big
      exact lt_irrefl _ big
    have forbid(m:E3)(mu:‖m‖=1)(h:ℝ)(g:HasCenteredOriginalFlatGerm s p b D.l m h u):False:=by
      obtain ⟨Q,j,ji,eq,pin⟩:=g
      have h':inner ℝ m u=h:=eq ▸ pin.self_of_nhds
      have gm:HasCenteredOriginalFlatGerm s p b D.l m (inner ℝ m u) u:=⟨Q,j,ji,eq,h' ▸ pin⟩
      obtain ⟨f,fs,same⟩:=every_genuine_planar_germ_of_any_orientation_at_an_intermediate_first_merger_zoom_has_a_true_curvature_singularity_at_its_exact_primary_normal_height D nz wh flat normal p tp tz here blow mu gm
      exact sh ⟨f,fs,same.trans lev⟩
    obtain ⟨Q,center⟩:=every_curvature_regular_spatial_point_in_the_true_material_trace_of_arbitrary_original_translations_and_dilations_is_the_center_of_a_genuine_analytic_limit_disk s p D.finer bp u uL (reg u free)
    let F:=coordinateToEuclidean ∘ Q.position
    have q0:F 0=u:=center
    have infinite:= (Q.actual_area_concentration_iff_unbounded_original_normal_fiber_at_any_curvature_regular_patch_point D.finer bp normal (mem_ball_self Q.positive) (show F 0∈Reg from q0 ▸ reg u free)).mp (show F 0∈C from q0 ▸ cm)
    exact Or.inr (Or.inl ⟨u,uL,⟨cm,free⟩,lev,forbid,Q,center,by simpa only [center] using infinite⟩)
  have noC(u:E3)(h:H u=H z):u∉C:=fun cm'=>cm ⟨u,cm',h⟩
  refine Or.inr (Or.inr ⟨fun u h=>⟨noS u h,noC u h⟩,?_⟩)
  intro R rp η ep
  let K:=closedBall z R
  let W:=materialSetTrace D.l (fun i=>(Z i) '' (connectedComponentIn ({u:s.carrier|H (Z i u)=H (Z i (v i))}∩(Z i) ⁻¹' K) (v i)))
  obtain ⟨_,conn,has,⟨y,ym,edge⟩,subset⟩:=the_same_exact_original_height_components_through_any_remote_secondary_material_sequence_have_a_compact_connected_trace_reaching_the_frontier_at_the_limiting_height s D.marks.positive tp (D.marks.shrinks.mono_left D.finer) tz nz here zoom (tendsto_const_nhds (x:=n)) (Eventually.of_forall (fun _=>flat.1)) (isCompact_closedBall z R) (closedBall_mem_nhds z rp)
  have sub:W⊆L∩(Reg\C)∩{u:E3|H u=H z}:=by
    intro y yy
    obtain ⟨⟨yl,_⟩,h⟩:=subset yy
    exact ⟨⟨yl,reg y (noS y h),noC y h⟩,h⟩
  have room:W⊆ball z (R+η):=fun y yy=>mem_ball.mpr ((mem_closedBall.mp (subset yy).1.2).trans_lt (lt_add_of_pos_right R ep))
  obtain ⟨γ,stay,fol⟩:=a_preconnected_equal_height_part_of_the_true_material_trace_avoiding_curvature_singularities_and_area_concentration_has_actual_constant_height_paths_following_genuine_limit_disk_germs_inside_each_prescribed_open_window s p D.finer bp normal n (H z) W conn.isPreconnected sub (ball z (R+η)) isOpen_ball room z has y ym
  exact ⟨y,mem_sphere.mp (frontier_closedBall_subset_sphere edge),γ,fun j=>⟨(stay j).1.1.1,(stay j).2,(stay j).1.1.2⟩,fol⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_nonplanar_hot_mark_of_a_true_concentrating_secondary_first_merger_zoom_is_itself_singular_or_has_a_nonflat_infinite_sheet_disk_at_its_exact_height_or_reaches_every_sphere_on_its_own_regular_horizontal_leaf_level
