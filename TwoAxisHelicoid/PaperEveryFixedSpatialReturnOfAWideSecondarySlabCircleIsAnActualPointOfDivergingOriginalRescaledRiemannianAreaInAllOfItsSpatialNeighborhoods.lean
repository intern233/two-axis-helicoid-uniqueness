import TwoAxisHelicoid.PaperEveryFixedSpatialReturnOfAWideSecondarySlabCircleHasArbitrarilyManyPairwiseDisjointActualOriginalDisksOfACommonSizeInsideEachNeighborhoodOfItsSameStrictInteriorPoint
import TwoAxisHelicoid.PaperEachOfAnyFiniteFamilyOfDisjointTransverseProjectionSectionsOfACenteredOriginalRescalingPaysItsWholeProjectedAreaInActualSurfaceArea
import TwoAxisHelicoid.PaperOnAnyCompactExteriorProjectionWindowAllOriginalSheetsOfAFixedHeightSlabHaveUniformlySmallHeightDerivativeOnEveryTrueUnitTangent
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff unitInterval ENNReal
/-- Every interior fixed point of the genuine spatial return of a wide
exterior circle is a point of area concentration for the actual original
Riemannian measures in the same moving recentered coordinates. -/
theorem a_fixed_point_of_a_wide_secondary_slab_circle_return_is_a_true_point_of_original_rescaled_riemannian_area_concentration_in_every_spatial_neighborhood
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a)
    {w n:E3}(nz:w≠0)(wh:inner ℝ w n=0)(flat:IsFlatBlowdownPlane D.atlas n 0)
    {ν:E3→E3}(normal:IsGeometricUnitNormalField s.image ν)
    (p:ℕ→s.carrier){t:ℕ→ℝ}(tp:∀i,0<t i)(tz:Tendsto t (D.l:Filter ℕ) (𝓝 0)):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (p i))
    let b:=fun i=>a i/t i
    let Y:=fun i=>centeredCurvatureDilation s.position (p i) (b i)
    let Z:=fun i q=>coordinateToEuclidean (Y i q)
    let S:=ActualSecondaryCurvatureConcentrations s a t o (D.l:Filter ℕ)
    let H:=fun y:E3=>inner ℝ n y
    let P:=concentrationPlaneProjection flat.1
    let L:=materialSetTrace D.l (fun i=>range (Z i))
    Tendsto o (D.l:Filter ℕ) (𝓝 w) → ∀lo∈S,∀hi∈S,
    H lo<H hi →
    ∃R>0,∃k>0,∀γ:I→E3,Continuous γ → (∀u,H (γ u)=H lo ∧ R<dist (P lo) (P (γ u))) →
      ∀C:ℝ,0≤C → (∀u v:I,dist (P (γ u)) (P (γ v))≤C*dist u v) →
      ∀c:E3,H c=H lo → ∀r:ℝ,‖P lo-P c‖<r → H hi-H lo≤k*(r-‖P lo-P c‖) →
      ∀e:OrientationCircle ≃ₜ sphere (0:ℂ) 1,(∀u,P (γ u)=P c+r • (e ((u.val:ℝ):OrientationCircle):ℂ)) →
      ∀x∈L,P x=P (γ 0) → H x∈Ioo (H lo) (H hi) →
      (∃F:I→E3,Continuous F ∧ F 0=x ∧ F 1=x ∧ (∀u,P (F u)=P (γ u)) ∧ FollowsActualProjectedLimitDiskGerms s p b D.l P F) →
      x∈areaConcentrationSet (fun i U=>(ENNReal.ofReal (b i))^2*s.physicalRiemannianArea ((Z i) ⁻¹' U)) (D.l:Filter ℕ) := by
  classical
  intro o b Y Z S H P L here lo low hi high ordered
  obtain ⟨R,Rp,k,kp,graphs⟩:=a_fixed_point_of_a_wide_secondary_slab_circle_return_is_an_infinite_sheet_point_over_a_fixed_disk_inside_every_arbitrarily_small_spatial_ball D nz wh flat normal p tp tz here lo low hi high ordered
  obtain ⟨A,_,tangents⟩:=over_all_compact_windows_of_the_exterior_of_a_fixed_height_slab_every_original_sheet_has_uniformly_small_axial_height_on_its_material_unit_tangents D nz wh flat normal p tp tz here (1/2) (by norm_num)
  let W:=H hi-H lo
  have wp:0<W:=sub_pos.mpr ordered
  obtain ⟨_,unit,_⟩:=original_geometric_normal_in_physical_chart s rfl normal
  refine ⟨max R (A*W+2),Rp.trans_le (le_max_left _ _),k,kp,?_⟩
  intro γ cγ ext C cp sp c ch r around enough e circle x xin xp band fixed U near
  obtain ⟨ε,ep,sub⟩:=Metric.mem_nhds_iff.mp near
  obtain ⟨ρ,ρp,many⟩:=graphs γ cγ (fun t=>⟨(ext t).1,(le_max_left _ _).trans_lt (ext t).2⟩) C cp sp c ch r around enough e circle x xin xp band fixed ε ep
  let d:=min ρ 1
  have dp:0<d:=lt_min ρp zero_lt_one
  let E:=ball (P x) d
  have small:E⊆ball (P x) ρ:=ball_subset_ball (min_le_left _ _)
  let J:=concentrationPlaneInclusion flat.1
  let foot:=fun z:ℂ=>lo+J (z-P lo)
  have pf(z:ℂ):P (foot z)=z:=by dsimp only [foot];rw [P.map_add,(concentrationPlaneProjection_properties flat.1).1];abel
  have hf(z:ℂ):H (foot z)=H lo:=by
    have ort:inner ℝ (J (z-P lo)) n=0:=(normalReferencePlane_mem n _).mp ((normalReferencePlaneCoordinates flat.1) _).property
    change inner ℝ n (lo+J (z-P lo))=_
    have zo:inner ℝ n (J (z-P lo))=0:=(real_inner_comm _ _).trans ort
    rw [inner_add_right,zo,add_zero]
  let K:=foot '' closedBall (P x) 1
  have ck:IsCompact K:=(isCompact_closedBall (P x) 1).image (continuous_const.add (J.continuous.comp (continuous_id.sub continuous_const)))
  have bound:∀y∈K,H y=H lo ∧ A*W<dist (P lo) (P y):=by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨hf z,?_⟩
    rw [pf]
    have far:A*W+2<dist (P lo) (P x):=by rw [xp];exact (le_max_right _ _).trans_lt (ext 0).2
    have step:dist z (P x)≤1:=hz
    linarith only [far,dist_triangle (P lo) z (P x),step]
  have total:=tangents lo low W wp K ck bound
  have vol:0<volume E:=measure_ball_pos volume (P x) dp
  have grow:Tendsto (fun k:ℕ=>(k:ℝ≥0∞)*volume E) atTop (𝓝 ⊤):=by
    simpa only [ENNReal.top_mul vol.ne'] using (ENNReal.Tendsto.mul_const (b:=volume E) ENNReal.tendsto_nat_nhds_top (Or.inl (by simp)))
  apply ENNReal.tendsto_nhds_top
  intro m
  obtain ⟨N,big⟩:=(grow.eventually (Ioi_mem_nhds (by simp:(m:ℝ≥0∞)<⊤))).exists
  filter_upwards [many N,total] with i ⟨g,dis,law⟩ ctrl
  have bd:=disjoint_transverse_original_projection_sections_in_a_centered_dilation_force_the_original_area_to_count_each_whole_projected_disk s normal (div_pos (D.marks.positive i) (tp i)) (p i) flat.1 (U:=E) isOpen_ball (B:=U) N g (fun j l ne=>(dis ne).mono (image_mono small) (image_mono small)) (fun j=>(law j).1.mono small)
  apply big.trans_le (bd ?_)
  intro j z hz
  obtain ⟨pr,ball,hgt⟩:=(law j).2 z (small hz)
  refine ⟨pr,sub ball,?_⟩
  have zK:foot z∈K:=mem_image_of_mem _ (closedBall_subset_closedBall (min_le_right _ _) (ball_subset_closedBall hz))
  have hw:|H (Z i (g j z))-H lo|≤W:=by rw [abs_of_pos (sub_pos.mpr hgt.1)];exact sub_le_sub_right hgt.2.le _
  have angle:=if_all_unit_tangent_height_derivatives_are_less_than_one_half_the_true_unit_normal_has_axial_component_at_least_one_half flat.1 (unit (g j z)) (ctrl (foot z) zK (g j z) (pr.trans (pf z).symm) hw)
  intro zero
  change 1/2≤|inner ℝ n (ν (coordinateToEuclidean (s.position (g j z))))| at angle
  rw [zero,abs_zero] at angle
  norm_num at angle
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_fixed_point_of_a_wide_secondary_slab_circle_return_is_a_true_point_of_original_rescaled_riemannian_area_concentration_in_every_spatial_neighborhood
