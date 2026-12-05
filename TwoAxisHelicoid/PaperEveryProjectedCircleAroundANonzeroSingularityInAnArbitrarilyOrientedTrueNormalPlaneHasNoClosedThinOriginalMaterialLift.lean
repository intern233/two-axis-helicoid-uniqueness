import TwoAxisHelicoid.PaperTheMaterialMonodromyOfEveryOffOriginProjectedCircleSurroundingAnyTrueSingularPointIsNontrivial
import TwoAxisHelicoid.PaperPhysicalPlanarDiskFamily
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex InnerProductSpace Matrix
open scoped RealInnerProductSpace Topology Matrix

theorem the_true_projected_distance_in_any_normal_frame_bounds_the_ambient_distance_up_to_the_difference_of_heights
    {n:E3}(unit:‖n‖=1)(x y:E3):
    let P:=concentrationPlaneProjection unit
    ‖P x-P y‖≤dist x y ∧ dist x y≤‖P x-P y‖+|inner ℝ n x-inner ℝ n y|:=by
  intro P
  rw [←map_sub,←inner_sub_right,dist_eq_norm]
  refine ⟨(concentrationPlaneProjection_properties unit).2.2.1 _,?_⟩
  let v:=x-y
  have normp:‖P v‖=‖v-inner ℝ n v • n‖:=by
    change ‖(normalReferencePlaneCoordinates unit).symm ((normalReferencePlane n).orthogonalProjectionOnto v)‖=_
    rw [LinearIsometryEquiv.norm_map]
    change ‖((normalReferencePlane n).orthogonalProjectionOnto v:E3)‖=_
    rw [normalReferencePlane_projection unit,fixedNormalProjection_apply,projectedTangentVelocity,real_inner_comm v n]
  change ‖v‖≤‖P v‖+|inner ℝ n v|
  rw [normp]
  have tri:=norm_add_le (v-inner ℝ n v • n) (inner ℝ n v • n)
  simpa only [sub_add_cancel,norm_smul,Real.norm_eq_abs,unit,mul_one] using tri

theorem all_circular_material_tracks_in_a_fixed_range_of_radii_around_one_true_singularity_have_a_common_positive_slab_exclusion_in_any_unit_frame
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(sh:Tendsto a atTop (𝓝 0))
    {o:E3}(nz:o≠0)(blow:∀V∈𝓝 o,∀B:ℝ,∀ᶠ i in atTop,∃q:s.carrier,
      a i • coordinateToEuclidean (s.position q)∈V ∧ B<surfaceCurvatureScale (fun p=>a i • s.position p) q)
    {n:E3}(unit:‖n‖=1){c:E3}{lo hi:ℝ}(same:inner ℝ n c=inner ℝ n o)(inside:‖concentrationPlaneProjection unit o-concentrationPlaneProjection unit c‖<lo)(small:hi<‖c‖):
    let Q:=concentrationPlaneProjection unit
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∃h>0,∀ᶠ i in atTop,∀r:ℝ,lo≤r → r≤hi → ¬∃γ:sphere (0:ℂ) 1→s.carrier,Continuous γ ∧
      (∀t,Q (X i (γ t))=Q c+r • (t:ℂ)) ∧ ∀t,|inner ℝ n (X i (γ t))-inner ℝ n o|≤h:=by
  intro Q X
  let ρ:=(lo-‖Q o-Q c‖)/2
  have rho:0<ρ:=half_pos (sub_pos.mpr inside)
  let R:=(hi+‖c‖)/2
  have rr:hi<R:=by dsimp [R];linarith
  have ro:R<‖c‖:=by dsimp [R];linarith
  obtain ⟨δ,dp,joins⟩:=every_pair_of_original_material_samples_sufficiently_near_a_nonzero_true_singularity_is_joined_in_any_prescribed_spatial_ball s ap sh nz blow ρ rho
  obtain ⟨η,ep,mark⟩:=every_true_off_origin_curvature_singularity_has_original_material_at_positive_height_on_any_designated_side s ap sh nz blow n unit dp
  let h:=min (R-hi) (min δ η)/2
  have hp:0<h:=half_pos (lt_min (sub_pos.mpr rr) (lt_min dp ep))
  have hr:hi+h<R:=by dsimp [h];linarith only [min_le_left (R-hi) (min δ η),rr]
  have hd:h<δ:=by dsimp [h];linarith only [(min_le_right (R-hi) (min δ η)).trans (min_le_left δ η),dp]
  have he:h<η:=by dsimp [h];linarith only [(min_le_right (R-hi) (min δ η)).trans (min_le_right δ η),ep]
  refine ⟨h,hp,?_⟩
  filter_upwards [mark,joins,every_small_original_scale_fills_all_its_genuine_closed_material_tracks_away_from_the_origin s ap sh c ro] with i marked joined filling
  intro r lr ru
  have inside':‖Q o-Q c‖<r:=inside.trans_le lr
  have rp:0<r:=(norm_nonneg _).trans_lt inside'
  rintro ⟨γ,gc,circle,smallH⟩
  have embed:IsEmbedding γ:=(IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr ⟨gc, by
    intro v w eq
    apply Subtype.ext
    apply (smul_right_injective ℂ rp.ne')
    exact add_left_cancel ((circle v).symm.trans ((congrArg (fun p=>Q (X i p)) eq).trans (circle w))), fun C hc=>(hc.isCompact.image gc).isClosed⟩).isEmbedding
  have projected(t:sphere (0:ℂ) 1):‖Q (X i (γ t))-Q c‖=r:=by
    rw [circle t,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg rp.le,mem_sphere_zero_iff_norm.mp t.property,mul_one]
  have rimIn(t:sphere (0:ℂ) 1):X i (γ t)∈ball c R:=by
    apply lt_of_le_of_lt (the_true_projected_distance_in_any_normal_frame_bounds_the_ambient_distance_up_to_the_difference_of_heights unit _ _).2
    change ‖Q (X i (γ t))-Q c‖+|inner ℝ n (X i (γ t))-inner ℝ n c| <R
    rw [projected t,same];linarith only [smallH t,hr,ru]
  obtain ⟨F,fe,_,feq⟩:=filling γ embed rimIn
  let H:E3→L[ℝ]ℝ:=a i • (innerSL ℝ n)
  have height(p:s.carrier):H (coordinateToEuclidean (s.position p))=inner ℝ n (X i p):=by
    change a i * inner ℝ n (coordinateToEuclidean (s.position p))=inner ℝ n (a i • coordinateToEuclidean (s.position p))
    rw [real_inner_smul_right]
  have cx:Continuous (X i):=(coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous).const_smul (a i)
  obtain ⟨_,bound⟩:=an_actual_embedded_filling_of_a_round_projected_loop_stays_in_its_full_boundary_slab_and_hits_the_center
    s F fe (Q ∘ X i) (Q.continuous.comp cx) rp (fun t=>by change Q (X i (F (t:ℂ)))=_;rw [feq];exact circle t)
    H (b:=inner ℝ n o-h) (B:=inner ℝ n o+h) (by
      intro t;rw [height,feq]
      have b:=abs_le.mp (smallH t)
      exact ⟨by linarith only [b.1],by linarith only [b.2]⟩)
  obtain ⟨w,win,atCenter⟩:=every_continuous_disk_with_the_prescribed_circular_boundary_hits_every_interior_point
    ((Q.continuous.comp (cx.comp fe.continuous)).continuousOn) inside' (fun t=>by
      change Q (X i (F (t:ℂ)))=Q c+r • (t:ℂ)
      rw [feq];exact circle t)
  have boundH(z:ℂ)(zc:z∈closedBall (0:ℂ) 1):|inner ℝ n (X i (F z))-inner ℝ n o|≤h:=by
    have v:=bound z zc
    rw [height] at v
    exact abs_le.mpr ⟨by linarith only [v.1],by linarith only [v.2]⟩
  have centerNear:X i (F w)∈ball o δ:=by
    apply lt_of_le_of_lt (the_true_projected_distance_in_any_normal_frame_bounds_the_ambient_distance_up_to_the_difference_of_heights unit _ _).2
    change ‖Q (X i (F w))-Q o‖+_ <δ
    change Q (X i (F w))=Q o at atCenter
    rw [atCenter,sub_self,norm_zero,zero_add]
    exact (boundH w (ball_subset_closedBall win)).trans_lt hd
  obtain ⟨q,qNear,qHigh⟩:=marked
  have rimOut(t:sphere (0:ℂ) 1):X i (F (t:ℂ))∉ball o ρ:=by
    rw [feq]
    have distR:‖Q (X i (γ t))-Q o‖≤dist (X i (γ t)) o:=(the_true_projected_distance_in_any_normal_frame_bounds_the_ambient_distance_up_to_the_difference_of_heights unit _ _).1
    have triangle:=norm_sub_le_norm_sub_add_norm_sub (Q (X i (γ t))) (Q o) (Q c)
    rw [projected t] at triangle
    intro near
    have viol:=mem_ball.mp near
    dsimp only [ρ] at viol
    linarith only [inside,lr,triangle,distR,viol]
  obtain ⟨z,zin,eq⟩:=true_material_points_joined_inside_a_ball_not_meeting_the_rim_share_the_same_disk_interior F fe (X i) rimOut ⟨w,win,rfl⟩ (joined _ q centerNear qNear)
  have high:η ≤ inner ℝ n (X i q)-inner ℝ n o:=by
    change η ≤ inner ℝ (X i q-o) n at qHigh
    rwa [real_inner_comm n (X i q-o),inner_sub_right] at qHigh
  rw [←eq] at high
  exact he.not_ge (high.trans ((le_abs_self _).trans (boundH z (ball_subset_closedBall zin))))

theorem a_circle_projected_along_any_unit_normal_around_a_true_nonzero_singularity_has_no_closed_thin_material_lift
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(sh:Tendsto a atTop (𝓝 0))
    {o:E3}(nz:o≠0)(blow:∀V∈𝓝 o,∀B:ℝ,∀ᶠ i in atTop,∃q:s.carrier,
      a i • coordinateToEuclidean (s.position q)∈V ∧ B<surfaceCurvatureScale (fun p=>a i • s.position p) q)
    {n:E3}(unit:‖n‖=1){c:E3}{r:ℝ}(same:inner ℝ n c=inner ℝ n o)(inside:‖concentrationPlaneProjection unit o-concentrationPlaneProjection unit c‖<r)(small:r<‖c‖):
    let Q:=concentrationPlaneProjection unit
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∃h>0,∀ᶠ i in atTop,¬∃γ:sphere (0:ℂ) 1→s.carrier,Continuous γ ∧
      (∀t,Q (X i (γ t))=Q c+r • (t:ℂ)) ∧ ∀t,|inner ℝ n (X i (γ t))-inner ℝ n o|≤h:=by
  obtain ⟨h,hp,ev⟩:=all_circular_material_tracks_in_a_fixed_range_of_radii_around_one_true_singularity_have_a_common_positive_slab_exclusion_in_any_unit_frame s ap sh nz blow unit same inside small
  exact ⟨h,hp,ev.mono fun _ h0=>h0 r le_rfl le_rfl⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_circle_projected_along_any_unit_normal_around_a_true_nonzero_singularity_has_no_closed_thin_material_lift
