import TwoAxisHelicoid.PaperEveryActualFillingOfACircleHitsAllInteriorPointsOfItsProjectedDisk
import TwoAxisHelicoid.PaperEveryNonzeroOriginalCurvatureSingularityHasQuantitativePhysicalMaterialOnBothSidesOfEveryPlane
import TwoAxisHelicoid.PaperExactPhysicalDistancesBetweenTheTwoAxisProjectionAndItsVerticalHeights
import TwoAxisHelicoid.PaperEveryClosedOriginalTrackInAnOffOriginScaledBallHasAGenuineMaterialDiskWithTheExactSameBoundary
import TwoAxisHelicoid.PaperTrueMaterialPathsAvoidingTheProjectedCircleCannotEscapeItsEntireOriginalSchoenfliesFilling
import TwoAxisHelicoid.PaperAllOriginalMaterialPointsSufficientlyNearEveryNonzeroBlowdownSingularityAreJoinedInsideAnyPrescribedSpatialBall
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex InnerProductSpace Matrix
open scoped RealInnerProductSpace Topology Matrix
/-- A true curvature concentration at a nonzero spatial point prevents
any single-valued original lift of a whole small projected circle around
it from staying in an arbitrarily thin neighborhood of its height plane.
The statement holds on the original sequence of scales. It requires
neither a symmetry nor a flat blowdown assumption. -/
theorem a_circle_enclosing_any_true_nonzero_singularity_in_its_open_projected_disk_has_no_closed_low_material_lift
    (s:PaperSurface){a:ℕ→ℝ}(ap:∀i,0<a i)(sh:Tendsto a atTop (𝓝 0))
    {o:E3}(nz:o≠0)(blow:∀V∈𝓝 o,∀B:ℝ,∀ᶠ i in atTop,∃q:s.carrier,
      a i • coordinateToEuclidean (s.position q)∈V ∧ B<surfaceCurvatureScale (fun p=>a i • s.position p) q)
    {c:E3}{r:ℝ}(same:c 1=o 1)(inside:‖physicalTwoAxisAmbientProjection o-physicalTwoAxisAmbientProjection c‖<r)(small:r<‖c‖):
    let Q:=physicalTwoAxisAmbientProjection
    let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
    ∃h>0,∀ᶠ i in atTop,¬∃γ:sphere (0:ℂ) 1→s.carrier,Continuous γ ∧
      (∀t,Q (X i (γ t))=Q c+r • (t:ℂ)) ∧ ∀t,|(X i (γ t)) 1-o 1|≤h:=by
  intro Q X
  have rp:0<r:=(norm_nonneg _).trans_lt inside
  let ρ:=(r-‖Q o-Q c‖)/2
  have rho:0<ρ:=half_pos (sub_pos.mpr inside)
  let R:=(r+‖c‖)/2
  have rr:r<R:=by dsimp [R];linarith
  have ro:R<‖c‖:=by dsimp [R];linarith
  obtain ⟨δ,dp,joins⟩:=every_pair_of_original_material_samples_sufficiently_near_a_nonzero_true_singularity_is_joined_in_any_prescribed_spatial_ball s ap sh nz blow ρ rho
  have en:‖(e2:E3)‖=1:=by simp [e2,EuclideanSpace.norm_eq,Fin.sum_univ_three]
  obtain ⟨η,ep,mark⟩:=every_true_off_origin_curvature_singularity_has_original_material_at_positive_height_on_any_designated_side s ap sh nz blow e2 en dp
  let h:=min (R-r) (min δ η)/2
  have hp:0<h:=half_pos (lt_min (sub_pos.mpr rr) (lt_min dp ep))
  have hr:r+h<R:=by dsimp [h];linarith only [min_le_left (R-r) (min δ η),rr]
  have hd:h<δ:=by dsimp [h];linarith only [(min_le_right (R-r) (min δ η)).trans (min_le_left δ η),dp]
  have he:h<η:=by dsimp [h];linarith only [(min_le_right (R-r) (min δ η)).trans (min_le_right δ η),ep]
  refine ⟨h,hp,?_⟩
  filter_upwards [mark,joins,every_small_original_scale_fills_all_its_genuine_closed_material_tracks_away_from_the_origin s ap sh c ro] with i marked joined filling
  rintro ⟨γ,gc,circle,smallH⟩
  have embed:IsEmbedding γ:=(IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr ⟨gc, by
    intro v w eq
    apply Subtype.ext
    apply (smul_right_injective ℂ rp.ne')
    exact add_left_cancel ((circle v).symm.trans ((congrArg (fun p=>Q (X i p)) eq).trans (circle w))), fun C hc=>(hc.isCompact.image gc).isClosed⟩).isEmbedding
  have projected(t:sphere (0:ℂ) 1):‖Q (X i (γ t))-Q c‖=r:=by
    rw [circle t,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg rp.le,mem_sphere_zero_iff_norm.mp t.property,mul_one]
  have rimIn(t:sphere (0:ℂ) 1):X i (γ t)∈ball c R:=by
    apply lt_of_le_of_lt (distance_is_between_the_projected_distance_and_projected_distance_plus_true_height_difference _ _).2
    change ‖Q (X i (γ t))-Q c‖+|(X i (γ t)) 1-c 1| <R
    rw [projected t,same];linarith only [smallH t,hr]
  obtain ⟨F,fe,_,feq⟩:=filling γ embed rimIn
  let H:E3→L[ℝ]ℝ:=a i • ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℝ) 1).comp surfaceCartesianEquiv.toContinuousLinearMap)
  have height(p:s.carrier):H (coordinateToEuclidean (s.position p))=(X i p) 1:=rfl
  have cx:Continuous (X i):=(coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous).const_smul (a i)
  obtain ⟨_,bound⟩:=an_actual_embedded_filling_of_a_round_projected_loop_stays_in_its_full_boundary_slab_and_hits_the_center
    s F fe (Q ∘ X i) (Q.continuous.comp cx) rp (fun t=>by change Q (X i (F (t:ℂ)))=_;rw [feq];exact circle t)
    H (b:=o 1-h) (B:=o 1+h) (by
      intro t;rw [height,feq]
      have b:=abs_le.mp (smallH t)
      exact ⟨by linarith only [b.1],by linarith only [b.2]⟩)
  obtain ⟨w,win,atCenter⟩:=every_continuous_disk_with_the_prescribed_circular_boundary_hits_every_interior_point
    ((Q.continuous.comp (cx.comp fe.continuous)).continuousOn) inside (fun t=>by
      change Q (X i (F (t:ℂ)))=Q c+r • (t:ℂ)
      rw [feq];exact circle t)
  have boundH(z:ℂ)(zc:z∈closedBall (0:ℂ) 1):|(X i (F z)) 1-o 1|≤h:=by
    have v:=bound z zc
    rw [height] at v
    exact abs_le.mpr ⟨by linarith only [v.1],by linarith only [v.2]⟩
  have centerNear:X i (F w)∈ball o δ:=by
    apply lt_of_le_of_lt (distance_is_between_the_projected_distance_and_projected_distance_plus_true_height_difference _ _).2
    change ‖Q (X i (F w))-Q o‖+_ <δ
    change Q (X i (F w))=Q o at atCenter
    rw [atCenter,sub_self,norm_zero,zero_add]
    exact (boundH w (ball_subset_closedBall win)).trans_lt hd
  obtain ⟨q,qNear,qHigh⟩:=marked
  have rimOut(t:sphere (0:ℂ) 1):X i (F (t:ℂ))∉ball o ρ:=by
    rw [feq]
    have distR:‖Q (X i (γ t))-Q o‖≤dist (X i (γ t)) o:=(distance_is_between_the_projected_distance_and_projected_distance_plus_true_height_difference _ _).1
    have triangle:=norm_sub_le_norm_sub_add_norm_sub (Q (X i (γ t))) (Q o) (Q c)
    rw [projected t] at triangle
    intro near
    have viol:=mem_ball.mp near
    dsimp only [ρ] at viol
    linarith only [inside,triangle,distR,viol]
  obtain ⟨z,zin,eq⟩:=true_material_points_joined_inside_a_ball_not_meeting_the_rim_share_the_same_disk_interior F fe (X i) rimOut ⟨w,win,rfl⟩ (joined _ q centerNear qNear)
  have high:η≤(X i q) 1-o 1:=by
    change η ≤ inner ℝ (X i q-o) e2 at qHigh
    simpa [e2,PiLp.inner_apply,Fin.sum_univ_three] using qHigh
  rw [←eq] at high
  exact he.not_ge (high.trans ((le_abs_self _).trans (boundH z (ball_subset_closedBall zin))))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_circle_enclosing_any_true_nonzero_singularity_in_its_open_projected_disk_has_no_closed_low_material_lift
