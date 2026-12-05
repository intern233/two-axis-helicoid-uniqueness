import TwoAxisHelicoid.PaperEveryProjectedCircleAroundANonzeroSingularityInAnArbitrarilyOrientedTrueNormalPlaneHasNoClosedThinOriginalMaterialLift
import TwoAxisHelicoid.PaperEveryEmbeddedOriginalCircleInAnyFixedSecondarySpatialBallAtANonzeroPrimaryLimitBoundsOneGenuineOriginalSchoenfliesDiskInThatSameBall
import TwoAxisHelicoid.PaperEachActualSecondaryCurvatureSingularityAtANonzeroPrimaryPositionHasUniformTrueOriginalMaterialOnBothSidesOfEveryPlaneInEverySpatialBall
import TwoAxisHelicoid.PaperNearEveryGenuineSecondaryCurvatureSingularityEveryPairOfOriginalMaterialSamplesIsJoinedInsideAnArbitrarilySmallSecondaryBall
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex InnerProductSpace Matrix
open scoped RealInnerProductSpace Topology Matrix
/-- In secondary coordinates the core escapes every fixed ball. There is
therefore no restriction on the center or finite outer radius of the
projected turns. The singularity may itself be the secondary origin. -/
theorem at_every_genuine_secondary_singularity_closed_original_turns_around_its_projected_puncture_are_excluded_from_a_uniform_thin_slab_for_every_bounded_range_of_radii
    (s:PaperSurface){l:Filter ℕ}{a t:ℕ→ℝ}{orig:ℕ→E3}{w:E3}
    (ap:∀i,0<a i)(tp:∀i,0<t i)(az:Tendsto a l (𝓝 0))(tz:Tendsto t l (𝓝 0))
    (nz:w≠0)(ow:Tendsto orig l (𝓝 w)){o:E3}(blow:o∈ActualSecondaryCurvatureConcentrations s a t orig l)
    {n:E3}(unit:‖n‖=1){c:E3}{lo hi:ℝ}(same:inner ℝ n c=inner ℝ n o)
    (inside:‖concentrationPlaneProjection unit o-concentrationPlaneProjection unit c‖<lo):
    let Q:=concentrationPlaneProjection unit
    let X:=fun i (q:s.carrier)=>(t i)⁻¹ • (a i • coordinateToEuclidean (s.position q)-orig i)
    ∃h>0,∀ᶠ i in l,∀r:ℝ,lo≤r → r≤hi → ¬∃γ:sphere (0:ℂ) 1→s.carrier,Continuous γ ∧
      (∀u,Q (X i (γ u))=Q c+r • (u:ℂ)) ∧ ∀u,|inner ℝ n (X i (γ u))-inner ℝ n o|≤h := by
  let _:T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  intro Q X
  let ρ:=(lo-‖Q o-Q c‖)/2
  have rho:0<ρ:=half_pos (sub_pos.mpr inside)
  let R:=hi+1
  have rr:hi<R:=by dsimp only [R];linarith
  obtain ⟨δ,dp,joins⟩:=all_original_material_points_sufficiently_near_any_genuine_secondary_curvature_singularity_are_joined_in_any_prescribed_secondary_spatial_ball s ap tp az tz nz ow blow rho
  obtain ⟨η,ep,mark⟩:=every_genuine_secondary_curvature_singularity_in_a_remote_shrinking_window_has_quantitatively_two_sided_original_material_in_each_ball_in_every_normal_direction s ap tp az tz nz ow blow n unit dp
  let h:=min (R-hi) (min δ η)/2
  have hp:0<h:=half_pos (lt_min (sub_pos.mpr rr) (lt_min dp ep))
  have hr:hi+h<R:=by dsimp [h];linarith only [min_le_left (R-hi) (min δ η),rr]
  have hd:h<δ:=by dsimp [h];linarith only [(min_le_right (R-hi) (min δ η)).trans (min_le_left δ η),dp]
  have he:h<η:=by dsimp [h];linarith only [(min_le_right (R-hi) (min δ η)).trans (min_le_right δ η),ep]
  refine ⟨h,hp,?_⟩
  filter_upwards [mark,joins,every_simple_closed_original_material_circle_in_any_fixed_ball_at_a_remote_secondary_scale_has_an_exact_schoenflies_filling_inside_that_ball s ap tp az tz nz ow c R] with i marked joined filling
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
  let k:=(t i)⁻¹*inner ℝ n (orig i)
  let H:E3→L[ℝ]ℝ:=((t i)⁻¹*a i) • (innerSL ℝ n)
  have height(p:s.carrier):H (coordinateToEuclidean (s.position p))=inner ℝ n (X i p)+k:=by
    change ((t i)⁻¹*a i)*inner ℝ n (coordinateToEuclidean (s.position p))=inner ℝ n ((t i)⁻¹ • (a i • coordinateToEuclidean (s.position p)-orig i))+(t i)⁻¹*inner ℝ n (orig i)
    rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right];ring
  have cx:Continuous (X i):=by
    change Continuous (fun q:s.carrier=>(t i)⁻¹ • (a i • coordinateToEuclidean (s.position q)-orig i))
    exact (((coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous).const_smul (a i)).sub (continuous_const (y:=orig i))).const_smul (t i)⁻¹
  obtain ⟨_,bound⟩:=an_actual_embedded_filling_of_a_round_projected_loop_stays_in_its_full_boundary_slab_and_hits_the_center
    s F fe (Q ∘ X i) (Q.continuous.comp cx) rp (fun t=>by change Q (X i (F (t:ℂ)))=_;rw [feq];exact circle t)
    H (b:=inner ℝ n o-h+k) (B:=inner ℝ n o+h+k) (by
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

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_every_genuine_secondary_singularity_closed_original_turns_around_its_projected_puncture_are_excluded_from_a_uniform_thin_slab_for_every_bounded_range_of_radii
