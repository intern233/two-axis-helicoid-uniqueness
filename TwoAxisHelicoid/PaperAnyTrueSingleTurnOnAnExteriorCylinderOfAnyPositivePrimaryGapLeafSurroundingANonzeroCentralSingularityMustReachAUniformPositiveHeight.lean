import TwoAxisHelicoid.PaperOnEveryActualNonflatPrimaryLeafEachCompactRegionThatEntersAUniformlySmallerBallAboutAnyNonzeroOriginalSingularityHasABoundaryPointInTheOriginalBall
import TwoAxisHelicoid.PaperEveryPhysicalLinearHeightOnAnActualPrimaryLeafTakesItsMaximumOnTheIntrinsicFrontierOfEachCompactRegionWithABoundaryAnchor
import TwoAxisHelicoid.PaperEveryActualFillingOfACircleHitsAllInteriorPointsOfItsProjectedDisk
import TwoAxisHelicoid.PaperSingleLeafPuncturedProperness
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace Manifold ContDiff

/-- A full turn closing on any positive nonflat primary leaf around a central
singularity must reach a universal positive height, regardless of which interior
leaf points the loop encloses and of the normals throughout its filling. -/
theorem every_actual_closed_round_projected_turn_on_any_positive_primary_gap_leaf_which_surrounds_a_nonzero_central_singularity_reaches_a_uniform_positive_height :
    ∃ε>0,∀{s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a),
      ∀{w n:E3},w∈D.P → w≠0 → inner ℝ w n=0 → IsFlatBlowdownPlane D.atlas n 0 →
      ∀(P:E3→L[ℝ]ℂ),(∀v,‖P v‖≤‖v‖) → (∀v,‖v‖≤‖P v‖+|inner ℝ v n|) →
      ∀{r R:ℝ}{c:ℂ},0<r → r≤‖w‖/2 → r+‖P w-c‖<R →
      ∀{y:E3},y∈D.L\D.P → 0< inner ℝ y n → ¬IsFlatBlowdownPlane D.atlas n (inner ℝ y n) →
      ∀γ:sphere (0:ℂ) 1→E3,Continuous γ → (∀t,γ t∈D.atlas.leaf y) →
      (∀t,P (γ t)=c+R • (t:ℂ)) → ∃t,ε*r≤ inner ℝ (γ t) n:=by
  classical
  obtain ⟨ε,ep,force⟩:=every_compact_region_of_any_nonflat_primary_leaf_which_approaches_a_nonzero_true_singularity_has_an_intrinsic_frontier_point_within_the_larger_physical_ball
  refine ⟨ε/2,half_pos ep,?_⟩
  intro s core a D w n ws nz wh flat P pn split r R c rp far rad y yr pos gap γ gc gr circle
  by_contra! low
  let _:=D.atlas.intrinsicLeafTopology yr
  let _:=D.atlas.intrinsicLeafChartedSpace yr
  let _:=D.atlas.intrinsicLeaf_hausdorff yr
  let X:=IntrinsicBlowdownLeaf.position (A:=D.atlas) (x:=y)
  obtain ⟨N,nc,nu,no⟩:=punctured_minimal_immersion_continuous_unit_normal s.topologicalType s.smooth s.immersion s.minimal
  obtain ⟨single,_,⟨plane⟩⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside N nc nu no flat yr gap
  have emb:=D.atlas.single_leaf_position_isEmbedding D.finer yr (fun z hz=>D.regular z hz.2) D.hits N nc nu no single
  let γ':sphere (0:ℂ) 1→IntrinsicBlowdownLeaf D.atlas y:=fun t=>⟨γ t,gr t⟩
  have cg:Continuous γ':=emb.isInducing.continuous_iff.mpr gc
  have Rpos:0<R:=lt_trans (by linarith only [rp,norm_nonneg (P w-c)]) rad
  have ig:Injective γ':=by
    intro u v eq
    apply Subtype.ext
    apply (smul_right_injective ℂ Rpos.ne')
    exact add_left_cancel ((circle u).symm.trans ((congrArg (fun z:IntrinsicBlowdownLeaf D.atlas y=>P z.position) eq).trans (circle v)))
  have eg:IsEmbedding (plane.symm ∘ γ'):=(plane.symm.continuous.comp cg).isClosedEmbedding (plane.symm.injective.comp ig) |>.isEmbedding
  obtain ⟨T,par⟩:=planar_schoenflies_between_parametrizations Subtype.val (plane.symm ∘ γ') IsEmbedding.subtypeVal eg
  let F:=T.trans plane
  have boundary(t:sphere (0:ℂ) 1):F (t:ℂ)=γ' t:=by
    change plane (T ((t:ℂ)))=γ' t
    rw [par];exact plane.apply_symm_apply _
  let K:=F '' closedBall (0:ℂ) 1
  have ck:IsCompact K:=(isCompact_closedBall _ _).image F.continuous
  have onRim(q:IntrinsicBlowdownLeaf D.atlas y)(hq:q∈frontier K):∃t:sphere (0:ℂ) 1,q=γ' t:=by
    have qk:q∈K:=ck.isClosed.closure_eq ▸ hq.1
    obtain ⟨z,hz,rfl⟩:=qk
    have no:z∉ball (0:ℂ) 1:=by
      intro zi
      apply hq.2
      exact (interior_maximal (image_mono ball_subset_closedBall) (F.isOpenMap _ isOpen_ball)) (mem_image_of_mem F zi)
    have norm:‖z‖=1:=(mem_closedBall_zero_iff.mp hz).antisymm (le_of_not_gt (fun lt=>no (mem_ball_zero_iff.mpr lt)))
    exact ⟨⟨z,mem_sphere_zero_iff_norm.mpr norm⟩,boundary ⟨z,mem_sphere_zero_iff_norm.mpr norm⟩⟩
  have cx:Continuous X:=D.atlas.intrinsicLeaf_position_continuous yr
  have cov:=every_continuous_disk_with_the_prescribed_circular_boundary_hits_every_interior_point
    (f:=P ∘ X ∘ F) (P.continuous.comp (cx.comp F.continuous)).continuousOn (y:=P w) (c:=c) (r:=R) (by linarith only [rad,rp]) (by
      intro t
      change P (F (t:ℂ)).position=_
      rw [boundary];exact circle t)
  obtain ⟨z,zi,zproj⟩:=cov
  let t₀:sphere (0:ℂ) 1:=⟨1,by simp⟩
  let H:E3→L[ℝ]ℝ:=innerSL ℝ n
  have height(v:E3):H v=inner ℝ v n:=by change inner ℝ n v=inner ℝ v n;exact real_inner_comm v n 
  have zK:F z∈K:=mem_image_of_mem F (ball_subset_closedBall zi)
  have up:=each_linear_physical_height_on_a_true_regular_leaf_obeys_the_maximum_principle_on_every_anchored_compact_intrinsic_region D.atlas yr H ck
    (B:=ε/2*r) ⟨F (t₀:ℂ),mem_image_of_mem F (sphere_subset_closedBall t₀.property),by rw [height,boundary];exact (low t₀).le⟩
    (by intro q qf;obtain ⟨t,rfl⟩:=onRim q qf;rw [height];exact (low t).le) (F z) zK
  rw [height] at up
  have side:∀v∈D.atlas.leaf y,0< inner ℝ v n:=by
    rcases a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside flat yr pos.ne' with positive|negative
    · exact positive
    · exact (pos.not_gt (negative y (D.atlas.mem_leaf_self y))).elim
  have zd:dist (F z).position w<ε*r:=by
    have b:=split ((F z).position-w)
    change P (F z).position=P w at zproj
    rw [map_sub,zproj,sub_self,norm_zero,zero_add,inner_sub_left,wh,sub_zero,abs_of_pos (side _ (F z).mem_leaf)] at b
    rw [dist_eq_norm]
    linarith only [up,b,mul_pos ep rp]
  obtain ⟨q,qf,close⟩:=force D ws nz flat rp far yr gap K ck (F z) zK zd
  obtain ⟨t,rfl⟩:=onRim q qf
  have lim:dist (P (γ t)) (P w)≤r:=by
    rw [dist_eq_norm,←map_sub]
    exact (pn _).trans close
  have distR:dist (P (γ t)) c=R:=by
    rw [circle,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg Rpos.le,mem_sphere_zero_iff_norm.mp t.property,mul_one]
  have tri:=dist_triangle (P (γ t)) (P w) c
  rw [distR,dist_eq_norm (P w) c] at tri
  linarith only [lim,rad,tri]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_actual_closed_round_projected_turn_on_any_positive_primary_gap_leaf_which_surrounds_a_nonzero_central_singularity_reaches_a_uniform_positive_height
