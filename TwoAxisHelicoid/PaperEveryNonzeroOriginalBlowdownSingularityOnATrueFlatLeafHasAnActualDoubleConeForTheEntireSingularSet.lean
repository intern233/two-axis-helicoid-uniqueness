import TwoAxisHelicoid.PaperEveryNearbyMaterialSampleAtEveryNonzeroRawSingularityReachesOppositelyOrientedMacroscopicSheetsOnTheSameOriginalBlowupPair
import TwoAxisHelicoid.PaperTrueAnchoredBlowupGraphFramesAlignWithAnyFlatLevelWithoutUniquenessOfItsSingularities
import TwoAxisHelicoid.PaperAnAlignedAnchoredFrameControlsTheVerticalPartOfEveryNearbyOriginalPhysicalChord
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold
/-- At every nonzero singular point of a flat level, all nearby singular
chords have a definite component in the normal direction. The singular
points may have unrelated curvature rates and there is no axis hypothesis. -/
theorem near_every_nonzero_raw_singularity_on_a_true_flat_blowdown_level_the_entire_singular_set_obeys_a_fixed_double_cone :
    ∃γ>0,∀(s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ},(l:Filter ℕ)≤atTop →
    ∀{S P:Set E3}(A:BlowdownRegularAtlas s a l S P),
    (∀x∈S,∀V∈𝓝 x,∀K:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧ K<surfaceCurvatureScale (fun p=>a i • s.position p) q) →
    (∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a i • s.position q) p≤B) →
    (∀x∈P,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V) →
    (∀x∉P,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V) →
    Tendsto a atTop (𝓝 0) → ∀{z m:E3}{c:ℝ},z≠0 → z∈S → inner ℝ z m=c → IsFlatBlowdownPlane A m c →
    ∃R>0,∀w∈S,dist w z<R → w=z ∨ γ*dist w z< |inner ℝ (w-z) m| :=by
  obtain ⟨η,Q,ep,es,qp,cone⟩:=any_nearly_horizontal_intermediate_original_chord_has_controlled_curvature
  obtain ⟨τ,tp,_,align⟩:=all_original_anchored_macroscopic_graphs_have_the_same_horizontal_tangent_plane_at_every_nonzero_point_of_a_true_flat_level
  refine ⟨η/16,by positivity,?_⟩
  intro s a l finer S P A sing regular hits miss shr z m c nz sz level flat
  let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
  let Y:=fun i (p:s.carrier)=>a i • s.position p
  let κ:=fun i=>surfaceCurvatureScale (Y i)
  let E:ℝ:=4+2*Real.pi*(24:ℝ)
  have Ep:0<E:=by dsimp only [E];positivity
  let η₀:=min τ (min η (η/(16*E)))
  have good:0<η₀:=lt_min tp (lt_min ep (div_pos ep (by positivity)))
  obtain ⟨σ,L,C,sp,small,Lp,C1,⟨ν,normal⟩,gen⟩:=at_every_nonzero_raw_singularity_all_nearby_samples_reach_two_oppositely_oriented_macroscopic_original_sheets s A.positive shr z nz (sing z sz) (n:=24) (by decide) η₀ good
  have aligns:=small.trans (min_le_left _ _) 
  have sη:σ≤η:=(small.trans (min_le_right _ _)).trans (min_le_left _ _)
  have sE:σ*E≤η/16:=by
    have h:σ*(16*E)≤η:=(le_div_iff₀ (by positivity)).mp ((small.trans (min_le_right _ _)).trans (min_le_right _ _))
    linarith only [h]
  obtain ⟨δ,δp,frames⟩:=align s normal finer A sing regular hits miss nz level flat Lp sp aligns (n:=24) (by decide) shr
  obtain ⟨B,_,control⟩:=cone s
  let R:=min (L/8) (‖z‖/(16*(Q+1)))
  have zn:=norm_pos_iff.mpr nz
  have Rp:0<R:=lt_min (by positivity) (div_pos zn (by positivity))
  refine ⟨R,Rp,?_⟩
  intro w sw close
  by_cases eq:w=z
  · exact Or.inl eq
  right
  by_contra! flatChord
  let d:=dist w z
  have dp:0<d:=dist_pos.mpr eq
  have dL:d<L/8:=close.trans_le (min_le_left _ _)
  have dz:d*(16*(Q+1))<‖z‖:=(lt_div_iff₀ (by positivity)).mp (close.trans_le (min_le_right _ _))
  let θ:=min (δ/4) (η*d/128)
  have θp:0<θ:=lt_min (by positivity) (by positivity)
  have ed:η*d≤d:=by nlinarith only [mul_le_mul_of_nonneg_right es dp.le,dp]
  have td:θ≤η*d/128:=min_le_right _ _
  have tδ:θ≤δ/4:=min_le_left _ _
  let limℓ:=min δ (η*d/(4*E))
  have limpos:0<limℓ:=lt_min δp (by positivity)
  obtain ⟨h,hp,pair⟩:=gen ν normal θ θp (C/limℓ)
  have zpoints:=sing z sz (ball z (min h θ)) (ball_mem_nhds _ (lt_min hp θp)) 0
  have wpoints:=sing w sw (ball w θ) (ball_mem_nhds _ θp) (2/(η*d))
  have tiny:∀ᶠ i in atTop,a i*B<‖z‖/4:=(tendsto_order.mp (show Tendsto (fun i=>a i*B) atTop (𝓝 0) by simpa using shr.mul_const B)).2 _ (by positivity)
  have impossible:∀ᶠ i in (l:Filter ℕ),False:=by
    filter_upwards [finer zpoints,finer wpoints,finer pair,frames,finer tiny] with i zp wp choose frame aB
    obtain ⟨p,pz,_⟩:=zp
    obtain ⟨x,xw,huge⟩:=wp
    obtain ⟨q,path,big,kp,G,_,_⟩:=choose p (ball_subset_ball (min_le_left _ _) pz)
    let ℓ:=C/κ i q
    have lp:0<ℓ:=div_pos (zero_lt_one.trans_le C1) kp
    have cap:ℓ<limℓ:= (div_lt_iff₀ kp).mpr (by have u: C<κ i q*limℓ:=(div_lt_iff₀ limpos).mp big; linarith only [u,mul_comm (κ i q) limℓ])
    have el: E*ℓ<η*d/4:=by
      have h:= (lt_div_iff₀ (by positivity:0<4*E)).mp (cap.trans_le (min_le_right _ _))
      linarith only [h]
    have qz:dist (X i q) z≤2*θ:=by linarith only [dist_triangle (X i q) (X i p) z,path.dist_le,(mem_ball.mp pz).le.trans (min_le_right h θ)]
    have near:dist (X i q) z≤δ:=by linarith only [qz,tδ,δp]
    have aligned:= (frame q lp (cap.trans_le (min_le_left _ _)) near G.first).2
    have nearx:dist (X i x) w<θ:=mem_ball.mp xw
    let d':=dist (X i x) (X i q)
    have lo:d≤dist (X i x) w+d'+dist (X i q) z:=by
      have t:=dist_triangle w (X i x) z
      rw [dist_comm w (X i x)] at t
      linarith only [t,dist_triangle (X i x) (X i q) z]
    have hi:d'≤dist (X i x) w+d+dist (X i q) z:=by
      have t:=dist_triangle (X i x) w (X i q)
      have v:=dist_triangle w z (X i q)
      rw [dist_comm z (X i q)] at v
      linarith only [t,v]
    have lower:d/2≤d':=by linarith only [lo,nearx,qz,td,ed,dp]
    have upper:d'<2*d:=by linarith only [hi,nearx,qz,td,ed,dp]
    have chord:=the_vertical_component_of_a_chord_in_an_aligned_graph_frame_is_stable_under_endpoint_errors G.first.T G.first.graph.orthogonal flat.1 (mul_nonneg sp.le Ep.le) aligned (X i x) w (X i q) z
    change |G.first.T (surfaceCartesianEquiv (X i x-X i q)) 2|≤2*(σ*E)*d+|inner ℝ (w-z) m|+dist (X i x) w+dist (X i q) z at chord
    have trueEq:surfaceCartesianEquiv (X i x-X i q)=Y i x-Y i q:=by simp only [X,Y,map_sub,map_smul,surfaceCartesian_toEuclidean]
    rw [trueEq] at chord
    change (η/16)*d≥ |inner ℝ (w-z) m| at flatChord
    have angle:|G.first.T (Y i x-Y i q) 2|≤η*d':=by
      nlinarith only [chord,flatChord,qz,nearx,td,mul_le_mul_of_nonneg_right sE dp.le,mul_le_mul_of_nonneg_left lower ep.le,mul_pos ep dp]
    have orig:‖z‖≤dist (X i x) w+d+‖X i x‖:=by
      have b:‖z‖≤dist z (X i x)+‖X i x‖:=by simpa only [dist_zero_right] using dist_triangle z (X i x) 0
      have tr:=dist_triangle (X i x) w z
      rw [dist_comm z (X i x)] at b
      linarith only [b,tr]
    have room:a i*B+Q*d'≤‖X i x‖:=by
      nlinarith only [orig,aB,dz,td,ed,nearx,dp,zn,mul_le_mul_of_nonneg_left upper.le qp.le,mul_nonneg qp.le dp.le]
    have thin:E*ℓ≤η*d':=by nlinarith only [el,mul_le_mul_of_nonneg_left lower ep.le,ep,dp,mul_pos ep dp]
    have cur:=control (a i) (A.positive i) q x G.first (by decide) lp sp.le sη (by linarith only [lower,dp]:0<d') (by linarith only [upper,dL,Lp]:2*d'<L) thin angle room
    change η*d'*κ i x<1 at cur
    have bigx:2<κ i x*(η*d):=(div_lt_iff₀ (mul_pos ep dp)).mp huge
    have xpos:0<κ i x:= (div_pos (by norm_num:0<(2:ℝ)) (mul_pos ep dp)).trans huge
    have monot:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lower ep.le) xpos.le
    nlinarith only [cur,bigx,monot]
  obtain ⟨i,absurd⟩:=impossible.exists
  exact absurd
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.near_every_nonzero_raw_singularity_on_a_true_flat_blowdown_level_the_entire_singular_set_obeys_a_fixed_double_cone
