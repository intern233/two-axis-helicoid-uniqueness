import TwoAxisHelicoid.PaperEveryNonzeroCurvatureSingularityOfATrueUnmarkedFlatLevelHasOneActualFullRankBoundedCMSpiralWithItsOrderedFrameAsCloseAsDesiredToThatSpecifiedLevel
import TwoAxisHelicoid.PaperEveryPointOfAnAlignedOriginalAnchoredSpiralAboveItsInnerRadiusHasQuantitativeTrueHeightAndSpatialDistanceRelativeToItsOwnActualCurvatureCenter
import TwoAxisHelicoid.PaperEveryAnnulusAboutANonzeroFlatLevelSingularityHasProportionalPhysicalBallsOfUniformTransversalityAroundEverySufficientlyEquatorialPointMeasuredFromAnyNearbyCore
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Matrix Topology RealInnerProductSpace
theorem at_every_sufficiently_small_prescribed_positive_radius_near_any_actual_nonzero_singularity_one_uniform_full_fiber_rank_bound_and_proportional_true_transverse_buffers_hold_on_the_complete_original_turn
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(shr:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (sing:∀z∈S,∀V∈𝓝 z,∀K:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      K<surfaceCurvatureScale (fun w=>a i • s.position w) p)
    (regular:∀z∉S,∃V∈𝓝 z,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun w=>a i • s.position w) p≤B)
    (hits:∀z∈L,∀V∈𝓝 z,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (miss:∀z∉L,∃V∈𝓝 z,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {z m:E3}{c:ℝ}(nz:z≠0)(zs:z∈S)(level:inner ℝ z m=c)(flat:IsFlatBlowdownPlane A m c)
    {n:ℕ}(turns:24≤n):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let κ:=fun i=>surfaceCurvatureScale (fun w=>a i • s.position w)
    ∃η σ R C D C₃ rMax M:ℝ,0<η ∧ η≤1/64 ∧ 0<σ ∧ 0<R ∧ 1≤C ∧ 8≤D ∧ 0<C₃ ∧
      0<rMax ∧ rMax<R/(2*D) ∧ 0<M ∧ ∀r∈Ioc (0:ℝ) rMax,∀θ>0,∀H:ℝ,∃h>0,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,X i p∈ball z h →
        ∃q:s.carrier,HasShortPhysicalPath (X i) p q θ ∧ H<κ i q ∧ 0<κ i q ∧ C/κ i q<r ∧
        ∃w:OriginalCapturedSpiralGapWitness s (a i) q (C/κ i q) R n σ C D C₃,
          ‖graphFrameHorizontal w.band.frame m‖≤η/32 ∧
          (∀ξ∈almostFlatLogRegion ((C/κ i q)/4) (R/(2*D)) w.graph.α n,ξ.re=Real.log r →
            |w.band.u ξ|≤η*r/8 ∧ ∀v:s.carrier,dist (X i v) (X i (w.graph.Ψ ξ))≤8*η*r →
              1/2≤|inner ℝ m (N (coordinateToEuclidean (s.position v)))| ∧ dist (X i v) z*κ i v≤96) ∧
          let Z:=fun p=>w.band.frame (a i • s.position p-a i • s.position q)
          let u:=fun x:ℝ×ℝ=>w.band.u ((Real.log x.1:ℂ)+(x.2:ℂ)*I)
          let F:=fun x:ℝ×ℝ=>{b:ℝ|u (x.1,x.2+2*Real.pi)<b ∧ b<u x ∧ ∃v:s.carrier,Z v=otherHalfBandMap (x.1,x.2,b)}
          ∃m:ℕ,(m:ℝ)≤M ∧ ∀φ∈Ioo (w.graph.α+Real.pi/2) (w.graph.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi/2),
            (F (r,φ)).Finite ∧ Nat.card (F (r,φ))=m:=by
  intro X κ
  obtain ⟨η,ep,es,wedge⟩:=at_every_nonzero_flat_level_singularity_all_nearly_equatorial_pointed_annuli_have_one_proportional_physical_buffer_of_uniform_original_transversality s normal finer shr A sing regular hits miss
  obtain ⟨σ,R,C,D,C₃,r₀,M,sp,small,rp,c1,d8,c3,rad,mp,cores⟩:=every_seed_near_a_genuine_nonzero_singularity_on_a_specified_flat_level_reaches_one_full_rank_bounded_original_spiral_whose_actual_ordered_frame_is_as_close_as_prescribed_to_that_level s normal finer shr A sing regular hits miss nz zs level flat turns (show 0<η/32 by positivity)
  have dp:0<D:=by linarith
  let rMax:=min (min r₀ (R/(4*D))) (‖z‖/32)
  have zn:=norm_pos_iff.mpr nz
  have maxPos:0<rMax:=lt_min (lt_min rad (by positivity)) (by positivity)
  have maxOuter:rMax<R/(2*D):=by
    have cap:rMax≤R/(4*D):=(min_le_left _ _).trans (min_le_right _ _)
    exact cap.trans_lt (div_lt_div_of_pos_left rp (by positivity) (by linarith))
  refine ⟨η,σ,R,C,D,C₃,rMax,M,ep,es,sp,rp,c1,d8,c3,maxPos,maxOuter,mp,?_⟩
  intro r interval θ tp H
  have pos:0<r:=interval.1
  have r₁:r≤r₀:=interval.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have width:r<R/(2*D):=interval.2.trans_lt maxOuter
  have limit:r≤‖z‖/32:=interval.2.trans (min_le_right _ _)
  have room:3*r<‖z‖/4:=by linarith only [limit,zn]
  have all:=wedge zs nz (level ▸ flat) r pos room
  let K:=4+σ*(2*Real.pi*(n:ℝ))
  have Kp:0<K:=by dsimp [K];positivity
  let d:=min (r/2) ((η*r/32)/K)
  have dp':0<d:=lt_min (by positivity) (by positivity)
  obtain ⟨h,hp,pick⟩:=cores (min θ (η*r/3)) (lt_min tp (by positivity)) (max H (C/d))
  refine ⟨min h (η*r/3),lt_min hp (by positivity),?_⟩
  filter_upwards [pick,all] with i select buffer p near
  have near':dist (X i p) z < min h (η*r/3):=mem_ball.mp near
  obtain ⟨q,path,large,curv,_,w,aligned,_,rank⟩:=select p (mem_ball.mpr (near'.trans_le (min_le_left _ _)))
  let ℓ:=C/κ i q
  have lp:0<ℓ:=div_pos (zero_lt_one.trans_le c1) curv
  have thin:ℓ<d:=by apply (div_lt_iff₀ curv).mpr;simpa only [mul_comm] using (div_lt_iff₀ dp').mp ((le_max_right _ _).trans_lt large)
  have lr:ℓ<r:=(thin.trans_le (min_le_left _ _)).trans (half_lt_self pos)
  have fitted:ℓ*K<η*r/32:=(lt_div_iff₀ Kp).mp (thin.trans_le (min_le_right _ _))
  have close:dist (X i q) z≤η*r:=by linarith only [dist_triangle (X i q) (X i p) z,path.dist_le,min_le_right θ (η*r/3),near'.trans_le (min_le_right _ _),mul_pos ep pos]
  obtain ⟨G,frame,psi,u,alpha⟩:=every_captured_original_spiral_turn_gap_is_an_anchored_blowup_graph_with_exactly_its_ordered_frame_and_actual_material_parameterization s (A.positive i) w
  have aligned':‖graphFrameHorizontal G.T m‖≤η/32:=frame ▸ aligned
  refine ⟨q,path.mono (min_le_left _ _),(le_max_left _ _).trans_lt large,curv,lr,w,aligned,?_,?_⟩
  · intro ξ hw re
    have hw':ξ∈almostFlatLogRegion (ℓ/4) (R/(2*D)) G.α n:=by simpa only [alpha] using hw
    have log:Real.log ℓ≤ξ.re:=by rw [re];exact (Real.log_lt_log lp lr).le
    have radEq:Real.exp ξ.re=r:=by rw [re,Real.exp_log pos]
    have ht:=G.height_le_of_inner_anchor (fun p=>by rw [map_smul]) lp (lr.trans width) sp.le hw' log
    have geo:=every_point_of_an_aligned_original_anchored_spiral_has_true_height_bounded_by_its_polar_radius_times_the_total_tilt_plus_the_anchoring_error G lp (lr.trans width) sp.le flat.1 aligned' hw' log
    simp only [radEq,u,psi] at ht geo
    have old:3*ℓ+σ*(2*Real.pi*(n:ℝ)*ℓ+r)≤η*r/8:=by
      change ℓ*(4+σ*(2*Real.pi*(n:ℝ)))<η*r/32 at fitted
      nlinarith only [fitted,mul_le_mul_of_nonneg_right small pos.le,lp,mul_pos ep pos]
    refine ⟨ht.trans old,?_⟩
    intro v nearV
    apply buffer (X i q) (X i (w.graph.Ψ ξ)) close
    · rw [dist_eq_norm];exact geo.2.2.1
    · rw [dist_eq_norm]
      exact geo.2.2.2.1.trans (by nlinarith only [old,mul_le_mul_of_nonneg_right es pos.le,pos])
    · exact geo.2.2.2.2.trans (by nlinarith only [old,mul_pos ep pos])
    · exact nearV
  · obtain ⟨j,jm,ranks⟩:=rank
    exact ⟨j,jm,ranks r ⟨by change (3/4:ℝ)*ℓ<r;linarith only [lp,lr],r₁⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_every_sufficiently_small_prescribed_positive_radius_near_any_actual_nonzero_singularity_one_uniform_full_fiber_rank_bound_and_proportional_true_transverse_buffers_hold_on_the_complete_original_turn
