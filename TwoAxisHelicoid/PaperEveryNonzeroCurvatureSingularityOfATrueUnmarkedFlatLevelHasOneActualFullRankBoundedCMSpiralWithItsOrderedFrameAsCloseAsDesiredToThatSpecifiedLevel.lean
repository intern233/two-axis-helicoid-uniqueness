import TwoAxisHelicoid.PaperEveryBoundedFullTurnGapFiberAtACapturedNonzeroOriginalCurvatureCoreHasOneTrueFiniteFiberRankIndependentOfTheRayRadiusAndStartingPhase
import TwoAxisHelicoid.PaperTheVerySameOrderedMaterialTurnGapAndOriginalFiniteRankCaptureAreAnAnchoredMacroscopicBlowupGraphInTheirActualOrderedFrame
import TwoAxisHelicoid.PaperTrueAnchoredBlowupGraphFramesAlignWithAnyFlatLevelWithoutUniquenessOfItsSingularities
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix Manifold
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold
theorem every_seed_near_a_genuine_nonzero_singularity_on_a_specified_flat_level_reaches_one_full_rank_bounded_original_spiral_whose_actual_ordered_frame_is_as_close_as_prescribed_to_that_level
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
    {n:ℕ}(turns:24≤n){ε:ℝ}(ep:0<ε):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let κ:=fun i=>surfaceCurvatureScale (fun w=>a i • s.position w)
    ∃σ R C D C₃ r₀ M:ℝ,0<σ ∧ σ≤ε ∧ 0<R ∧ 1≤C ∧ 8≤D ∧ 0<C₃ ∧ 0<r₀ ∧ 0<M ∧
      ∀θ>0,∀H:ℝ,∃h>0,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,X i p∈ball z h →
        ∃q:s.carrier,HasShortPhysicalPath (X i) p q θ ∧ H<κ i q ∧ 0<κ i q ∧ C/κ i q<r₀/2 ∧
        ∃w:OriginalCapturedSpiralGapWitness s (a i) q (C/κ i q) R n σ C D C₃,
          ‖graphFrameHorizontal w.band.frame m‖≤ε ∧ (∀v:E3,inner ℝ v m=0 → |w.band.frame (surfaceCartesianEquiv v) 2|≤ε*‖v‖) ∧
          let Z:=fun p=>w.band.frame (a i • s.position p-a i • s.position q)
          let u:=fun x:ℝ×ℝ=>w.band.u ((Real.log x.1:ℂ)+(x.2:ℂ)*I)
          let F:=fun x:ℝ×ℝ=>{b:ℝ|u (x.1,x.2+2*Real.pi)<b ∧ b<u x ∧ ∃v:s.carrier,Z v=otherHalfBandMap (x.1,x.2,b)}
          ∃m:ℕ,(m:ℝ)≤M ∧ ∀r∈Ioc ((3/4:ℝ)*(C/κ i q)) r₀,∀φ∈Ioo (w.graph.α+Real.pi/2) (w.graph.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi/2),
            (F (r,φ)).Finite ∧ Nat.card (F (r,φ))=m:=by
  intro X κ
  obtain ⟨τ,tp,_,align⟩:=all_original_anchored_macroscopic_graphs_have_the_same_horizontal_tangent_plane_at_every_nonzero_point_of_a_true_flat_level
  let K:ℝ:=4+2*Real.pi*(n:ℝ)
  have kp:0<K:=by dsimp [K];positivity
  have k1:1≤K:=by dsimp [K];nlinarith only [mul_nonneg Real.pi_pos.le (Nat.cast_nonneg n)]
  let η:=min τ (ε/K)
  obtain ⟨σ,R,C,D,C₃,r₀,M,sp,sη,rp,c1,d8,c3,rad,mp,cores⟩:=uniform_capture_of_all_material_in_a_fixed_window_of_a_true_spiral_forces_one_finite_original_fiber_rank_independent_of_radius_and_angle_across_the_whole_inner_macroscopic_annulus s A.positive shr z nz (sing z zs) turns (lt_min tp (div_pos ep kp))
  have small:σ≤τ:=sη.trans (min_le_left _ _)
  have wanted:σ*K≤ε:=(le_div_iff₀ kp).mp (sη.trans (min_le_right _ _))
  have se:σ≤ε:=(le_mul_of_one_le_right sp.le k1).trans wanted
  have dp:0<D:=by linarith
  obtain ⟨d,ds,aligned⟩:=align s normal finer A sing regular hits miss nz level flat (L:=R/(2*D)) (by positivity) sp small (n:=n) (by omega) shr
  refine ⟨σ,R,C,D,C₃,r₀,M,sp,se,rp,c1,d8,c3,rad,mp,?_⟩
  intro θ pos H
  obtain ⟨h,hp,all⟩:=cores (min θ (d/4)) (lt_min pos (by positivity)) (max H (C/d))
  refine ⟨min h (d/4),lt_min hp (by positivity),?_⟩
  filter_upwards [finer all,aligned] with i choose scale p near
  have near':dist (X i p) z < min h (d/4):=mem_ball.mp near
  obtain ⟨q,path,large,curv,thin,w,rank⟩:=choose p (mem_ball.mpr (near'.trans_le (min_le_left _ _)))
  have large':C/d<κ i q:=(le_max_right _ _).trans_lt large
  have core:C/κ i q<d:=(div_lt_iff₀ curv).mpr (by simpa only [mul_comm] using (div_lt_iff₀ ds).mp large')
  have close:dist (X i q) z≤d:=by linarith only [dist_triangle (X i q) (X i p) z,path.dist_le,min_le_right θ (d/4),near'.trans_le (min_le_right _ _),ds]
  obtain ⟨G,frame,_,_,_⟩:=every_captured_original_spiral_turn_gap_is_an_anchored_blowup_graph_with_exactly_its_ordered_frame_and_actual_material_parameterization s (A.positive i) w
  have al:=scale q (div_pos (zero_lt_one.trans_le c1) curv) core close G
  rw [frame] at al
  exact ⟨q,path.mono (min_le_left _ _),(le_max_left _ _).trans_lt large,curv,thin,w,al.1.trans wanted,
    fun v hv=>(al.2 v hv).trans (mul_le_mul_of_nonneg_right wanted (norm_nonneg _)),rank⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_seed_near_a_genuine_nonzero_singularity_on_a_specified_flat_level_reaches_one_full_rank_bounded_original_spiral_whose_actual_ordered_frame_is_as_close_as_prescribed_to_that_level
