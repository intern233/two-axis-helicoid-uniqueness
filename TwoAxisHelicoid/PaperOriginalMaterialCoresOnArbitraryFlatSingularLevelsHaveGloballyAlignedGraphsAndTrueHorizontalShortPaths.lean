import TwoAxisHelicoid.PaperTrueAnchoredBlowupGraphFramesAlignWithAnyFlatLevelWithoutUniquenessOfItsSingularities
import TwoAxisHelicoid.PaperTwoUnitVectorsWithSmallHorizontalComponentsInOneOrthogonalFrameHaveNearbyUnorientedNormals
import TwoAxisHelicoid.PaperAnAlignedAnchoredFrameControlsTheVerticalPartOfEveryNearbyOriginalPhysicalChord
import TwoAxisHelicoid.PaperAtEachSingularityAllNearbyHorizontalHighCurvatureCopiesHaveShortPhysicalPaths
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex Metric InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- Each material sample near a nonzero singular flat level reaches its own
true curvature core. Its many-turn graph has uniformly correctly oriented
tangent planes all the way down to the original curvature scale. The same
core reaches every nearby higher-curvature sample in a cone prescribed by
the true physical level direction, without graph-frame or axis assumptions. -/
theorem original_material_samples_on_any_flat_singular_level_reach_globally_aligned_multigraphs_and_all_true_equatorial_curvature_copies
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (sing:∀x∈S,∀V∈𝓝 x,∀K:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧ K<surfaceCurvatureScale (fun p=>a i • s.position p) q)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (miss:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {z m:E3}{c:ℝ}(nz:z≠0)(sz:z∈S)(level:inner ℝ z m=c)(flat:IsFlatBlowdownPlane A m c)(shr:Tendsto a atTop (𝓝 0))
    (n:ℕ)(turns:3≤n)(ε:ℝ)(ep:0<ε):
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let Y:=fun i (p:s.carrier)=>a i • s.position p
    let κ:=fun i=>surfaceCurvatureScale (Y i)
    ∃σ L b d r β:ℝ,0<σ ∧ σ≤1/1000 ∧ 0<L ∧ 0<b ∧ 0<d ∧ 0<r ∧ 0<β ∧
      ∀θ>0,∀K:ℝ,∃h>0,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,X i p∈ball z h →
        ∃q:s.carrier,∃G:OriginalAnchoredBlowupGraph (X i) (Y i) q (d/κ i q) L n σ b,
        HasShortPhysicalPath (X i) p q θ ∧ K<κ i q ∧ 0<κ i q ∧
        (∀v∈almostFlatLogRegion ((d/κ i q)/4) L G.α n,
          ‖N (coordinateToEuclidean (s.position (G.Ψ v)))-m‖<ε ∨ ‖N (coordinateToEuclidean (s.position (G.Ψ v)))+m‖<ε) ∧
        ∀w:s.carrier,κ i q≤κ i w → dist (X i w) (X i q)<r →
          |inner ℝ (X i w-X i q) m|≤β*dist (X i w) (X i q) → HasShortPhysicalPath (X i) q w θ:=by
  intro X Y κ
  obtain ⟨η,ηp,_,copies⟩:=marked_raw_samples_have_cores_joined_to_all_their_equatorial_high_curvature_copies
  obtain ⟨τ,tp,_,frames⟩:=all_original_anchored_macroscopic_graphs_have_the_same_horizontal_tangent_plane_at_every_nonzero_point_of_a_true_flat_level
  let E:=4+2*Real.pi*(n:ℝ)
  have e1:1≤E:=by dsimp [E];nlinarith only [mul_nonneg Real.pi_pos.le (Nat.cast_nonneg n : (0:ℝ)≤n)]
  have epos:0<E:=zero_lt_one.trans_le e1
  let σ:=min (min τ (1/1000:ℝ)) (min (η/(8*E)) (ε/(8*E)))
  have sp:0<σ:=lt_min (lt_min tp (by norm_num)) (lt_min (div_pos ηp (by positivity)) (div_pos ep (by positivity)))
  have t:σ≤τ:=(min_le_left _ _).trans (min_le_left _ _)
  have bnd:σ≤1/1000:=(min_le_left _ _).trans (min_le_right _ _)
  have a1:σ*(8*E)≤η:=(le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))
  have a2:σ*(8*E)≤ε:=(le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  have se:σ≤σ*E:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left e1 sp.le
  have ηs:σ≤η:=by nlinarith only [a1,se,sp]
  obtain ⟨L,b,d,r,Lp,bp,dp,rp,all⟩:=copies s A.positive shr z nz (sing z sz) turns sp bnd ηs
  obtain ⟨δ,δp,aligned⟩:=frames s normal finer A sing regular hits miss nz level flat Lp sp t (show 2≤n by omega) shr
  refine ⟨σ,L,b,d,r,η/4,sp,bnd,Lp,bp,dp,rp,by positivity,?_⟩
  intro θ θp K
  let u:=min θ (δ/4)
  have up:0<u:=lt_min θp (by positivity)
  obtain ⟨h,hp,choose⟩:=all u up (max K (d/δ))
  refine ⟨min h (δ/4),lt_min hp (by positivity),?_⟩
  filter_upwards [finer choose,aligned] with i select align
  intro p loc
  obtain ⟨q,G,pq,high,kp,join⟩:=select p (ball_subset_ball (min_le_left _ _) loc)
  have qn:dist (X i q) z≤δ:=by
    have distq:dist (X i q) (X i p)≤u:=pq.dist_le
    have near:=mem_ball.mp loc
    linarith only [dist_triangle (X i q) (X i p) z,distq,min_le_right h (δ/4),min_le_right θ (δ/4),near,δp]
  have scale:d/κ i q<δ:=(div_lt_iff₀ kp).mpr (((div_lt_iff₀ δp).mp ((le_max_right _ _).trans_lt high)).trans_eq (mul_comm (κ i q) δ))
  obtain ⟨head,vector⟩:=align q (div_pos dp kp) scale qn G
  refine ⟨q,G,pq.mono (min_le_left _ _),(le_max_left _ _).trans_lt high,kp,?_,?_⟩
  · intro v hv
    let nx:=N (coordinateToEuclidean (s.position (G.Ψ v)))
    have one:‖nx‖=1:=normal.unit _ ⟨G.Ψ v,rfl⟩
    have proj:‖graphFrameHorizontal G.T nx‖≤σ:=by
      apply le_of_sq_le_sq _ sp.le
      rw [Complex.sq_norm,Complex.normSq_apply]
      dsimp only [graphFrameHorizontal,nx]
      simpa only [sq] using original_anchored_log_graph_normal_has_small_horizontal_part rfl normal (A.positive i) G hv
    have close:=small_horizontal_parts_of_unit_vectors_in_the_same_frame_control_their_unoriented_distance G.T G.graph.orthogonal nx m one flat.1 sp.le (mul_nonneg sp.le epos.le) proj head
    have bound:2*(σ+σ*E)<ε:=by nlinarith only [a2,se,mul_pos sp epos]
    exact close.imp (fun k=>k.trans_lt bound) (fun k=>k.trans_lt bound)
  · intro w high' near foot
    let D:=dist (X i w) (X i q)
    have exactD:surfaceCartesianEquiv (X i w-X i q)=Y i w-Y i q:=by
      change surfaceCartesianEquiv (a i • coordinateToEuclidean (s.position w)-a i • coordinateToEuclidean (s.position q))=_
      rw [map_sub,map_smul,map_smul];rfl
    have err:=the_vertical_component_of_a_chord_in_an_aligned_graph_frame_is_stable_under_endpoint_errors G.T G.graph.orthogonal flat.1 (mul_nonneg sp.le epos.le) vector (X i w) (X i w) (X i q) (X i q)
    rw [exactD,dist_self,dist_self,add_zero,add_zero] at err
    have nd:0≤D:=dist_nonneg
    have ang:|G.T (Y i w-Y i q) 2|≤η*D:=by
      change |G.T (Y i w-Y i q) 2|≤2*(σ*E)*D+|inner ℝ (X i w-X i q) m| at err
      nlinarith only [err,foot,mul_le_mul_of_nonneg_right a1 nd,mul_nonneg ηp.le nd]
    exact (join w high' near ang).mono (min_le_left _ _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_material_samples_on_any_flat_singular_level_reach_globally_aligned_multigraphs_and_all_true_equatorial_curvature_copies
