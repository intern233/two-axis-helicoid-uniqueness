import TwoAxisHelicoid.PaperAnActualRankedCapturedSpiralWithAnAlignedFrameAndTransverseBuffersProducesAGenuineNonzeroMaterialReturnOnTheExactPrescribedTrueRoundCircleWithUniformFullRank
import TwoAxisHelicoid.PaperAtEverySmallerPrescribedMacroscopicRadiusTheSameUniformRankBoundForAnActualOrderedFlatLevelSpiralPersistsAlongTheWholeOriginalTurnAndItsProportionalTrueTransverseBuffer
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace Matrix
open scoped Matrix Topology RealInnerProductSpace unitInterval
theorem about_each_specified_nonzero_flat_level_singularity_all_sufficiently_small_prescribed_exact_true_round_circles_have_actual_material_lifts_returning_positively_with_their_full_open_fiber_ranks_bounded_by_one_radius_independent_constant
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
:
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let P:=concentrationPlaneProjection flat.1
    let π:=fun x:E3=>x-inner ℝ x m • m
    ∃rMax M:ℝ,0<rMax ∧ 0<M ∧ ∀r∈Ioc (0:ℝ) rMax,∀ᶠ i in (l:Filter ℕ),
      ∃κ:C(unitInterval,s.carrier),P (X i (κ 1))=P (X i (κ 0)) ∧ (∀t:unitInterval,dist (P (X i (κ t))) (P z)=r) ∧
        inner ℝ (X i (κ 0)) m < inner ℝ (X i (κ 1)) m ∧
        let E:={h:ℝ|h∈Ioo (inner ℝ (X i (κ 0)) m) (inner ℝ (X i (κ 1)) m) ∧ π (X i (κ 0))+h • m∈range (X i)}
        E.Finite ∧ (Nat.card E:ℝ)≤M:=by
  intro X P π
  obtain ⟨η,slope,R,C,D,C₃,rMax,M,ep,es,_,_,_,_,_,maxPos,maxWidth,mp,all⟩:=at_every_sufficiently_small_prescribed_positive_radius_near_any_actual_nonzero_singularity_one_uniform_full_fiber_rank_bound_and_proportional_true_transverse_buffers_hold_on_the_complete_original_turn s normal finer shr A sing regular hits miss nz zs level flat (n:=24) (by decide)
  refine ⟨rMax,M,maxPos,mp,?_⟩
  intro r rr
  have rp:=rr.1
  let d:=η*r/128
  have dp:0<d:=by dsimp [d];positivity
  obtain ⟨h,hp,choose⟩:=all r rr d dp 0
  have picked:=finer (sing z zs (ball z (min h d)) (ball_mem_nhds _ (lt_min hp dp)) 0)
  filter_upwards [choose,picked] with i material ⟨seed,near,_⟩
  have seedZ:dist (X i seed) z < min h d:=mem_ball.mp near
  obtain ⟨q,path,_,kp,thin,w,frame,buffer,rank⟩:=material seed (mem_ball.mpr (seedZ.trans_le (min_le_left _ _)))
  obtain ⟨j,jm,rank'⟩:=rank
  have core:dist (X i q) z≤η*r/32:=by
    have gap:=path.dist_le
    change dist (X i q) (X i seed)≤η*r/128 at gap
    change dist (X i seed) z < min h (η*r/128) at seedZ
    linarith only [dist_triangle (X i q) (X i seed) z,gap,seedZ.trans_le (min_le_right _ _),mul_pos ep rp]
  have pc:dist (P (X i q)) (P z)≤η*r/32:=by
    rw [dist_eq_norm,←P.map_sub]
    exact ((concentrationPlaneProjection_properties flat.1).2.2.1 _).trans ((dist_eq_norm (X i q) z) ▸ core)
  let φ:=w.graph.α+Real.pi
  have middle:φ∈Ioo (w.graph.α+Real.pi/2) (w.graph.α+2*Real.pi*((24-1:ℕ):ℝ)-Real.pi/2):=by
    constructor <;> dsimp [φ] <;> norm_num <;> linarith only [Real.pi_pos]
  obtain ⟨fi,card⟩:=rank' φ middle
  have first:w.graph.α<φ:=by dsimp [φ];linarith only [Real.pi_pos]
  have last:φ+2*Real.pi<w.graph.α+2*Real.pi*(24:ℕ):=by dsimp [φ];linarith only [Real.pi_pos]
  obtain ⟨κ,cl,circle,above,finite,number⟩:=an_actual_ranked_buffered_original_spiral_turn_and_its_own_material_closing_arc_have_a_radially_normalized_material_lift_on_the_exact_prescribed_true_round_circle_with_a_nonzero_return_of_at_most_the_original_rank s normal (A.positive i) flat.1 w rp thin (rr.2.trans_lt maxWidth) ep es frame first last (P z) pc
    (fun u hu re=>⟨(buffer u hu re).1,fun v near'=>( (buffer u hu re).2 v near').1⟩) fi
  refine ⟨κ,cl,circle,above,finite,?_⟩
  exact (Nat.cast_le.mpr (number.trans_eq card)).trans jm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.about_each_specified_nonzero_flat_level_singularity_all_sufficiently_small_prescribed_exact_true_round_circles_have_actual_material_lifts_returning_positively_with_their_full_open_fiber_ranks_bounded_by_one_radius_independent_constant
