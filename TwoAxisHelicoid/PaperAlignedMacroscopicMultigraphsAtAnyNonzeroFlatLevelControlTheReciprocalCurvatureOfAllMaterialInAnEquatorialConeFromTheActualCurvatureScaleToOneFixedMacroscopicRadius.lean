import TwoAxisHelicoid.PaperTrueAnchoredBlowupGraphFramesAlignWithAnyFlatLevelWithoutUniquenessOfItsSingularities
import TwoAxisHelicoid.PaperAnyNearlyHorizontalIntermediateChordInAnAnchoredGraphFrameHasControlledCurvature
import TwoAxisHelicoid.PaperAnAlignedAnchoredFrameControlsTheVerticalPartOfEveryNearbyOriginalPhysicalChord
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- On every intermediate radius of the same original macroscopic CM graph, all material
in an equatorial cone about the *actual* flat-level normal has a reciprocal curvature
bound. The inner cutoff is only a fixed multiple of the moving inner graph radius. -/
theorem all_original_material_in_the_true_equatorial_cone_of_a_macroscopic_curvature_core_has_reciprocal_curvature_control_down_to_the_inner_graph_scale :
    ∃γ>0,∀k:ℕ,2≤k → ∃τ>0,∀(s:PaperSurface){N:E3→E3},IsGeometricUnitNormalField s.image N →
    ∀{a:ℕ→ℝ}{l:Ultrafilter ℕ},(l:Filter ℕ)≤atTop → Tendsto a atTop (𝓝 0) →
    ∀{S P:Set E3}(A:BlowdownRegularAtlas s a l S P),
    (∀x∈S,∀V∈𝓝 x,∀K:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧ K<surfaceCurvatureScale (fun p=>a i • s.position p) q) →
    (∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a i • s.position q) p≤B) →
    (∀x∈P,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V) →
    (∀x∉P,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V) →
    ∀{z n:E3}{c:ℝ},z≠0 → inner ℝ z n=c → IsFlatBlowdownPlane A n c →
    ∀{L σ:ℝ},0<L → 0<σ → σ≤τ →
    let X:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    let Y:=fun i (p:s.carrier)=>a i • s.position p
    ∃D>0,∃r>0,∀ᶠ i in (l:Filter ℕ),∀q:s.carrier,dist (X i q) z<r →
      ∀{ℓ b:ℝ},0<ℓ → ∀(_G:OriginalAnchoredBlowupGraph (X i) (Y i) q ℓ L k σ b),
      ∀p:s.carrier,D*ℓ≤dist (X i p) (X i q) → dist (X i p) (X i q)<r →
      |inner ℝ (X i p-X i q) n|≤γ*dist (X i p) (X i q) →
      γ*dist (X i p) (X i q)*surfaceCurvatureScale (Y i) p<1:=by
  obtain ⟨η,Q,ep,es,qp,cones⟩:=any_nearly_horizontal_intermediate_original_chord_has_controlled_curvature
  obtain ⟨τ,tp,_,frames⟩:=all_original_anchored_macroscopic_graphs_have_the_same_horizontal_tangent_plane_at_every_nonzero_point_of_a_true_flat_level
  refine ⟨η/4,by positivity,?_⟩
  intro k turns
  let E:=4+2*Real.pi*(k:ℝ)
  have e1:1≤E:=by dsimp only [E];nlinarith only [mul_nonneg Real.pi_pos.le (Nat.cast_nonneg k : (0:ℝ)≤k)]
  have ee:0<E:=zero_lt_one.trans_le e1
  refine ⟨min τ (min η (η/(4*E))),lt_min tp (lt_min ep (div_pos ep (by positivity))),?_⟩
  intro s N norm a l finer shr S P A sing regular hits miss z n c nz level flat L σ lp sp small X Y
  have σt:σ≤τ:=small.trans (min_le_left _ _)
  have ση:σ≤η:=(small.trans (min_le_right _ _)).trans (min_le_left _ _)
  have σE:σ*(4*E)≤η:=(le_div_iff₀ (by positivity)).mp ((small.trans (min_le_right _ _)).trans (min_le_right _ _))
  obtain ⟨δ,dp,aligned⟩:=frames s norm finer A sing regular hits miss nz level flat lp sp σt turns shr
  obtain ⟨B,_,estimate⟩:=cones s
  let D:=E/η
  have Dp:0<D:=div_pos ee ep
  have D1:1≤D:=(le_div_iff₀ ep).mpr (by linarith only [es,e1])
  let r:=min δ (min (L/4) (‖z‖/(8*(Q+1))))
  have rp:0<r:=lt_min dp (lt_min (by positivity) (div_pos (norm_pos_iff.mpr nz) (by positivity)))
  have rd:r≤δ:=min_le_left _ _
  have rL:r≤L/4:=(min_le_right _ _).trans (min_le_left _ _)
  have bound:r*(8*(Q+1))≤‖z‖:=(le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  have tiny:∀ᶠ i in (l:Filter ℕ),a i*B<r:=finer ((shr.mul_const B).eventually_lt_const (by simpa only [zero_mul] using rp))
  refine ⟨D,Dp,r,rp,?_⟩
  filter_upwards [aligned,tiny] with i frame ai q close ℓ b pos G p inside outer cone
  let d:=dist (X i p) (X i q)
  have dpos:0<d:=(mul_pos Dp pos).trans_le inside
  have ld:ℓ≤d:=((le_mul_of_one_le_left pos.le D1).trans inside)
  have exactD:D*η=E:=div_mul_cancel₀ _ ep.ne'
  have innerBound:E*ℓ≤η*d:=by
    calc E*ℓ=(D*ℓ)*η:=by rw [←exactD];ring
         _≤d*η:=mul_le_mul_of_nonneg_right inside ep.le
         _=η*d:=mul_comm _ _
  obtain ⟨_,vec⟩:=frame q pos (ld.trans_lt (outer.trans_le rd)) (close.le.trans rd) G
  have angle:=the_vertical_component_of_a_chord_in_an_aligned_graph_frame_is_stable_under_endpoint_errors G.T G.graph.orthogonal flat.1 (mul_nonneg sp.le ee.le) vec (X i p) (X i p) (X i q) (X i q)
  have id:surfaceCartesianEquiv (X i p-X i q)=Y i p-Y i q:=by
    change surfaceCartesianEquiv (a i • coordinateToEuclidean (s.position p)-a i • coordinateToEuclidean (s.position q))=_
    rw [map_sub,map_smul,map_smul];rfl
  rw [id,dist_self,dist_self,add_zero,add_zero] at angle
  change |G.T (Y i p-Y i q) 2|≤2*(σ*E)*d+|inner ℝ (X i p-X i q) n| at angle
  have trueAngle:|G.T (Y i p-Y i q) 2|≤η*d:=by
    nlinarith only [angle,cone,mul_le_mul_of_nonneg_right σE dpos.le,mul_nonneg ep.le dpos.le]
  have room:a i*B+Q*d≤‖X i p‖:=by
    have tri:=dist_triangle z (X i p) 0
    rw [dist_zero_right,dist_zero_right,dist_comm z (X i p)] at tri
    have pc:=dist_triangle (X i p) (X i q) z
    nlinarith only [tri,pc,close,outer,ai,bound,mul_le_mul_of_nonneg_left outer.le qp.le,mul_nonneg rp.le qp.le,rp]
  have val:=estimate (a i) (A.positive i) q p G turns pos sp.le ση dpos (by linarith only [outer,rL,lp]:2*d<L) innerBound trueAngle room
  apply lt_of_le_of_lt _ val
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith:η/4≤η) dpos.le) (surfaceCurvatureScale_nonnegative _ _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_original_material_in_the_true_equatorial_cone_of_a_macroscopic_curvature_core_has_reciprocal_curvature_control_down_to_the_inner_graph_scale

