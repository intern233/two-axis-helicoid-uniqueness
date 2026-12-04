import TwoAxisHelicoid.PaperSingularPlaqueSeparatingCoordinates
import TwoAxisHelicoid.PaperFilledConnectedPieceClosureSigns
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Bundle Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- Around every nonzero singular center there is a common spatial ball
in which the ambient closure of *every* connected piece of *any* filled
regular leaf touches at most two singular centers. This includes recurrent
leaves. Neither intrinsic incompleteness nor any local finiteness of
the full singular set is an input. -/
theorem raw_filled_connected_piece_has_at_most_two_local_singular_limits
    (s:PaperSurface) (a:ℕ→ℝ) (shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V)
    {o:E3} (so:o∈S) (oz:o≠0) :
    ∃ ρ:ℝ,0<ρ ∧ ∀ (x:E3) (reg:x∈L \ S),
      letI:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
      ∀ K:Set (RemovableLeafPoint (A.leaf x) S),IsPreconnected K → RemovableLeafPoint.position '' K ⊆ ball o ρ →
        ∃ v w:E3,(closure (RemovableLeafPoint.position '' K) ∩ S) ∩ ball o ρ ⊆ {v,w} := by
  obtain ⟨c,α,cp,_,graphs⟩:=raw_singular_graphs_with_uniform_forbidden_balls s a shrinks finer A blowup regular hits outside
  obtain ⟨R,Q,lo,_,_⟩:=graphs o so oz
  have op:=norm_pos_iff.mpr oz
  have rp:0<R:=(mul_pos cp op).trans_le lo
  let d:=c*(‖o‖/2)
  have dp:0<d:=mul_pos cp (half_pos op)
  obtain ⟨f,kernel⟩:=Q.exists_tangent_normal_coordinate rp
  have normal (v) (h:v∈(fderiv ℝ Q.position 0).range):f (coordinateToEuclidean v)=0:=by
    apply (kernel _).mpr
    simpa only [surfaceCartesian_toEuclidean] using h
  obtain ⟨t,C,tp,Cp,sec⟩:=raw_singular_pair_distance_controlled_by_tangent_normal s a shrinks finer A blowup regular hits outside oz rp Q f kernel
  obtain ⟨k,kp,ordered⟩:=raw_singular_plaque_orders_nearby_centers finer A regular rp dp Q f normal tp Cp sec
  obtain ⟨u,up,large⟩:=Metric.mem_nhds_iff.mp ((continuous_norm.tendsto o).eventually (isOpen_Ioi.mem_nhds (half_lt_self op)))
  let ρ:=min (min t k) u
  have pr:0<ρ:=lt_min (lt_min tp kp) up
  have sub:ball o ρ⊆ball o k:=ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
  have sub':ball o ρ⊆ball o t:=ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  refine ⟨ρ,pr,?_⟩
  intro x reg
  let _:=(A.removableLeafChartCore finer regular reg).toTopologicalSpace
  intro K conn inside
  let D:=(closure (RemovableLeafPoint.position '' K) ∩ S) ∩ ball o ρ
  have inj:Set.InjOn f D:=by
    intro p hp q hq eq
    have h:=sec q ⟨hq.1.2,sub' hq.2⟩ p ⟨hp.1.2,sub' hp.2⟩
    rw [map_sub,eq,sub_self,abs_zero,mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  apply pair_cover_of_no_middle_coordinate D f inj
  intro p hp b hb q hq pb bq
  have bn:‖o‖/2<‖b‖:=large (ball_subset_ball (min_le_right _ _) hb.2)
  obtain ⟨r,P,lo',_,_⟩:=graphs b hb.1.2 (norm_pos_iff.mp ((half_pos op).trans bn))
  have rad:d≤r:=(mul_le_mul_of_nonneg_left bn.le cp.le).trans lo'
  obtain ⟨span,sg⟩:=ordered _ ⟨hb.1.2,sub hb.2⟩ r rad P
  have hs:=A.filled_connected_closure_does_not_straddle finer regular reg P K (ball o ρ) conn isOpen_ball inside
    (fun z hz=>span (sub hz)) p ⟨hp.1.1,hp.2⟩ q ⟨hq.1.1,hq.2⟩
  have pe:=sg p ⟨hp.1.2,sub hp.2⟩ (fun ne=>pb.ne (congrArg f ne))
  have qe:=sg q ⟨hq.1.2,sub hq.2⟩ (fun ne=>bq.ne' (congrArg f ne))
  let h:=f (coordinateToEuclidean (P.frame ![0,0,1]))
  have neg:h*P.heightGap p<0:=(mul_pos_iff.mp pe).resolve_left (fun v=>(sub_neg.mpr pb).not_gt v.1) |>.2
  have pos:0<h*P.heightGap q:=(mul_pos_iff.mp qe).resolve_right (fun v=>(sub_pos.mpr bq).not_gt v.1) |>.2
  have bad:=mul_neg_of_neg_of_pos neg pos
  nlinarith only [bad,mul_nonneg (sq_nonneg h) hs]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_filled_connected_piece_has_at_most_two_local_singular_limits
