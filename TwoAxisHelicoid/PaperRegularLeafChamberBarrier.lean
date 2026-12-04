import TwoAxisHelicoid.PaperLowLeafUniformPlanarSections
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- Near a regular point of the support of a one-sided leaf, each connected
set in its open-side complement has closure missing the support point.
A separate low graph is chosen below one point of each connected set. -/
theorem BlowdownRegularAtlas.low_leaf_seals_connected_complement_near_contact
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3}
    (A:BlowdownRegularAtlas s a l S L) {x p:E3} (reg:x∈L \ S) (ns:p∉S)
    (regular:∃ V∈𝓝 p,∃ B:ℝ,∀ᶠ j in atTop,∀ q:s.carrier,a j • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) q≤B)
    (hits:∀ y∈L,∀ V∈𝓝 y,∀ᶠ j in atTop,∃ q:s.carrier,a j • coordinateToEuclidean (s.position q)∈V)
    (outside:∀ y∉L,∃ V∈𝓝 y,∀ᶠ j in atTop,∀ q:s.carrier,a j • coordinateToEuclidean (s.position q)∉V)
    (P:E3→L[ℝ]ℂ) (T:E3→L[ℝ]ℝ) (split:∀ v:E3,‖v‖≤‖P v‖+|T v|)
    (side:∀ y∈A.leaf x,0<T y) (zero:T p=0) (contact:p∈closure (A.leaf x)) :
    ∃ U:Set E3,IsOpen U ∧ p∈U ∧ ∀ K:Set E3,K⊆U → IsPreconnected K →
      (∀ z∈K,0<T z) → Disjoint K (A.leaf x) → p∉closure K := by
  obtain ⟨η,ρ,δ,ep,rp,dp,slices⟩:=A.low_one_sided_leaf_uniform_planar_sections finer ns regular hits outside
  let U:=ball p η ∩ (P ⁻¹' ball (P p) (ρ/3))
  have op:IsOpen U:=isOpen_ball.inter (isOpen_ball.preimage P.continuous)
  have pu:p∈U:=⟨mem_ball_self ep,mem_ball_self (by positivity)⟩
  refine ⟨U,op,pu,?_⟩
  intro K subset conn positive disj near
  obtain ⟨v,vk⟩:=((closure_nonempty_iff).mp (show (closure K).Nonempty from ⟨p,near⟩))
  let bound:=min δ (T v/8)
  have bp:0<bound:=lt_min dp (div_pos (positive v vk) (by norm_num))
  have vo:IsOpen (U∩T ⁻¹' Iio bound):=op.inter (isOpen_Iio.preimage T.continuous)
  have vp:p∈U∩T ⁻¹' Iio bound:=⟨pu,by change T p<bound;rwa [zero]⟩
  obtain ⟨y,⟨yu,small⟩,yl⟩:=_root_.mem_closure_iff.mp contact _ vo vp
  change T y<bound at small
  have eqLeaf:A.leaf y=A.leaf x:=(A.leaf_eq_or_disjoint _ _).resolve_right
    (Set.not_disjoint_iff.mpr ⟨y,A.mem_leaf_self _,yl⟩)
  obtain ⟨f,cf,_,graph⟩:=slices y (A.leaf_subset_regular reg yl) yu.1 P T split
    (eqLeaf ▸ side) (small.trans_le (min_le_left _ _))
  have inB(z:U):P z.val∈ball (P y) ρ:=by
    have a:dist (P z.val) (P p)<ρ/3:=z.property.2
    have b:dist (P y) (P p)<ρ/3:=yu.2
    rw [dist_comm (P y) (P p)] at b
    exact (dist_triangle _ (P p) _).trans_lt (by linarith)
  let u(z:U):ball (P y) ρ:=⟨P z.val,inB z⟩
  have cu:Continuous u:=(P.continuous.comp continuous_subtype_val).subtype_mk _
  let h(z:U):=T z.val-T (f (u z))
  have ch:Continuous h:=(T.continuous.comp continuous_subtype_val).sub (T.continuous.comp (cf.comp cu))
  let K':Set U:=Subtype.val ⁻¹' K
  have im:Subtype.val '' K'=K:=by
    ext z
    constructor
    · rintro ⟨w,ww,rfl⟩;exact ww
    · intro zk;exact ⟨⟨z,subset zk⟩,zk,rfl⟩
  have connected:IsPreconnected K':=IsInducing.subtypeVal.isPreconnected_image.mp (im ▸ conn)
  let v':U:=⟨v,subset vk⟩
  let p':U:=⟨p,pu⟩
  have inClosure:p'∈closure K':=closure_subtype.mpr (by rwa [im])
  have hpos:0<h v':=by
    change 0<T v-T (f (u v'))
    have fh: T (f (u v'))≤8*T y:=(graph (u v')).2.2
    linarith [small.trans_le (min_le_right δ (T v/8))]
  have hn:h p'<0:=by
    change T p-T (f (u p'))<0
    rw [zero,zero_sub,neg_lt_zero]
    exact side _ (eqLeaf ▸ (graph (u p')).1)
  have lower:K'⊆{z:U|0≤h z}:=by
    intro z hz
    change 0≤h z
    by_contra! neg

    obtain ⟨w,win,same⟩:=connected.intermediate_value hz (show v'∈K' from vk) ch.continuousOn
      (show 0∈Icc (h z) (h v') from ⟨neg.le,hpos.le⟩)
    change h w=0 at same
    have height:T w.val=T (f (u w)):=sub_eq_zero.mp same
    have proj:P (f (u w))=P w.val:=(graph (u w)).2.1
    have bd:=split (w.val-f (u w))
    rw [map_sub,map_sub,height,proj,sub_self,sub_self,norm_zero,abs_zero,add_zero] at bd
    have same':w.val=f (u w):=sub_eq_zero.mp (norm_le_zero_iff.mp bd)
    exact Set.disjoint_left.mp disj win (same' ▸ (eqLeaf ▸ (graph (u w)).1))
  exact hn.not_ge (closure_minimal lower (isClosed_le continuous_const ch) inClosure)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.low_leaf_seals_connected_complement_near_contact
