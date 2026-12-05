import TwoAxisHelicoid.PaperTheGenuineSignedCMFrameOfAnyActualColumnPreservesTheClosedMinimalImmersionAndItsTrueGlobalNormalHasSignedOriginalVerticalComponent
import TwoAxisHelicoid.PaperInEveryGenuineSufficientlyThinCMColumnBandBothTheMainGraphAndEveryInterleavingOriginalGraphHaveTheRequiredUniformRadialLipschitzBounds
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
theorem a_global_orientation_of_the_original_unit_normal_is_up_along_the_entire_continuous_primary_colding_minicozzi_graph_and_nonzero_on_all_its_intermediate_sheets
    {M:Type*}[TopologicalSpace M](Y:M→Fin 3→ℝ)(emb:IsEmbedding Y)(n:M→E3)(nc:Continuous n)(normals:∀q,TubeUnitNormalAt Y q (n q))
    {lo hi α β:ℝ}{j:ℕ}{u:ℝ×ℝ→ℝ}{g:Fin j→ℝ×ℝ→ℝ}(S:OtherHalfOrderedSheets lo hi α β u g){η:ℝ}
    (primary:∀x∈Icc lo hi ×ˢ Icc α (β+2*Real.pi),|u x|<η ∧ ∃q:M,Y q=otherHalfBandMap (x.1,x.2,u x))
    (trans:∀q:M,∀r∈Icc lo hi,∀φ h:ℝ,|h|<η → Y q=otherHalfBandMap (r,φ,h) → n q 2≠0):
    ∃ν:M→E3,Continuous ν ∧ (∀q,TubeUnitNormalAt Y q (ν q)) ∧
      (∀x∈Icc lo hi ×ˢ Icc α (β+2*Real.pi),∀q:M,Y q=otherHalfBandMap (x.1,x.2,u x) → 0<ν q 2) ∧
      ∀t:Fin j,∀x∈otherHalfBandStrip lo hi α β,∀q:M,Y q=otherHalfBandMap (x.1,x.2,g t x) → ν q 2≠0:=by
  classical
  let K:=Icc lo hi ×ˢ Icc α (β+2*Real.pi)
  choose lift eq using fun x:K=>(primary x.val x.property).2
  have liftC:Continuous lift:=by
    apply emb.isInducing.continuous_iff.mpr
    have cu:Continuous (fun x:K=>u x.val):=continuousOn_iff_continuous_domRestrict.mp S.band.continuousU
    exact (otherHalfBandMap_continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk ((continuous_snd.comp continuous_subtype_val).prodMk cu))).congr (fun x=>(eq x).symm)
  let f:=fun x:K=>n (lift x) 2
  have fC:Continuous f:=(EuclideanSpace.proj 2).continuous.comp (nc.comp liftC)
  have ne(x:K):f x≠0:=trans _ _ x.property.1 _ _ (primary _ x.property).1 (eq x)
  let o:K:=⟨(lo,α),⟨le_rfl,S.band.radii.le⟩,le_rfl,by linarith only [S.band.angles,Real.pi_pos]⟩
  let _ : ContractibleSpace K:=(show Convex ℝ K from (convex_Icc _ _).prod (convex_Icc _ _)).contractibleSpace ⟨o.val,o.property⟩
  have same(x:K):0<f o*f x:=by
    have forbid(a b:K)(ha:f a<0)(hb:0<f b):False:=by
      obtain ⟨v,zero⟩:=intermediate_value_univ (f:=f) a b fC ⟨ha.le,hb.le⟩
      exact ne v zero
    rcases (ne o).lt_or_gt with left|right <;> rcases (ne x).lt_or_gt with low|high
    · exact mul_pos_of_neg_of_neg left low
    · exact (forbid _ _ left high).elim
    · exact (forbid _ _ low right).elim
    · exact mul_pos right high
  have gne(t:Fin j)(x:ℝ×ℝ)(hx:x∈otherHalfBandStrip lo hi α β)(q:M)(eqg:Y q=otherHalfBandMap (x.1,x.2,g t x)):n q 2≠0:=by
    have rr:x.1∈Icc lo hi:=⟨hx.1.1.le,hx.1.2.le⟩
    have bounds:=S.between t x hx
    have a:=abs_lt.mp (primary _ (show x∈K from ⟨rr,hx.2.1.le,by linarith only [hx.2.2,Real.pi_pos]⟩)).1
    have b:=abs_lt.mp (primary (x.1,x.2+2*Real.pi) ⟨rr,by linarith only [hx.2.1,Real.pi_pos],by linarith only [hx.2.2]⟩).1
    exact trans q _ rr _ _ (abs_lt.mpr ⟨b.1.trans bounds.1,bounds.2.trans a.2⟩) eqg
  rcases (ne o).lt_or_gt with neg|pos
  · refine ⟨fun q=> -n q,nc.neg,?_,?_,?_⟩
    · intro q
      obtain ⟨un,χ,reg,qs,orth⟩:=normals q
      exact ⟨(norm_neg _).trans un,χ,reg,qs,fun v=>by rw [inner_neg_left,orth,neg_zero]⟩
    · intro x hx p hp
      have equal:=emb.injective (hp.trans (eq ⟨x,hx⟩).symm)
      rw [equal]
      change 0< -f ⟨x,hx⟩
      exact neg_pos.mpr (neg_of_mul_pos_right (same ⟨x,hx⟩) neg.le)
    · intro t x hx p hp;exact neg_ne_zero.mpr (gne t x hx p hp)
  · refine ⟨n,nc,normals,?_,gne⟩
    intro x hx p hp
    rw [emb.injective (hp.trans (eq ⟨x,hx⟩).symm)]
    exact pos_of_mul_pos_right (same ⟨x,hx⟩) pos.le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_global_orientation_of_the_original_unit_normal_is_up_along_the_entire_continuous_primary_colding_minicozzi_graph_and_nonzero_on_all_its_intermediate_sheets
