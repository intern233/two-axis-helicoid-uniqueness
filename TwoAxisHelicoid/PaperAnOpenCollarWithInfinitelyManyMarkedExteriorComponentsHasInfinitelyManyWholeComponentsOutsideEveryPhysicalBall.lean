import TwoAxisHelicoid.PaperInfinitelyManyWholeProperSectionLinesForceDivergingCountsOnEveryExactSphere
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology

/-- Compactness of an exact spatial sphere bounds the collar components
which can return to the omitted part of a physical section. All remaining
marked exterior components are entire components of that section. -/
theorem infinitely_many_marked_components_in_an_open_end_give_infinitely_many_whole_components_outside_each_ball
    {A L:Type*}[TopologicalSpace A][TopologicalSpace L]
    (f:A→L)(emb:IsOpenEmbedding f)(X:L→E3)(proper:IsProperMap X)
    {D:ℝ}(outer:∀p:L,D<‖X p‖→p∈range f)
    (op:∀p:A,IsOpen (connectedComponent p))(mark:Set A)
    (many:∀R:ℝ,(connectedComponent '' {p:A|p∈mark ∧ R<‖X (f p)‖}).Infinite)
    (B:ℝ):
    {C:Set L|∃p∈mark,C=connectedComponent (f p) ∧ C=f '' connectedComponent p ∧ ∀q∈C,B<‖X q‖}.Infinite:=by
  classical
  let b:=max D B+1
  have db:D<b:=(le_max_left D B).trans_lt (lt_add_one _)
  have bb:B<b:=(le_max_right D B).trans_lt (lt_add_one _)
  let K:=X ⁻¹' sphere (0:E3) b
  have sub:K⊆range f:=fun p hp=>outer p (db.trans_eq (mem_sphere_zero_iff_norm.mp hp).symm)
  have ck:IsCompact (f ⁻¹' K):=by
    rw [emb.isEmbedding.isCompact_iff,image_preimage_eq_of_subset sub]
    exact proper.isCompact_preimage (isCompact_sphere _ _)
  have bad:=a_compact_set_meets_only_finitely_many_open_connected_components _ ck op
  have surviving:=(many b).sdiff bad
  let rad:=fun p:A=>‖X (f p)‖
  have cr:Continuous rad:=(proper.continuous.comp emb.continuous).norm
  apply (surviving.image (show Injective (fun C:Set A=>f '' C) from emb.injective.image_injective).injOn).mono
  rintro _ ⟨C,⟨⟨p,⟨mp,high⟩,rfl⟩,good⟩,rfl⟩
  let C:=connectedComponent p
  have exterior(q:A)(hq:q∈C):b<rad q:=by
    by_contra! low
    obtain ⟨z,zc,zb⟩:=isPreconnected_connectedComponent.intermediate_value hq mem_connectedComponent cr.continuousOn
      (show b∈Icc (rad q) (rad p) from ⟨low,high.le⟩)
    exact good ⟨z,mem_sphere_zero_iff_norm.mpr zb,(connectedComponent_eq zc).symm⟩
  have far:f '' C⊆{p:L|b≤‖X p‖}:=by
    rintro _ ⟨q,qc,rfl⟩
    exact (exterior q qc).le
  have cl:IsClosed (f '' C):=by
    apply closure_subset_iff_isClosed.mp
    intro z hz
    have lim:=closure_minimal far (isClosed_le continuous_const proper.continuous.norm) hz
    obtain ⟨q,rfl⟩:=outer z (db.trans_le lim)
    have inC:q∈closure C:=by
      rw [emb.isEmbedding.closure_eq_preimage_closure_image]
      exact hz
    exact ⟨q,isClosed_connectedComponent.closure_subset inC,rfl⟩
  have co:IsClopen (f '' C):=⟨cl,emb.isOpenMap _ (op p)⟩
  have eq:f '' C=connectedComponent (f p):=Subset.antisymm
    (fun z hz=>by obtain ⟨q,qc,rfl⟩:=hz;exact emb.continuous.mapsTo_connectedComponent p qc)
    (co.connectedComponent_subset ⟨p,mem_connectedComponent,rfl⟩)
  exact ⟨p,mp,eq,rfl,fun q hq=>bb.trans_le (far hq)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.infinitely_many_marked_components_in_an_open_end_give_infinitely_many_whole_components_outside_each_ball

