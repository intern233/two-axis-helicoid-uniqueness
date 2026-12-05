import TwoAxisHelicoid.PaperOnOneProperRegularPlaneSectionDistinctBoundedWitnessesWithACommonTrueConjugateValueForceDistinctMaterialCrossingsOfEverySphereBeyondThem
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Topology
theorem distinct_equal_complex_height_witnesses_above_the_whole_inner_sphere_conjugate_budget_force_true_outer_sphere_crossings_even_for_levels_through_the_core
    {P:Type*}[TopologicalSpace P][T2Space P](X:P→E3)(cx:Continuous X)(ix:Injective X)
    {M:Set E3}(inside:∀q,X q∈M)(h:E3→ℝ)(u v:P→ℝ)(cu:Continuous u)
    (realq:∀q,u q=h (X q))(c D R y:ℝ)
    (shell:IsCompact {z:P|D≤‖X z‖ ∧ ‖X z‖≤R})(screen:∀z:P,‖X z‖=D → v z<y):
    let L:=u ⁻¹' {c}
    (∀p:L,IsLocalHomeomorphOn (fun q=>(u q,v q)) {p.val}) →
    ∀{n:ℕ}(p:Fin n→L),Injective p → (∀j,v (p j).val=y) → (∀j,D<‖X (p j).val‖ ∧ ‖X (p j).val‖<R) →
      c∈physicalLevelsWithManyCrossings h (M∩sphere 0 R) n:=by
  classical
  intro L reg n p ip same bounds
  let C (j:Fin n):=connectedComponent (p j)
  have coord(j:Fin n):IsOpenEmbedding (fun q:C j=>v q.val.val):=(real_conjugate_embeds_regular_component u v (p j) (fun q _=>reg q)).1
  have hit(j:Fin n):∃q:C j,‖X q.val.val‖=R:=by
    let V(q:C j):ℝ:=v q.val.val
    let A(q:C j):ℝ:=‖X q.val.val‖
    have ca:Continuous A:=(cx.comp (continuous_subtype_val.comp continuous_subtype_val)).norm
    let K:={q:C j|D≤A q ∧ A q≤R}
    have proper:IsProperMap (fun q:C j=>q.val.val):=((isClosed_singleton.preimage cu).isClosedEmbedding_subtypeVal.isProperMap).comp isClosed_connectedComponent.isClosedEmbedding_subtypeVal.isProperMap
    have ck:IsCompact K:=proper.isCompact_preimage shell
    let start:C j:=⟨p j,mem_connectedComponent⟩
    have ks:start∈K:=⟨(bounds j).1.le,(bounds j).2.le⟩
    obtain ⟨q,kq,mx⟩:=ck.exists_isMaxOn ⟨start,ks⟩ (coord j).continuous.continuousOn
    have yy:y≤V q:=(same j).symm ▸ (show V start≤V q from mx ks)
    have lower:D<A q:=lt_of_le_of_ne kq.1 (fun eq=>yy.not_gt (screen _ eq.symm))
    by_contra! missing
    have upper:A q<R:=lt_of_le_of_ne kq.2 (missing q)
    let O:={w:C j|D<A w ∧ A w<R}
    have oo:IsOpen O:=(isOpen_lt continuous_const ca).inter (isOpen_lt ca continuous_const)
    have room:V '' O∈𝓝 (V q):=((coord j).isOpenMap _ oo).mem_nhds ⟨q,⟨lower,upper⟩,rfl⟩
    obtain ⟨δ,dp,within⟩:=Metric.mem_nhds_iff.mp room
    have near:V q+δ/2∈ball (V q) δ:=by rw [mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos (half_pos dp)];linarith
    obtain ⟨w,ow,eq⟩:=within near
    have le:V w≤V q:=mx ⟨ow.1.le,ow.2.le⟩
    rw [eq] at le
    linarith
  choose a eq using hit
  refine ⟨fun j=>X (a j).val.val,?_,?_⟩
  · intro j k agree
    have qq:(a j).val=(a k).val:=Subtype.ext (ix agree)
    have left:connectedComponent (p j)=connectedComponent ((a j).val):=connectedComponent_eq (a j).property
    have right:connectedComponent (p k)=connectedComponent ((a k).val):=connectedComponent_eq (a k).property
    rw [qq] at left
    have inclu:p k∈C j:=by change p k∈connectedComponent (p j);rw [left.trans right.symm];exact mem_connectedComponent
    have pair:(⟨p j,mem_connectedComponent⟩:C j)=⟨p k,inclu⟩:=(coord j).injective ((same j).trans (same k).symm)
    exact ip (congrArg Subtype.val pair)
  · intro j
    exact ⟨⟨inside _,mem_sphere_zero_iff_norm.mpr (eq j)⟩,(realq _).symm.trans (a j).val.property⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.distinct_equal_complex_height_witnesses_above_the_whole_inner_sphere_conjugate_budget_force_true_outer_sphere_crossings_even_for_levels_through_the_core
