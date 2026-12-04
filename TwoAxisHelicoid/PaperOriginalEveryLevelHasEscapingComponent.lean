import TwoAxisHelicoid.PaperActualRawEndAllLevelComponents
import TwoAxisHelicoid.PaperAllHeightComponentsOpen
import TwoAxisHelicoid.PaperRawAllHeightLevels
import TwoAxisHelicoid.ExteriorHeightEscape
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex Bornology
open scoped Topology ContDiff Manifold

/-- On a one-ended space, a continuous surjective scalar height still takes
every real value after deleting each prescribed compact set. -/
theorem surjective_height_realizes_every_level_outside_any_compact {M:Type*} [TopologicalSpace M]
    (one:HasConnectedCompactTails M) (H:M→ℝ) (ch:Continuous H) (onto:Surjective H)
    (c:ℝ) (K:Set M) (ck:IsCompact K) : ∃p∉K,H p=c := by
  obtain ⟨U,conn,complement,apart⟩ := one K ck
  obtain ⟨B,bound⟩ := complement.exists_bound_of_continuousOn ch.continuousOn
  obtain ⟨p,hp⟩ := onto (-(|B|+|c|+1))
  obtain ⟨q,hq⟩ := onto (|B|+|c|+1)
  have pi : p∈U := by
    by_contra no
    have ub := bound p no
    rw [hp,Real.norm_eq_abs,abs_neg,abs_of_pos (by positivity)] at ub
    linarith [le_abs_self B,abs_nonneg c]
  have qi : q∈U := by
    by_contra no
    have ub := bound q no
    rw [hq,Real.norm_eq_abs,abs_of_pos (by positivity)] at ub
    linarith [le_abs_self B,abs_nonneg c]
  obtain ⟨w,wi,eq⟩ := conn.intermediate_value pi qi ch.continuousOn
    (show c∈Icc (H p) (H q) from ⟨by rw [hp]; linarith [neg_abs_le c,abs_nonneg B],
      by rw [hq]; linarith [le_abs_self c,abs_nonneg B]⟩)
  exact ⟨w,fun kw=>disjoint_left.mp apart wi kw,eq⟩

/-- At EVERY affine height, including a critical height, some one fixed
connected component of the actual original level escapes all spatial balls.
There are only finitely many compact components at that same height. -/
theorem PaperSurface.every_original_height_has_unbounded_component_and_finite_compact_components
    (s:PaperSurface) (F:HelicoidSpatialFrame) (c:ℝ) :
    let H := fun q => F.homeo (s.position q) 2
    let X := coordinateToEuclidean ∘ s.position
    (∃p:H ⁻¹' {c},∀R:ℝ,∃q∈connectedComponent p,R<‖X q.val‖) ∧
    ∃Q:Finset (H ⁻¹' {c}), ∀p:H ⁻¹' {c}, IsCompact (connectedComponent p) →
      ∃w∈Q,connectedComponent p=connectedComponent w := by
  classical
  intro H X
  have hC : Continuous H := (continuous_apply 2).comp (F.homeo.continuous.comp s.closedEmbedding.continuous)
  have closed : IsClosed (H ⁻¹' {c}) := isClosed_singleton.preimage hC
  let Z := H ⁻¹' {c}
  have emb : IsClosedEmbedding (fun q:Z=>X q.val) :=
    ((surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding).comp s.closedEmbedding).comp closed.isClosedEmbedding_subtypeVal
  let _ := periodTorus_compactSpace s.modelTorus
  let _ : T1Space (PeriodTorus s.modelTorus) := QuotientAddGroup.t1Space_iff.mpr s.modelTorus.isClosed_lattice
  have one := homeomorphic_punctured_surface_connected_tails (0:PeriodTorus s.modelTorus) s.topologicalType
  have ncomp : ¬ IsCompact (univ:Set Z) := by
    intro compact
    have ck := compact.image continuous_subtype_val
    obtain ⟨p,out,ht⟩ := surjective_height_realizes_every_level_outside_any_compact one H hC
      (s.frame_height_surjective F) c _ ck
    exact out ⟨⟨p,ht⟩,mem_univ _,rfl⟩
  obtain ⟨K,compact,all⟩ := s.all_end_level_components_escape_and_generic_ones_are_proper_lines
  obtain ⟨_,_,_,_,_,actual⟩ := all F
  let C := (Subtype.val:Z→s.carrier) ⁻¹' K
  have cc : IsCompact C := closed.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage compact
  have cover : C ⊆ ⋃q:Z,connectedComponent q := fun q _=>mem_iUnion.mpr ⟨q,mem_connectedComponent⟩
  obtain ⟨Q,sub⟩ := cc.elim_finite_subcover (fun q:Z=>connectedComponent q) (s.all_height_components_open F c) cover
  have family (p:Z) (cp:IsCompact (connectedComponent p)) : ∃w∈Q,connectedComponent p=connectedComponent w := by
    by_contra! none
    have off (w:Z) (wp:w∈connectedComponent p) : w.val∉K := by
      intro wk
      obtain ⟨z,iz⟩ := mem_iUnion.mp (sub wk)
      obtain ⟨zQ,zw⟩ := mem_iUnion.mp iz
      exact none z zQ ((connectedComponent_eq wp).trans (connectedComponent_eq zw).symm)
    obtain ⟨b,bound⟩ := (cp.image emb.continuous).exists_bound_of_continuousOn (f:=id) continuous_id.continuousOn
    obtain ⟨w,large⟩ := (actual c p off).1 b
    exact large.not_ge (bound _ ⟨w.val,w.property,rfl⟩)
  refine ⟨?_,Q,family⟩
  by_contra! none
  have cp (p:Z) : IsCompact (connectedComponent p) := by
    obtain ⟨b,bnd⟩ := none p
    exact (emb.isProperMap.isCompact_preimage (isCompact_closedBall (0:E3) b)).of_isClosed_subset
      isClosed_connectedComponent (fun q hq => mem_closedBall_zero_iff.mpr (bnd q hq))
  have finite : IsCompact (⋃ w∈Q,connectedComponent w) := Q.finite_toSet.isCompact_biUnion (fun w _=>cp w)
  apply ncomp
  apply finite.of_isClosed_subset isClosed_univ
  intro p _
  obtain ⟨w,wQ,eq⟩ := family p (cp p)
  exact mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨wQ,eq ▸ mem_connectedComponent⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.surjective_height_realizes_every_level_outside_any_compact
#print axioms TwoAxisHelicoid.Paper.PaperSurface.every_original_height_has_unbounded_component_and_finite_compact_components
