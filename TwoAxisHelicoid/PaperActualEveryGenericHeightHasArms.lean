import TwoAxisHelicoid.PaperNoncompactLinePhysicalArms
import TwoAxisHelicoid.PaperOriginalEveryLevelHasEscapingComponent
import TwoAxisHelicoid.PaperBBHeightProperness
import TwoAxisHelicoid.PaperHeightCriticalLocal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology TopologicalSpace Complex Bornology
open scoped Topology ContDiff Manifold

/-- In every frame, every generic physical height of the original
unmarked surface has two disjoint escaping Bernstein–Breiner arms.
The level can intersect the compact core arbitrarily. -/
theorem PaperSurface.every_generic_height_has_two_actual_BB_arms (s:PaperSurface) (F:HelicoidSpatialFrame) :
    let H := fun q=>F.homeo (s.position q) 2
    ∃B:Set ℝ,B.Countable ∧ ∀c∉B,∀ W:s.carrier→ℂ,(∀p,(W p).re=H p) →
      Nonempty (BBHorizontalLevelArms s.carrier W c) := by
  classical
  intro H
  obtain ⟨_,_,_,B,hB,regular⟩ := s.frame_generic_height_levels F
  refine ⟨B,hB,?_⟩
  intro c cb W wr
  let X := coordinateToEuclidean ∘ s.position
  have cx:IsClosedEmbedding X := surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding
  have ch:Continuous H := (continuous_apply 2).comp (F.homeo.continuous.comp s.closedEmbedding.continuous)
  let Z := H ⁻¹' {c}
  have closed:IsClosed Z := isClosed_singleton.preimage ch
  obtain ⟨p,unbdd⟩ := (s.every_original_height_has_unbounded_component_and_finite_compact_components F c).1
  obtain ⟨charts,components⟩ := regular c cb
  let _ : ChartedSpace ℝ Z := ⟨univ,fun z=>(charts z).choose,fun z=>(charts z).choose_spec,fun _=>mem_univ _⟩
  let D:Opens Z := ⟨connectedComponent p,(components p).1⟩
  let _ : ConnectedSpace D := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let i:D→s.carrier := fun q=>q.val.val
  have ci:IsClosedEmbedding i := closed.isClosedEmbedding_subtypeVal.comp isClosed_connectedComponent.isClosedEmbedding_subtypeVal
  have nc:¬ IsCompact (univ:Set D) := by
    intro cp
    obtain ⟨R,ub⟩:= isBounded_iff_forall_norm_le.mp (cp.image (cx.continuous.comp ci.continuous)).isBounded
    obtain ⟨q,hq,large⟩:=unbdd R
    exact large.not_ge (ub _ ⟨⟨q,hq⟩,mem_univ _,rfl⟩)
  obtain ⟨f,g,cf,cg,sep,far,other⟩:= noncompact_1manifold_physical_arms nc (X ∘ i) (cx.comp ci).isProperMap
  have esc (k:ℝ→D) (h:∀R:ℝ,∃t:ℝ,0≤t ∧ R<‖(X ∘ i) (k t)‖) (K:Set s.carrier) (ck:IsCompact K) :
      ∃t∈Ici (0:ℝ), (i ∘ k) t∉K := by
    obtain ⟨R,ub⟩:=isBounded_iff_forall_norm_le.mp (ck.image cx.continuous).isBounded
    obtain ⟨t,non,away⟩:=h R
    exact ⟨t,non,fun hit=>away.not_ge (ub _ ⟨_,hit,rfl⟩)⟩
  have level (z:D) : (W (i z)).re=c := (wr _).trans z.val.property
  refine ⟨⟨i ∘ f,i ∘ g,(ci.continuous.comp cf).continuousOn,(ci.continuous.comp cg).continuousOn,
    fun t _=>level (f t),fun t _=>level (g t),?_,esc f far,esc g other⟩⟩
  apply disjoint_left.mpr
  rintro _ ⟨t,_,rfl⟩ ⟨v,_,eq⟩
  exact disjoint_left.mp sep (mem_range_self t) ⟨v,ci.injective eq⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PaperSurface.every_generic_height_has_two_actual_BB_arms

