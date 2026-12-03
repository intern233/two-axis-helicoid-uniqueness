import TwoAxisHelicoid.PaperZeroEndPeriodsGivePrimitive
import TwoAxisHelicoid.PaperTorusAllEndLoopPeriods
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Function
open scoped Topology
noncomputable section

/-- A locally exact closed one-form has an actual global primitive off
the fixed topological spine, simultaneously on the whole original end. -/
theorem actual_punctured_torus_end_global_primitive {M ι:Type*} [TopologicalSpace M] [LocallyPathConnectedSpace M]
    {L:PeriodPair} (m:M≃ₜPuncturedPeriodTorus L) (A:LocalComplexPrimitiveSystem M ι):
    let K:=m ⁻¹' puncturedGeneratorCore L
    ∃ F:M→ℂ,∀ i x,x∉K→x∈A.domain i→∀ᶠ y in 𝓝 x,F y-A.primitive i y=F x-A.primitive i x:=by
  classical
  let K:=m ⁻¹' puncturedGeneratorCore L
  let U:=Kᶜ
  have op:IsOpen U:=m.continuous.isOpen_preimage _ (puncturedGeneratorCore_isCompact _).isClosed.isOpen_compl
  let _:LocallyPathConnectedSpace U:=op.locallyPathConnectedSpace
  let v:C(U,M):=⟨Subtype.val,continuous_subtype_val⟩
  have zero (x:U) (p:Path x x):(A.comap v).pathIncrement p.extend 0 1=0:=by
    rw [A.comap_increment]
    apply (all_end_loop_periods_zero_of_punctured_torus m A).2
    · exact congrArg v (p.extend_zero.trans p.extend_one.symm)
    · exact fun t=>(p.extend t).2
  obtain ⟨f,hf⟩:=(A.comap v).exists_global_primitive_of_zero_loop_periods zero
  let F:=fun x:M=>if hx:x∈U then f ⟨x,hx⟩ else 0
  refine ⟨F,?_⟩
  intro i x hx inside
  let q:U:=⟨x,hx⟩
  have event:=hf i q inside
  rw [← op.isOpenEmbedding_subtypeVal.map_nhds_eq q]
  change ∀ᶠ y in 𝓝 q,F y.1-A.primitive i y.1=F q.1-A.primitive i q.1
  filter_upwards [event] with y hy
  change f y-A.primitive i y.1=f q-A.primitive i q.1 at hy
  have fy:F y.1=f y:=by dsimp only [F];rw [dite_eq_left y.2]
  have fq:F q.1=f q:=by dsimp only [F];rw [dite_eq_left q.2]
  rwa [fy,fq]

end
end TwoAxisHelicoid.Paper
