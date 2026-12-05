import TwoAxisHelicoid.PaperEveryOriginalMarkInAnyBoundedPhysicalHeightSlabAndBeyondOneActualCylinderLiesInTheInteriorOfAnInfiniteOrderedSpiralWithArbitraryPrescribedLogarithmicRadialAndAngularMargins
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology RealInnerProductSpace

/-- The lower bound is simultaneous for all sheets over the compact material
set and uses the actual injectivity of the position data. -/
theorem distinct_material_sheets_above_one_compact_locally_projected_set_have_one_uniform_positive_height_separation_on_every_shared_fiber
    {T E:Type*}[TopologicalSpace T][TopologicalSpace E][T2Space E]
    {K:Set T}(compact:IsCompact K)(P:T→E)(H:T→ℝ)(pc:Continuous P)(hc:Continuous H)
    (joint:∀x∈K,∀y∈K,P x=P y→H x=H y→x=y)
    (localCharts:∀x∈K,∃U:Set T,IsOpen U ∧ x∈U ∧ InjOn P U):
    ∃d>0,∀x∈K,∀y∈K,x≠y→P x=P y→d≤|H x-H y|:=by
  classical
  let O:Set (T×T):=⋃(V:Set T)(_ : IsOpen V ∧ InjOn P V),V ×ˢ V
  have op:IsOpen O:=isOpen_iUnion fun V=>isOpen_iUnion fun good=>good.1.prod good.1
  have diag(x:T)(xk:x∈K):(x,x)∈O:=by
    obtain ⟨V,vo,xv,inj⟩:=localCharts x xk
    exact mem_iUnion.mpr ⟨V,mem_iUnion.mpr ⟨⟨vo,inj⟩,xv,xv⟩⟩
  let C:=((K ×ˢ K) \ O) ∩ {p:T×T|P p.1=P p.2}
  have ck:IsCompact C:=((compact.prod compact).diff op).inter_right (isClosed_eq (pc.comp continuous_fst) (pc.comp continuous_snd))
  let g:=fun p:T×T=>|H p.1-H p.2|
  have gc:Continuous g:=((hc.comp continuous_fst).sub (hc.comp continuous_snd)).abs
  have positive(z:T×T)(zc:z∈C):0<g z:=by
    apply abs_pos.mpr
    intro eq
    have same:=joint z.1 zc.1.1.1 z.2 zc.1.1.2 zc.2 (sub_eq_zero.mp eq)
    exact zc.1.2 (by rw [show z=(z.1,z.1) from Prod.ext rfl same.symm];exact diag _ zc.1.1.1)
  have member(x:T)(xk:x∈K)(y:T)(yk:y∈K)(diff:x≠y)(foot:P x=P y):(x,y)∈C:=by
    refine ⟨⟨⟨xk,yk⟩,?_⟩,foot⟩
    intro both
    obtain ⟨V,mem⟩:=mem_iUnion.mp both
    obtain ⟨good,inV⟩:=mem_iUnion.mp mem
    exact diff (good.2 inV.1 inV.2 foot)
  by_cases non:C.Nonempty
  · obtain ⟨z,zc,mini⟩:=ck.exists_isMinOn non gc.continuousOn
    exact ⟨g z,positive z zc,fun x xk y yk diff foot=>mini (member x xk y yk diff foot)⟩
  · exact ⟨1,zero_lt_one,fun x xk y yk diff foot=>False.elim (non ⟨(x,y),member x xk y yk diff foot⟩)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.distinct_material_sheets_above_one_compact_locally_projected_set_have_one_uniform_positive_height_separation_on_every_shared_fiber
