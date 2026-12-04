import TwoAxisHelicoid.PaperSpinSwitchSaddleOuterFamily
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function Bundle CategoryTheory
open scoped Topology ContDiff Manifold BigOperators
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [realMod:∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E Rplane]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (sq : IsSurfaceSpinSquare E μ)

theorem spin_actual_resolved_saddle_preserves_total {f:Y→ℝ} (sf:ContMDiff Rplane 𝓘(ℝ) ∞ f)
    {h s η a R:ℝ} (positive:0<η) (compact:IsCompact (f ⁻¹' Icc (h-η) (h+η)))
    (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞) {p:Y} (pc:p∈c.source) (center:c p=0)
    (disk:c.target=ball 0 R) (ss:s*s=1) (ap:0<a) (small:7*a<R)
    (model:∀x∈c.source,f x=h+s*((c x).re^2-(c x).im^2))
    (regular:∀y,f y∈Icc (h-η) (h+η)→y≠p→spinSurfaceRegularAt f y) (i:Bool) :
    ∃δ:ℝ,0<δ ∧ ∀e∈Ioo 0 δ,∀z:ZMod 2,spinRealizedOn E μ sq (spinSaddleResolvedFiber f h c a e i) z→
      spinRealizedOn E μ sq (spinSaddleResolvedFiber f h c a e (!i)) z := by
  classical
  have uniqueMod:realMod=(fun b=>Module.complexToReal (E b)) :=by
    funext b
    apply Module.ext
    funext r x
    exact (IsScalarTower.algebraMap_smul ℂ r x).symm
  subst realMod
  obtain ⟨d,dp,cut⟩:=spin_actual_saddle_has_common_exterior_arcs sf positive compact c pc center disk ss ap small model regular i
  refine ⟨min d (a^2),lt_min dp (sq_pos_of_pos ap),?_⟩
  intro e he z orig
  obtain ⟨ed,ea⟩:=lt_min_iff.mp he.2
  have original:=orig
  obtain ⟨J,fj,u,apart,cover,_⟩:=orig
  obtain ⟨j,cross,P,_,dis,separate,out⟩:=cut e ⟨he.1,ed⟩ u apart cover
  let T:=spinUntouchedSupport u j
  let H:=spinSaddleInnerSegment c ap he.1 ea.le disk small
  let F:=spinSaddleResolvedFiber f h c a e
  obtain ⟨t,rt⟩:=spin_untouched_has_realized_value E μ sq u j apart
  obtain ⟨K,fk,v,av,sv,cv,ev,cardv⟩:=spin_reassemble_actual_saddle c f ap he.1 ea.le disk small i cross T P dis separate (out i)
  obtain ⟨Q,same⟩:=spin_switch_outer_family_with_fixed_edges c ap i cross P
  have img (n:Bool):(Q n).path '' Icc 0 1=(P n).path '' Icc 0 1:=congrArg SpinSmoothSegment.support (same n)
  have disQ:Disjoint ((Q false).path '' Icc 0 1) ((Q true).path '' Icc 0 1):=by rw [img,img];exact dis
  have sepQ:Disjoint T ((Q false).path '' Icc 0 1∪(Q true).path '' Icc 0 1):=by rw [img,img];exact separate
  have eqQ: F (!i) \ spinSaddleCutSquare c a=T∪((Q false).path '' Icc 0 1∪(Q true).path '' Icc 0 1):=by rw [img,img];exact out (!i)
  obtain ⟨L,fl,w,aw,sw,cw,ew,cardw⟩:=spin_reassemble_actual_saddle c f ap he.1 ea.le disk small (!i) (!cross) T Q disQ sepQ eqQ
  obtain ⟨defect,odd,edge⟩:=spin_actual_saddle_tangent_defect_is_odd E μ sq c ap he.1 ea.le disk small
  have cor:spinEmbeddedTotalValue E μ sq v=spinEmbeddedTotalValue E μ sq w:=by
    apply spin_saddle_tangent_and_count_cancel E μ sq v w defect odd
    · dsimp only
      rw [ev,ew,same false,same true,edge]
      cases i
      · right;simp only [Bool.not_false];abel
      · left;simp only [Bool.not_true];abel
    · rw [cardv,cardw]
      cases cross <;> decide
  have rv:spinRealizedOn E μ sq (⋃k,range (v k).curve.map) (spinEmbeddedTotalValue E μ sq v):=⟨K,fk,v,av,rfl,rfl⟩
  have rw':spinRealizedOn E μ sq (⋃k,range (w k).curve.map) (spinEmbeddedTotalValue E μ sq w):=⟨L,fl,w,aw,rfl,rfl⟩
  have measure:spinRealizedOn E μ sq (F i) (t+spinEmbeddedTotalValue E μ sq v):=by
    change spinRealizedOn E μ sq (spinSaddleResolvedFiber f h c a e i) _
    rw [cv];exact spin_realized_disjoint_union E μ sq sv rt rv
  have keep:=spin_realized_total_unique E μ sq measure original
  rw [←keep,cor,cw]
  exact spin_realized_disjoint_union E μ sq sw rt rw'
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_actual_resolved_saddle_preserves_total
