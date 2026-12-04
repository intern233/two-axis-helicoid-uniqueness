import TwoAxisHelicoid.PaperCompactBoundaryTransport
import TwoAxisHelicoid.PaperCompactSaddleHomology

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology TopologicalSpace Metric Function Bundle CategoryTheory CollarDeformation
open scoped Topology ContDiff Manifold BigOperators SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
local notation "PI" => ModelWithCorners.prod Rplane 𝓘(ℝ)
section
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] 

omit [IsManifold 𝓘(ℂ, ℂ) ω Y] in
theorem h1_untouched_has_realized_value {J:Type} [Fintype J] (u:J→SpinEmbeddedCircle Y) (j:Bool→J) (ap:spinEmbeddedFamilyApart u):
    ∃z:geometricSingularH1 Y,h1RealizedOn (spinUntouchedSupport u j) z :=by
  classical
  let K:Type:={k:J // k≠j false ∧ k≠j true}
  let v (k:K):=u k.val
  exact ⟨_,K,inferInstance,v,fun k l ne=>ap (fun eq=>ne (Subtype.ext eq)),rfl,rfl⟩

end
section
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [T2Space Y]

theorem h1_actual_resolved_saddle_preserves_total {f:Y→ℝ} (sf:ContMDiff Rplane 𝓘(ℝ) ∞ f)
    {h s η a R:ℝ} (positive:0<η) (compact:IsCompact (f ⁻¹' Icc (h-η) (h+η)))
    (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞) {p:Y} (pc:p∈c.source) (center:c p=0)
    (disk:c.target=ball 0 R) (ss:s*s=1) (ap:0<a) (small:7*a<R)
    (model:∀x∈c.source,f x=h+s*((c x).re^2-(c x).im^2))
    (regular:∀y,f y∈Icc (h-η) (h+η)→y≠p→spinSurfaceRegularAt f y) (i:Bool) :
    ∃δ:ℝ,0<δ ∧ ∀e∈Ioo 0 δ,∀z:geometricSingularH1 Y,h1RealizedOn (spinSaddleResolvedFiber f h c a e i) z→
      h1RealizedOn (spinSaddleResolvedFiber f h c a e (!i)) z := by
  classical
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
  obtain ⟨t,rt⟩:=h1_untouched_has_realized_value u j apart
  obtain ⟨K,fk,v,av,sv,cv,ev,cardv⟩:=spin_reassemble_actual_saddle c f ap he.1 ea.le disk small i cross T P dis separate (out i)
  obtain ⟨Q,same⟩:=spin_switch_outer_family_with_fixed_edges c ap i cross P
  have img (n:Bool):(Q n).path '' Icc 0 1=(P n).path '' Icc 0 1:=congrArg SpinSmoothSegment.support (same n)
  have disQ:Disjoint ((Q false).path '' Icc 0 1) ((Q true).path '' Icc 0 1):=by rw [img,img];exact dis
  have sepQ:Disjoint T ((Q false).path '' Icc 0 1∪(Q true).path '' Icc 0 1):=by rw [img,img];exact separate
  have eqQ: F (!i) \ spinSaddleCutSquare c a=T∪((Q false).path '' Icc 0 1∪(Q true).path '' Icc 0 1):=by rw [img,img];exact out (!i)
  obtain ⟨L,fl,w,aw,sw,cw,ew,cardw⟩:=spin_reassemble_actual_saddle c f ap he.1 ea.le disk small (!i) (!cross) T Q disQ sepQ eqQ
  obtain ⟨defect,odd,edge⟩:=h1_actual_saddle_tangent_defect_projects_zero c ap he.1 ea.le disk small
  have cor:spinEmbeddedTotalH1 v=spinEmbeddedTotalH1 w:=by
    apply h1_saddle_difference_cancels v w defect odd
    · dsimp only
      rw [ev,ew,same false,same true,edge]
      cases i
      · right;simp only [Bool.not_false];abel
      · left;simp only [Bool.not_true];abel
  have rv:h1RealizedOn (⋃k,range (v k).curve.map) (spinEmbeddedTotalH1 v):=⟨K,fk,v,av,rfl,rfl⟩
  have rw':h1RealizedOn (⋃k,range (w k).curve.map) (spinEmbeddedTotalH1 w):=⟨L,fl,w,aw,rfl,rfl⟩
  have measure:h1RealizedOn (F i) (t+spinEmbeddedTotalH1 v):=by
    change h1RealizedOn (spinSaddleResolvedFiber f h c a e i) _
    rw [cv];exact h1_realized_disjoint_union sv rt rv
  have keep:=h1_realized_total_unique measure original
  rw [←keep,cor,cw]
  exact h1_realized_disjoint_union sw rt rw'

end
section
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [T2Space Y] [Nonempty Y]

theorem h1_saddle_critical_slab_preserves_total {f:Y→ℝ} (sf:ContMDiff Rplane 𝓘(ℝ) ∞ f)
    {h s η R:ℝ} (positive:0<η) (compact:IsCompact (f ⁻¹' Icc (h-η) (h+η)))
    (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞) {p:Y} (pc:p∈c.source) (center:c p=0)
    (rp:0<R) (disk:c.target=ball 0 R) (ss:s*s=1)
    (model:∀x∈c.source,f x=h+s*((c x).re^2-(c x).im^2))
    (regular:∀y,f y∈Icc (h-η) (h+η)→y≠p→spinSurfaceRegularAt f y):
    ∃δ:ℝ,0<δ ∧ ∀e∈Ioo 0 δ,∀z:geometricSingularH1 Y,
      h1RealizedOn (f ⁻¹' {h-e}) z ↔ h1RealizedOn (f ⁻¹' {h+e}) z :=by
  let a:=R/8
  have ap:0<a:=by dsimp [a];positivity
  have small:7*a<R:=by dsimp [a];linarith
  obtain ⟨d,dp,data⟩:=h1_saddle_resolutions_reproduce_actual_fibers sf positive compact c pc center disk ss ap small model regular
  obtain ⟨k,kp,plus⟩:=h1_actual_resolved_saddle_preserves_total sf positive compact c pc center disk ss ap small model regular true
  obtain ⟨l,lp,minus⟩:=h1_actual_resolved_saddle_preserves_total sf positive compact c pc center disk ss ap small model regular false
  refine ⟨min d (min k l),lt_min dp (lt_min kp lp),?_⟩
  intro e he z
  obtain ⟨ed,kl⟩:=lt_min_iff.mp he.2
  obtain ⟨ek,el⟩:=lt_min_iff.mp kl
  obtain ⟨right,left⟩:=data e ⟨he.1,ed⟩ z
  have turn:h1RealizedOn (f ⁻¹' {h-s*e}) z ↔ h1RealizedOn (f ⁻¹' {h+s*e}) z:=
    left.symm.trans ((Iff.intro (minus e ⟨he.1,el⟩ z) (plus e ⟨he.1,ek⟩ z)).trans right)
  have sign:(s-1)*(s+1)=0:=by nlinarith
  rcases mul_eq_zero.mp sign with one|neg
  · rw [show s=1 by linarith,one_mul] at turn;exact turn
  · rw [show s= -1 by linarith,neg_one_mul,sub_neg_eq_add,←sub_eq_add_neg] at turn
    exact turn.symm

end
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.h1_untouched_has_realized_value
#print axioms TwoAxisHelicoid.Paper.h1_actual_resolved_saddle_preserves_total
#print axioms TwoAxisHelicoid.Paper.h1_saddle_critical_slab_preserves_total
