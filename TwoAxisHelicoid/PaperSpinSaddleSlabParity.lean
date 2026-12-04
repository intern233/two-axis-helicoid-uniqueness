import TwoAxisHelicoid.PaperSpinResolvedSaddleParity
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Function Bundle
open scoped Topology ContDiff Manifold
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [T2Space Y] [Nonempty Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E Rplane]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (sq : IsSurfaceSpinSquare E μ)

/-- The full embedded level before and after an isolated index-one critical point
has the same total spin. The exterior arcs, the two smooth reconnections, their
actual tangent homology, and the change in the number of components are derived. -/
theorem spin_saddle_critical_slab_preserves_total {f:Y→ℝ} (sf:ContMDiff Rplane 𝓘(ℝ) ∞ f)
    {h s η R:ℝ} (positive:0<η) (compact:IsCompact (f ⁻¹' Icc (h-η) (h+η)))
    (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞) {p:Y} (pc:p∈c.source) (center:c p=0)
    (rp:0<R) (disk:c.target=ball 0 R) (ss:s*s=1)
    (model:∀x∈c.source,f x=h+s*((c x).re^2-(c x).im^2))
    (regular:∀y,f y∈Icc (h-η) (h+η)→y≠p→spinSurfaceRegularAt f y):
    ∃δ:ℝ,0<δ ∧ ∀e∈Ioo 0 δ,∀z:ZMod 2,
      spinRealizedOn E μ sq (f ⁻¹' {h-e}) z ↔ spinRealizedOn E μ sq (f ⁻¹' {h+e}) z :=by
  let a:=R/8
  have ap:0<a:=by dsimp [a];positivity
  have small:7*a<R:=by dsimp [a];linarith
  obtain ⟨d,dp,data⟩:=spin_saddle_resolutions_reproduce_actual_fibers E μ sq sf positive compact c pc center disk ss ap small model regular
  obtain ⟨k,kp,plus⟩:=spin_actual_resolved_saddle_preserves_total E μ sq sf positive compact c pc center disk ss ap small model regular true
  obtain ⟨l,lp,minus⟩:=spin_actual_resolved_saddle_preserves_total E μ sq sf positive compact c pc center disk ss ap small model regular false
  refine ⟨min d (min k l),lt_min dp (lt_min kp lp),?_⟩
  intro e he z
  obtain ⟨ed,kl⟩:=lt_min_iff.mp he.2
  obtain ⟨ek,el⟩:=lt_min_iff.mp kl
  obtain ⟨right,left⟩:=data e ⟨he.1,ed⟩ z
  have turn:spinRealizedOn E μ sq (f ⁻¹' {h-s*e}) z ↔ spinRealizedOn E μ sq (f ⁻¹' {h+s*e}) z:=
    left.symm.trans ((Iff.intro (minus e ⟨he.1,el⟩ z) (plus e ⟨he.1,ek⟩ z)).trans right)
  have sign:(s-1)*(s+1)=0:=by nlinarith
  rcases mul_eq_zero.mp sign with one|neg
  · rw [show s=1 by linarith,one_mul] at turn;exact turn
  · rw [show s= -1 by linarith,neg_one_mul,sub_neg_eq_add,←sub_eq_add_neg] at turn
    exact turn.symm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_saddle_critical_slab_preserves_total
