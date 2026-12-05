import TwoAxisHelicoid.PaperActualCurvatureConcentrationsInAnyMovingSecondaryZoomFormAClosedSetAndEachAdmitsNormalizedConvergingOriginalCoresWithGrowingSelfControlledIntrinsicWindowsOnTheSameFilter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- Every compact set disjoint from the true concentrations has a fixed
open neighborhood with one curvature bound for all actual sheets. -/
theorem every_compact_subset_away_from_the_true_curvature_concentrations_of_an_arbitrary_secondary_zoom_has_a_single_open_neighborhood_with_a_uniform_original_material_curvature_bound
    (s:PaperSurface)(a t:ℕ→ℝ)(o:ℕ→E3)(l:Ultrafilter ℕ){K:Set E3}(compact:IsCompact K)
    (regular:∀x∈K,x∉ActualSecondaryCurvatureConcentrations s a t o (l:Filter ℕ)):
    let X:=fun i (v:s.carrier)=>a i • coordinateToEuclidean (s.position v)
    let Z:=fun i (v:s.carrier)=>(t i)⁻¹ • (X i v-o i)
    let κ:=fun i=>surfaceCurvatureScale (fun v=>a i • s.position v)
    ∃U:Set E3,IsOpen U ∧ K⊆U ∧ ∃B>0,∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,Z i v∈U→t i*κ i v≤B := by
  classical
  intro X Z κ
  have near(x:K):∃r>0,∃B:ℝ,∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,Z i v∈ball (x:E3) r→t i*κ i v≤B:=by
    by_contra fail
    apply regular x x.property
    intro r rp H
    have notcap:¬∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,Z i v∈ball (x:E3) r→t i*κ i v≤H:=fun cap=>fail ⟨r,rp,H,cap⟩
    filter_upwards [Ultrafilter.eventually_not.mpr notcap] with i miss
    push Not at miss
    exact miss
  choose r rp B bounds using near
  let O:=fun x:K=>ball (x:E3) (r x)
  obtain ⟨F,cover⟩:=compact.elim_finite_subcover O (fun _=>isOpen_ball) (fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (rp _)⟩)
  let U:=⋃x∈F,O x
  have op:IsOpen U:=isOpen_iUnion (fun _=>isOpen_iUnion (fun _=>isOpen_ball))
  let C:=1+∑x∈F,|B x|
  have positive:0<C:=by dsimp only [C];positivity
  refine ⟨U,op,cover,C,positive,?_⟩
  filter_upwards [F.eventually_all.mpr (fun x _=>bounds x)] with i ub v inside
  obtain ⟨x,hx,mem⟩:=mem_iUnion₂.mp inside
  have one:|B x|≤∑y∈F,|B y|:=Finset.single_le_sum (f:=fun y:K=>|B y|) (fun y _=>abs_nonneg (B y)) hx
  exact (ub x hx v mem).trans ((le_abs_self _).trans (by dsimp only [C];linarith only [one]))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_compact_subset_away_from_the_true_curvature_concentrations_of_an_arbitrary_secondary_zoom_has_a_single_open_neighborhood_with_a_uniform_original_material_curvature_bound
