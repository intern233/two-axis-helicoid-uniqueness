import TwoAxisHelicoid.PaperWithoutPrescribedConformalFillingEveryRegularCentralNormalLineHasArbitrarilyLargeFamiliesWhoseEveryPairOfShortConnectionsMustMeetTheTrueCurvatureSingularNeighborhood
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal NNReal unitInterval
/-- A single normal fiber and a cofinal family of scales suffice. Among
every n distinct starting heights, one pair must admit a bounded-cost
connection outside the singular neighborhood. The condition places no
bound on the total number of physical sheets. -/
theorem a_single_exact_regular_central_normal_fiber_with_a_finite_packing_bound_for_short_paths_avoiding_the_singular_set_fills_the_prescribed_original_complex_structure
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    {a:ℕ→ℝ}{l:Ultrafilter ℕ}(fine:(l:Filter ℕ)≤atTop)(shr:Tendsto a atTop (𝓝 0))
    {P L:Set E3}(A:BlowdownRegularAtlas s a l P L)(origin:(0:E3)∈P)
    (blow:∀x∈P,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (reg:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (off:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {m:E3}(flat:IsFlatBlowdownPlane A m 0)
    {x:E3}(level:inner ℝ x m=0)(free:x∉P)(W:Set E3)(opW:IsOpen W)(inc:P⊆W)
    {ε:ℝ}(ep:0<ε)(B:ℝ≥0)(n:ℕ)
    (pack:let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
      ∃ᶠ i in (l:Filter ℕ),∀(b:Fin n→ℝ)(p:Fin n→s.carrier),Injective b→
        (∀v,|b v|<ε ∧ X i (p v)=x+b v • m)→
        ∃v w,v≠w ∧ ∃γ:C(unitInterval,s.carrier),γ 0=p v ∧ γ 1=p w ∧
          eVariationOn (X i ∘ γ) univ≤(B:ℝ≥0∞) ∧ ∀u,X i (γ u)∉W):
    letI:=S
    ∃T:ChartedSpace ℂ (OnePoint M),letI:=T
      IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M):=by
  let _:=S
  by_contra no
  obtain ⟨O,_,within,all⟩:=failure_of_the_prescribed_filling_forces_unbounded_pairwise_separation_of_exact_original_normal_fiber_sheets_outside_every_singular_neighborhood s hs normal hS no fine shr A origin blow reg hits off flat {x} isCompact_singleton (by rintro _ rfl;exact ⟨level,free⟩) W opW inc ep B n
  obtain ⟨i,join,apart⟩:=(pack.and_eventually all).exists
  obtain ⟨b,p,injective,heights,separated⟩:=apart x (within (mem_singleton x))
  obtain ⟨v,w,diff,γ,src,dst,short,avoid⟩:=join b p injective heights
  obtain ⟨t,hit⟩:=separated v w diff γ src dst short
  exact avoid t hit
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_single_exact_regular_central_normal_fiber_with_a_finite_packing_bound_for_short_paths_avoiding_the_singular_set_fills_the_prescribed_original_complex_structure
