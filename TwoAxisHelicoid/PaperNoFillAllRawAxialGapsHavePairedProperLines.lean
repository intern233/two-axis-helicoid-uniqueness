import TwoAxisHelicoid.PaperPhysicalAxialGapHasPairedFiniteConjugateEnds
import TwoAxisHelicoid.PaperOneTrueAxisForAllRawSingularities
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Matrix
open scoped Topology RealInnerProductSpace Manifold ContDiff

/-- At one fixed true axis of the original nonfillable two-axis surface,
every raw blowdown and every open axial gap has a single marked sheet
with actual paired proper conjugate sections throughout that gap. -/
theorem no_fill_one_true_axis_has_paired_proper_lines_in_each_gap
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position):
    let X:=coordinateToEuclidean ∘ s.position
    ∃m:E3,(m=e1 ∨ m=e3) ∧ originalPlaneNormalLimitAtAllScales X (N ∘ X) m ∧
      ∀(a:ℕ→ℝ) (_shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (_finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (_origin:(0:E3)∈S)
    (_blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (_regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (_hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (_outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V),
      ∀(t:ℝ)(xr:t • m∈L\S),
        letI:=(A.removableLeafChartCore _finer _regular xr).toTopologicalSpace
        ∃h:FilledLeafExactConormal (A.leaf (t • m)) S,∃B:Set ℝ,B.Countable ∧ ∃v₀:ℝ,
          (∀p:RemovableLeafPoint (A.leaf (t • m)) S,∀k:ℝ,p.position=k • m→p.position∈A.leaf (t • m)→surfaceCartesianEquiv m ⬝ᵥ h.primitive p=v₀) ∧
          HasPairedAxialConjugateSections RemovableLeafPoint.position h.normal
            (fun p=>surfaceCartesianEquiv m ⬝ᵥ h.primitive p) m v₀ (connectedComponentIn {k:ℝ|k • m∉S} t) B:=by
  intro X
  obtain ⟨m,axis,ev,all⟩:=no_fill_one_true_axis_contains_every_raw_blowdown_singularity s hs normal hS no horizontal vertical
  refine ⟨m,axis,ev,?_⟩
  intro a sh l finer P L A org blow reg hits outside t xr
  obtain ⟨flat,conf⟩:=all a sh finer A org blow reg hits outside
  exact raw_true_axial_gap_has_same_center_and_paired_finite_conjugate_ends s horizontal vertical finer sh A
    blow reg hits outside hs normal hS no axis flat conf xr
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_fill_one_true_axis_has_paired_proper_lines_in_each_gap
