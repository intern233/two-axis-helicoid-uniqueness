import TwoAxisHelicoid.PaperFirstMergerBlowdownCarriesTrueNormalizedMarks
import TwoAxisHelicoid.PaperAllActualBallExteriorsOnAnUnmarkedOriginalSurfaceAreConnectedAndEveryFixedCompactMaterialCoreIsEventuallyInsideTheSamePrescribedSubcriticalComponent
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- Every material choice in the whole initially detached component, even a
different point from the designated seed at every index, escapes in the original
Euclidean units. -/
theorem FirstMergerRawBlowdown.entire_detached_component_escapes_fixed_physical_balls
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a):
    let X:=coordinateToEuclidean ∘ s.position
    let Y:=fun i (w:s.carrier)=>a i • X w
    ∀H:ℝ,∀ᶠ i in (D.l:Filter ℕ),∀w∈connectedComponentIn ((Y i) ⁻¹' ball 0 1) (D.marks.point i),H<‖X w‖:=by
  intro X Y H
  let K:=X ⁻¹' closedBall 0 H
  have kc:IsCompact K:=(surfaceCartesianEquiv.symm.toHomeomorph.isProperMap.comp s.closedEmbedding.isProperMap).isCompact_preimage (isCompact_closedBall _ _)
  have inside:=every_fixed_compact_core_of_an_unmarked_surface_eventually_belongs_to_its_distinguished_component_in_every_fixed_positive_scaled_ball s core D.marks.positive D.marks.shrinks kc zero_lt_one
  filter_upwards [inside.filter_mono D.finer] with i sub w hw
  by_contra! le
  have wc:=sub (show w∈K from mem_closedBall_zero_iff.mpr le)
  change w∈connectedComponentIn ((Y i) ⁻¹' ball 0 1) core at wc
  have eq:=connectedComponentIn_eq wc
  have back:=connectedComponentIn_eq hw
  have seed:D.marks.point i∈connectedComponentIn ((Y i) ⁻¹' ball 0 1) core:=by
    rw [eq,←back]
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨w,hw⟩)
  exact (lt_irrefl (1:ℝ)) ((D.marks.exactOpen i 1).mp seed)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.entire_detached_component_escapes_fixed_physical_balls
