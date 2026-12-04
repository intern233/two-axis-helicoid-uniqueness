import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.SeparatedMap
import Mathlib.Analysis.Convex.Topology
noncomputable section
namespace TwoAxisHelicoid.Paper
open Metric Set Filter Function Topology
open scoped Topology
/-- An actual interval of real values on which a single continuous inverse
of the height coordinate has been selected. -/
structure PhysicalRealIntervalBranch {M : Type*} [TopologicalSpace M] (f : M → ℝ) where
  domain : Set ℝ
  open_domain : IsOpen domain
  convex_domain : Convex ℝ domain
  lift : ℝ → M
  cont : ContinuousOn lift domain
  right_inv : ∀ t∈domain, f (lift t)=t

theorem PhysicalRealIntervalBranch.overlap {M : Type*} [TopologicalSpace M] [T2Space M]
    {f : M → ℝ} (localCoord : IsLocalHomeomorph f) (b c : PhysicalRealIntervalBranch f)
    {t : ℝ} (tb : t∈b.domain) (tc : t∈c.domain) (seed : b.lift t = c.lift t) :
    EqOn b.lift c.lift (b.domain ∩ c.domain) := by
  apply (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn localCoord.isLocallyInjective
    (b.convex_domain.inter c.convex_domain).isPreconnected (b.cont.mono inter_subset_left) (c.cont.mono inter_subset_right)
    (fun w hw => (b.right_inv w hw.1).trans (c.right_inv w hw.2).symm) ⟨tb,tc⟩ seed

/-- Inverse branches whose continuous lifts agree once glue on their
whole overlap, giving a true larger interval branch. -/
theorem PhysicalRealIntervalBranch.join {M : Type*} [TopologicalSpace M] [T2Space M]
    {f : M → ℝ} (localCoord : IsLocalHomeomorph f) (b c : PhysicalRealIntervalBranch f)
    {t : ℝ} (tb : t∈b.domain) (tc : t∈c.domain) (seed : b.lift t = c.lift t) :
    ∃ d : PhysicalRealIntervalBranch f, d.domain=b.domain ∪ c.domain ∧
      EqOn d.lift b.lift b.domain ∧ EqOn d.lift c.lift c.domain := by
  classical
  let g := fun w => if w∈b.domain then b.lift w else c.lift w
  have e1 : EqOn g b.lift b.domain := fun w hw => by simp [g,hw]
  have both := b.overlap localCoord c tb tc seed
  have e2 : EqOn g c.lift c.domain := by
    intro w wc
    by_cases wb : w∈b.domain
    · exact (e1 wb).trans (both ⟨wb,wc⟩)
    · simp [g,wb]
  have conn := IsPreconnected.union t tb tc b.convex_domain.isPreconnected c.convex_domain.isPreconnected
  refine ⟨⟨_,b.open_domain.union c.open_domain,Real.convex_iff_isPreconnected.mpr conn,g,?_,?_⟩,rfl,e1,e2⟩
  · intro w hw
    rcases hw with wb|wc
    · exact ((b.cont.congr e1).continuousAt (b.open_domain.mem_nhds wb)).continuousWithinAt
    · exact ((c.cont.congr e2).continuousAt (c.open_domain.mem_nhds wc)).continuousWithinAt
  · intro w hw
    rcases hw with wb|wc
    · rw [e1 wb,b.right_inv w wb]
    · rw [e2 wc,c.right_inv w wc]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.PhysicalRealIntervalBranch.join
