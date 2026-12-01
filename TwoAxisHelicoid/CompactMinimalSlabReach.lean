import TwoAxisHelicoid.RegularMinimalSlabBarrier
import Mathlib.Topology.Order.Compact

namespace TwoAxisHelicoid
open Complex Matrix Set Filter Topology
open scoped Topology

/-- An actual compact minimal patch in a slab, with its boundary on
or outside a sphere, cannot enter three quarters of that sphere while
missing the concentric quarter sphere. All distances are physical dot
products. The proof constructs a minimum of a quadratic barrier. -/
theorem compact_minimal_slab_reaches_inner_ball {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    {K : Set M} (compact : IsCompact K) (continuous : ContinuousOn Y K)
    {V c : Fin 3 → ℝ} {r : ℝ} (positive : 0<r) (unit : V ⬝ᵥ V=1)
    (slab : ∀ q∈K, (V ⬝ᵥ (Y q-c))^2≤r^2/10000)
    (boundary : ∀ q∈K, q∉interior K → r^2≤(Y q-c) ⬝ᵥ (Y q-c))
    {p : M} (inside : p∈K) (near : (Y p-c) ⬝ᵥ (Y p-c)≤9*r^2/16) :
    ∃ q∈interior K, (Y q-c) ⬝ᵥ (Y q-c)<r^2/16 := by
  let f := fun q => quadraticSlabBarrier V (Y q-c)
  have cont : ContinuousOn f K := by
    have cp : ContinuousOn (fun q => Y q-c) K := continuous.sub continuousOn_const
    have cq := spatialDotBilinear.continuous.comp_continuousOn cp
    have ch : ContinuousOn (fun q => V ⬝ᵥ (Y q-c)) K :=
      (spatialDotBilinear V).continuous.comp_continuousOn cp
    exact (cq.clm_apply cp).sub ((continuousOn_const.mul ch).mul ch)
  obtain ⟨q,inK,minimum⟩ := compact.exists_isMinOn ⟨p,inside⟩ cont
  have compare := minimum inside
  change (Y q-c) ⬝ᵥ (Y q-c)-3*(V ⬝ᵥ (Y q-c))*(V ⬝ᵥ (Y q-c))≤
    (Y p-c) ⬝ᵥ (Y p-c)-3*(V ⬝ᵥ (Y p-c))*(V ⬝ᵥ (Y p-c)) at compare
  have interiorQ : q∈interior K := by
    by_contra outside
    have large := boundary q inK outside
    have small := slab q inK
    nlinarith [sq_pos_of_pos positive,sq_nonneg (V ⬝ᵥ (Y p-c))]
  refine ⟨q,interiorQ,?_⟩
  by_contra! large
  have small := slab q inK
  have thin : 9*(V ⬝ᵥ (Y q-c))^2<(Y q-c) ⬝ᵥ (Y q-c) := by
    nlinarith [sq_pos_of_pos positive]
  exact minimal_surface_quadratic_slab_no_minimum regular minimal unit thin
    (minimum.isLocalMin (mem_interior_iff_mem_nhds.mp interiorQ))

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.compact_minimal_slab_reaches_inner_ball
