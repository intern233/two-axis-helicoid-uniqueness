/- Local adaptation, 2026-11-27: copied under Apache-2.0 from
qinz1yang/differential-geometry at 13c41a632efb8fbf93101c8a20f2a9214ab33240.
Import paths are relocated and autoImplicit=false is made explicit,
matching the upstream lakefile; mathematical namespaces and theorem
statements are retained. See SOURCE_MAP.json and
MODIFICATIONS.md at TwoAxisHelicoid/Vendor/Plateau. -/
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Normed.Module.Convex

set_option autoImplicit false

section

open Set Metric

namespace DifferentialGeometry.Analysis

theorem ball_infDist_frontier_subset_of_isOpen
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (hfrontier : (frontier U).Nonempty) :
    ball x (infDist x (frontier U)) ⊆ U := by
  let V := ball x (infDist x (frontier U))
  have hxn : x ∉ frontier U := by
    rw [hU.frontier_eq]
    exact fun h => h.2 hx
  have hd : 0 < infDist x (frontier U) :=
    (isClosed_frontier.notMem_iff_infDist_pos hfrontier).mp hxn
  have hdis : Disjoint (frontier U) V := (disjoint_ball_infDist (x := x) (s := frontier U)).symm
  let _ : PreconnectedSpace V :=
    Subtype.preconnectedSpace (convex_ball x (infDist x (frontier U))).isPreconnected
  have hc : IsClopen (Subtype.val ⁻¹' U : Set V) := isClopen_preimage_val hU hdis
  have he : (Subtype.val ⁻¹' U : Set V) = univ := hc.eq_univ ⟨⟨x, mem_ball_self hd⟩, hx⟩
  intro y hy
  have hmem : (⟨y, hy⟩ : V) ∈ (Subtype.val ⁻¹' U : Set V) := he ▸ mem_univ _
  exact hmem

end DifferentialGeometry.Analysis

end
