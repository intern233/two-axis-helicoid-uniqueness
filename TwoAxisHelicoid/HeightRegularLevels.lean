import TwoAxisHelicoid.HeightCriticalLocal
import TwoAxisHelicoid.RegularHeightComponentObstruction

/-!
Global regular heights before an end theorem.

Properness upgrades compact finiteness of the physical critical locus to
countability. Outside the resulting countable set of critical heights, the
entire height fiber has real local charts. This is a global regular-value
conclusion, but does not determine how many of its components diverge.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Filter Topology Metric
open scoped Topology ContDiff Manifold

/-- For a proper harmonic immersion, critical points of a nonconstant
physical height form a countable set, without any end hypothesis. -/
theorem physical_height_critical_countable {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M] [PreconnectedSpace M]
    {X : M → Fin 3 → ℝ} (proper : IsProperMap X)
    (charts : ∀ e ∈ atlas ℂ M, HarmonicImmersionChart X e)
    (nonconstant : ∃ p q : M, X p 2 ≠ X q 2) :
    {p : M | immersionComplexCoefficient (X ∘ (chartAt ℂ p).symm)
      (chartAt ℂ p p) 2 = 0}.Countable := by
  let P : Set M := {p | immersionComplexCoefficient (X ∘ (chartAt ℂ p).symm)
    (chartAt ℂ p p) 2 = 0}
  let K (n : ℕ) : Set M := X ⁻¹' closedBall (0 : Fin 3 → ℝ) (n : ℝ)
  have finite (n : ℕ) : {p ∈ K n | p ∈ P}.Finite :=
    physical_height_critical_finite_on_compact charts nonconstant
      (proper.isCompact_preimage (isCompact_closedBall _ _))
  have cover : P ⊆ ⋃ n : ℕ, {p ∈ K n | p ∈ P} := by
    intro p hp
    obtain ⟨n, hn⟩ := exists_nat_gt ‖X p‖
    refine mem_iUnion.mpr ⟨n, ?_, hp⟩
    change X p ∈ closedBall (0 : Fin 3 → ℝ) (n : ℝ)
    rw [mem_closedBall_zero_iff]
    exact hn.le
  exact (countable_iUnion fun n => (finite n).countable).mono cover

/-- All exceptional heights lie in an actual countable image of the
critical points. Every point on every other entire level is regular. -/
theorem physical_height_countable_exceptional_values {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M] [PreconnectedSpace M]
    {X : M → Fin 3 → ℝ} (proper : IsProperMap X)
    (charts : ∀ e ∈ atlas ℂ M, HarmonicImmersionChart X e)
    (nonconstant : ∃ p q : M, X p 2 ≠ X q 2) :
    ∃ B : Set ℝ, B.Countable ∧ ∀ c ∉ B, ∀ p : M, X p 2 = c →
      immersionComplexCoefficient (X ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) 2 ≠ 0 := by
  let P : Set M := {p | immersionComplexCoefficient (X ∘ (chartAt ℂ p).symm)
    (chartAt ℂ p p) 2 = 0}
  refine ⟨(fun p => X p 2) '' P,
    (physical_height_critical_countable proper charts nonconstant).image _, ?_⟩
  intro c outside p height critical
  exact outside ⟨p, critical, height⟩

/-- A component of a regular physical height level is an open,
locally path connected part of that level. The charts refer to the actual
level subspace, not an abstract collection of curves. -/
theorem physical_regular_height_component {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    {X : M → Fin 3 → ℝ}
    (charts : ∀ e ∈ atlas ℂ M, HarmonicImmersionChart X e)
    {c : ℝ} (x : (fun p : M => X p 2) ⁻¹' {c})
    (regular : ∀ q ∈ connectedComponent x,
      immersionComplexCoefficient (X ∘ (chartAt ℂ q.1).symm) (chartAt ℂ q.1 q.1) 2 ≠ 0) :
    IsOpen (connectedComponent x) ∧ LocallyPathConnectedSpace (connectedComponent x) := by
  apply regular_component_locally_path_connected x
  intro q hq
  obtain ⟨e, source, height⟩ := physical_height_regular_point_chart charts (regular q hq)
  exact chart_on_regular_height_slice q e source height

/-- Except at countably many real heights, the full level has genuine
real local charts and all its connected components have the corresponding
local path topology. No asymptotic decomposition is used. -/
theorem physical_height_generic_level_topology {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M] [PreconnectedSpace M]
    {X : M → Fin 3 → ℝ} (proper : IsProperMap X)
    (charts : ∀ e ∈ atlas ℂ M, HarmonicImmersionChart X e)
    (nonconstant : ∃ p q : M, X p 2 ≠ X q 2) :
    ∃ B : Set ℝ, B.Countable ∧ ∀ c ∉ B,
      (∀ p : (fun q : M => X q 2) ⁻¹' {c},
        ∃ e : OpenPartialHomeomorph ((fun q : M => X q 2) ⁻¹' {c}) ℝ, p ∈ e.source) ∧
      (∀ p : (fun q : M => X q 2) ⁻¹' {c},
        IsOpen (connectedComponent p) ∧ LocallyPathConnectedSpace (connectedComponent p)) := by
  obtain ⟨B, count, regular⟩ := physical_height_countable_exceptional_values proper charts nonconstant
  refine ⟨B, count, ?_⟩
  intro c outside
  constructor
  · intro p
    obtain ⟨e, source, height⟩ :=
      physical_height_regular_point_chart charts (regular c outside p.1 p.2)
    exact chart_on_regular_height_slice p e source height
  · intro p
    exact physical_regular_height_component charts p
      (fun q _ => regular c outside q.1 q.2)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.physical_height_critical_countable
#print axioms TwoAxisHelicoid.physical_height_generic_level_topology
