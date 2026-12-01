import TwoAxisHelicoid.HeightCriticalLocal
import TwoAxisHelicoid.HarmonicLocalMaximum

/-!
Height levels cannot enclose a compact surface region.

These are consequences of the actual harmonic charts and analytic
continuation. No end regularity, curvature estimate, or asymptotic model
is assumed. The conclusion excludes compact domains bounded by one
height level; it does not classify nonseparating closed level curves.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Filter Topology InnerProductSpace
open scoped Topology ContDiff Manifold

/-- A harmonic function on a connected complex surface that is constant
near one point is constant everywhere. -/
theorem surface_harmonic_local_constant_global {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M] [PreconnectedSpace M]
    {h : M → ℝ}
    (harmonic : ∀ p : M, HarmonicAt (h ∘ (chartAt ℂ p).symm) (chartAt ℂ p p))
    {p : M} (constant : ∀ᶠ q in 𝓝 p, h q = h p) : ∀ q : M, h q = h p := by
  have seed : (fun q : M => h q - h p) =ᶠ[𝓝 p] 0 := by
    filter_upwards [constant] with q hq using sub_eq_zero.mpr hq
  have all : ∀ q : M, h q - h p = 0 := by
    apply analytic_equation_continues_in_local_charts _ seed
    intro q
    refine ⟨chartAt ℂ q, mem_chart_source ℂ q, ?_⟩
    exact (_root_.HarmonicAt.analyticAt (harmonic q)).sub analyticAt_const
  exact fun q => sub_eq_zero.mp (all q)

/-- A nonconstant harmonic function on the actual connected surface
cannot have a local maximum. -/
theorem surface_harmonic_nonconstant_no_local_max {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M] [PreconnectedSpace M]
    {h : M → ℝ}
    (harmonic : ∀ p : M, HarmonicAt (h ∘ (chartAt ℂ p).symm) (chartAt ℂ p p))
    (nonconstant : ∃ p q : M, h p ≠ h q) (p : M) : ¬ IsLocalMax h p := by
  intro maximum
  let e := chartAt ℂ p
  have source : p ∈ e.source := mem_chart_source ℂ p
  have back : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
    simpa only [e.left_inv source] using
      (e.symm.continuousAt (e.map_source source)).tendsto
  have localMax : IsLocalMax (h ∘ e.symm) (e p) := by
    change ∀ᶠ z in 𝓝 (e p), h (e.symm z) ≤ h (e.symm (e p))
    rw [e.left_inv source]
    exact back.eventually maximum
  have plateau := harmonic_eventually_constant_at_local_max (harmonic p) localMax
  have constant : ∀ᶠ q in 𝓝 p, h q = h p := by
    filter_upwards [e.open_source.mem_nhds source,
      (e.continuousAt source).eventually plateau] with q hq same
    change h (e.symm (e q)) = h (e.symm (e p)) at same
    rwa [e.left_inv hq, e.left_inv source] at same
  have all := surface_harmonic_local_constant_global harmonic constant
  obtain ⟨q, r, different⟩ := nonconstant
  exact different ((all q).trans (all r).symm)

/-- Maximum principle for an arbitrary compact set, with its actual
topological boundary. No disk or regular-boundary hypothesis is needed. -/
theorem surface_harmonic_compact_boundary_upper {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M] [PreconnectedSpace M]
    {h : M → ℝ}
    (harmonic : ∀ p : M, HarmonicAt (h ∘ (chartAt ℂ p).symm) (chartAt ℂ p p))
    (nonconstant : ∃ p q : M, h p ≠ h q)
    {K : Set M} (compact : IsCompact K) (continuous : ContinuousOn h K)
    {b : ℝ} (boundary : ∀ p ∈ K, p ∉ interior K → h p ≤ b) :
    ∀ p ∈ K, h p ≤ b := by
  intro p hp
  by_contra! above
  obtain ⟨q, hq, maximum⟩ := compact.exists_isMaxOn ⟨p, hp⟩ continuous
  have inner : q ∈ interior K := by
    by_contra outside
    exact above.not_ge ((maximum hp).trans (boundary q hq outside))
  apply surface_harmonic_nonconstant_no_local_max harmonic nonconstant q
  filter_upwards [mem_interior_iff_mem_nhds.mp inner] with r hr using maximum hr

/-- Boundary height bounds control the height on the entire compact set. -/
theorem surface_harmonic_compact_boundary_range {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M] [PreconnectedSpace M]
    {h : M → ℝ}
    (harmonic : ∀ p : M, HarmonicAt (h ∘ (chartAt ℂ p).symm) (chartAt ℂ p p))
    (nonconstant : ∃ p q : M, h p ≠ h q)
    {K : Set M} (compact : IsCompact K) (continuous : ContinuousOn h K)
    {a b : ℝ} (boundary : ∀ p ∈ K, p ∉ interior K → a ≤ h p ∧ h p ≤ b) :
    ∀ p ∈ K, a ≤ h p ∧ h p ≤ b := by
  have negative : ∃ p q : M, -h p ≠ -h q := by
    obtain ⟨p, q, different⟩ := nonconstant
    exact ⟨p, q, fun same => different (neg_injective same)⟩
  have lower := surface_harmonic_compact_boundary_upper
    (h := fun p => -h p) (fun p => (harmonic p).neg) negative compact continuous.neg
    (b := -a) (fun p hp outside => neg_le_neg ((boundary p hp outside).1))
  have upper := surface_harmonic_compact_boundary_upper harmonic nonconstant compact
    continuous (fun p hp outside => (boundary p hp outside).2)
  exact fun p hp => ⟨neg_le_neg_iff.mp (lower p hp), upper p hp⟩

/-- A single height level cannot bound a compact set with nonempty
interior on a connected surface with nonconstant harmonic height. -/
theorem surface_harmonic_no_compact_level_domain {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M] [PreconnectedSpace M]
    {h : M → ℝ}
    (harmonic : ∀ p : M, HarmonicAt (h ∘ (chartAt ℂ p).symm) (chartAt ℂ p p))
    (nonconstant : ∃ p q : M, h p ≠ h q)
    {K : Set M} (compact : IsCompact K) (continuous : ContinuousOn h K)
    (inside : (interior K).Nonempty) (c : ℝ) :
    ∃ p ∈ K, p ∉ interior K ∧ h p ≠ c := by
  by_contra! same
  have range := surface_harmonic_compact_boundary_range harmonic nonconstant compact
    continuous (a := c) (b := c) (fun p hp outside => by rw [same p hp outside]; exact ⟨le_rfl, le_rfl⟩)
  obtain ⟨p, hp⟩ := inside
  have equal (q : M) (hq : q ∈ K) : h q = c := le_antisymm (range q hq).2 (range q hq).1
  apply surface_harmonic_nonconstant_no_local_max harmonic nonconstant p
  filter_upwards [mem_interior_iff_mem_nhds.mp hp] with q hq
  rw [equal q hq, equal p (interior_subset hp)]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.surface_harmonic_nonconstant_no_local_max
#print axioms TwoAxisHelicoid.surface_harmonic_no_compact_level_domain
