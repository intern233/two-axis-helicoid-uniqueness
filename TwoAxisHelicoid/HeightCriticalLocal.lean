import TwoAxisHelicoid.PhysicalHeightCriticalFiniteness
import TwoAxisHelicoid.AnalyticEquationLocalCharts
import TwoAxisHelicoid.TiltedHeightRegularCoordinates

/-!
Local height regularity without a compactified or asymptotic end.

For a nonconstant height of an actual harmonic immersion, height critical
points are isolated and finite on each compact set. This does not assert
that all critical points lie in one compact set: that is a separate end
theorem, needed in the Bernstein--Breiner argument.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Filter Topology Metric InnerProductSpace
open scoped Topology ContDiff Manifold

private theorem scalar_coefficient_zero_near_gives_local_constant
    {f : ℂ → ℝ} {z : ℂ} (harmonic : ∀ᶠ w in 𝓝 z, HarmonicAt f w)
    (zero : scalarComplexCoefficient f =ᶠ[𝓝 z] 0) :
    ∀ᶠ w in 𝓝 z, f w = f z := by
  obtain ⟨r, hr, inside⟩ := Metric.mem_nhds_iff.mp (harmonic.and zero)
  have diff (w : ℂ) (hw : w ∈ ball z r) : DifferentiableAt ℝ f w :=
    (_root_.HarmonicAt.analyticAt (inside hw).1).differentiableAt
  have derivative : EqOn (fderiv ℝ f) 0 (ball z r) := by
    intro w hw
    rw [(scalarComplexCoefficient_hasFDerivAt (diff w hw)).fderiv, (inside hw).2]
    ext v
    simp [realCoefficientDerivative]
  filter_upwards [ball_mem_nhds z hr] with w hw
  exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball z r).isPreconnected
    (fun u hu => (diff u hu).differentiableWithinAt) derivative hw (mem_ball_self hr)

/-- A nonconstant actual height has locally isolated critical points.
Only the harmonic atlas and connectedness are used, with no end hypothesis. -/
theorem physical_height_critical_locally_isolated {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M] [PreconnectedSpace M]
    {X : M → Fin 3 → ℝ}
    (charts : ∀ e ∈ atlas ℂ M, HarmonicImmersionChart X e)
    (nonconstant : ∃ p q : M, X p 2 ≠ X q 2) (p : M) :
    ∀ᶠ q in 𝓝 p,
      immersionComplexCoefficient (X ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) 2 = 0 → q = p := by
  let e := chartAt ℂ p
  let f : ℂ → ℝ := fun z => X (e.symm z) 2
  have ep : p ∈ e.source := mem_chart_source ℂ p
  have et : e p ∈ e.target := e.map_source ep
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M := IsManifold.chart_mem_maximalAtlas p
  have an : AnalyticAt ℂ (scalarComplexCoefficient f) (e p) :=
    scalarComplexCoefficient_analyticAt ((charts e (chart_mem_atlas ℂ p) _ et).1 2)
  rcases an.eventually_eq_zero_or_eventually_ne_zero with zero | isolated
  · have harmonic : ∀ᶠ z in 𝓝 (e p), HarmonicAt f z := by
      filter_upwards [e.open_target.mem_nhds et] with z hz
      exact (charts e (chart_mem_atlas ℂ p) z hz).1 2
    have localConstant := scalar_coefficient_zero_near_gives_local_constant harmonic zero
    have seed : (fun q : M => X q 2 - X p 2) =ᶠ[𝓝 p] 0 := by
      filter_upwards [e.open_source.mem_nhds ep, (e.continuousAt ep).eventually localConstant]
        with q hq eq
      change X (e.symm (e q)) 2 = X (e.symm (e p)) 2 at eq
      rw [e.left_inv hq, e.left_inv ep] at eq
      exact sub_eq_zero.mpr eq
    have all : ∀ q : M, X q 2 - X p 2 = 0 := by
      apply analytic_equation_continues_in_local_charts _ seed
      intro q
      let d := chartAt ℂ q
      have dq : q ∈ d.source := mem_chart_source ℂ q
      refine ⟨d, dq, ?_⟩
      exact (_root_.HarmonicAt.analyticAt
        ((charts d (chart_mem_atlas ℂ q) _ (d.map_source dq)).1 2)).sub analyticAt_const
    obtain ⟨q, r, neq⟩ := nonconstant
    exact (neq ((sub_eq_zero.mp (all q)).trans (sub_eq_zero.mp (all r)).symm)).elim
  · have near := (e.continuousAt ep).eventually (eventually_nhdsWithin_iff.mp isolated)
    filter_upwards [e.open_source.mem_nhds ep, near] with q hq nonzero
    intro critical
    by_contra different
    have eq : immersionComplexCoefficient (X ∘ e.symm) (e q) 2 = 0 :=
      (physical_height_zero_chart_iff charts q
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ,ℂ)) q) he
        (mem_chart_source ℂ q) hq).mp critical
    exact nonzero (fun h => different (e.injOn hq ep h)) eq

/-- Compact sets contain only finitely many critical points of a
nonconstant physical height. There is no assumption that the end is regular. -/
theorem physical_height_critical_finite_on_compact {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M] [PreconnectedSpace M]
    {X : M → Fin 3 → ℝ}
    (charts : ∀ e ∈ atlas ℂ M, HarmonicImmersionChart X e)
    (nonconstant : ∃ p q : M, X p 2 ≠ X q 2)
    {K : Set M} (compact : IsCompact K) :
    {p ∈ K | immersionComplexCoefficient (X ∘ (chartAt ℂ p).symm)
      (chartAt ℂ p p) 2 = 0}.Finite := by
  classical
  let P : Set M := {p | immersionComplexCoefficient (X ∘ (chartAt ℂ p).symm)
    (chartAt ℂ p p) 2 = 0}
  have neighborhoods (p : M) :
      ∃ U : Set M, (∀ q ∈ U, q ∈ P → q = p) ∧ IsOpen U ∧ p ∈ U :=
    mem_nhds_iff.mp (physical_height_critical_locally_isolated charts nonconstant p)
  choose U sub op mem using neighborhoods
  have covers : K ⊆ ⋃ p, U p := fun p _ => mem_iUnion.mpr ⟨p, mem p⟩
  obtain ⟨s, hs⟩ := compact.elim_finite_subcover U op covers
  apply s.finite_toSet.subset
  intro p hp
  obtain ⟨q, inS⟩ := mem_iUnion.mp (hs hp.1)
  obtain ⟨member, inU⟩ := mem_iUnion.mp inS
  exact (sub q p inU hp.2).symm ▸ member

/-- The complement of the physical critical locus is open. -/
theorem physical_height_regular_locus_isOpen {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M] [PreconnectedSpace M]
    {X : M → Fin 3 → ℝ}
    (charts : ∀ e ∈ atlas ℂ M, HarmonicImmersionChart X e)
    (nonconstant : ∃ p q : M, X p 2 ≠ X q 2) :
    IsOpen {p | immersionComplexCoefficient (X ∘ (chartAt ℂ p).symm)
      (chartAt ℂ p p) 2 ≠ 0} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  filter_upwards [physical_height_critical_locally_isolated charts nonconstant p] with q hq
  intro critical
  exact hp ((hq critical) ▸ critical)

/-- At every regular point there is a genuine surface chart whose second
coordinate is the unshifted physical height. -/
theorem physical_height_regular_point_chart {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    {X : M → Fin 3 → ℝ}
    (charts : ∀ e ∈ atlas ℂ M, HarmonicImmersionChart X e)
    {p : M} (regular : immersionComplexCoefficient (X ∘ (chartAt ℂ p).symm)
      (chartAt ℂ p p) 2 ≠ 0) :
    ∃ e : OpenPartialHomeomorph M (ℝ × ℝ), p ∈ e.source ∧
      ∀ w ∈ e.target, X (e.symm w) 2 = w.2 := by
  let d := chartAt ℂ p
  have dp : p ∈ d.source := mem_chart_source ℂ p
  have smooth : ContDiffAt ℝ ∞ (fun z => X (d.symm z) 2) (d p) :=
    (_root_.HarmonicAt.analyticAt
      ((charts d (chart_mem_atlas ℂ p) _ (d.map_source dp)).1 2)).contDiffAt
  apply surface_height_chart_of_parameter (h := fun q => X q 2) d dp smooth
  intro zero
  change fderiv ℝ (fun z => X (d.symm z) 2) (d p) = 0 at zero
  apply regular
  change scalarComplexCoefficient (fun z => X (d.symm z) 2) (d p) = 0
  simp [scalarComplexCoefficient, zero]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.physical_height_critical_finite_on_compact
#print axioms TwoAxisHelicoid.physical_height_regular_point_chart
