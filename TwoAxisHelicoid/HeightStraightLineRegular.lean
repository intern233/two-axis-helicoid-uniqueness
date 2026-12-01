import TwoAxisHelicoid.AnalyticEmbeddedDefiningEquation
import TwoAxisHelicoid.HeightCriticalLocal

/-!
The physical coordinate changes regularly along an actual straight line.

A local analytic inverse of the embedded surface lifts the given spatial
line; differentiating that lift proves nonvanishing of the corresponding
actual differential. No regularity of the line's surface parameter is
assumed, and no end structure is used.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Filter Topology InnerProductSpace
open scoped Topology ContDiff Manifold

/-- A spatial line contained in an embedded analytic surface supplies
nonzero coordinate differential whenever that coordinate of its direction
is nonzero. The surface parameter of the line is constructed. -/
theorem embedded_line_coordinate_regular {M : Type*} [TopologicalSpace M]
    {X : M → Fin 3 → ℝ} (embedded : IsEmbedding X)
    (e : OpenPartialHomeomorph M ℂ) {p : M} (source : p ∈ e.source)
    (analytic : AnalyticAt ℝ (X ∘ e.symm) (e p))
    (regular : Function.Injective (fderiv ℝ (X ∘ e.symm) (e p)))
    (P V : Fin 3 → ℝ) (line : ∀ t : ℝ, P + t • V ∈ range X)
    {t : ℝ} (point : X p = P + t • V) {j : Fin 3} (direction : V j ≠ 0) :
    immersionComplexCoefficient (X ∘ e.symm) (e p) j ≠ 0 := by
  obtain ⟨τ, analyticτ, atPoint, inverse⟩ :=
    embedded_surface_local_analytic_inverse embedded e source analytic regular
  let A : ℝ → Fin 3 → ℝ := fun r => P + r • V
  have analyticA : AnalyticAt ℝ A t := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have atBase : A t = X p := point.symm
  have along : Tendsto A (𝓝 t) (𝓝[range X] (X p)) :=
    tendsto_nhdsWithin_iff.mpr ⟨atBase ▸ analyticA.continuousAt.tendsto,
      Eventually.of_forall line⟩
  let σ := τ ∘ A
  have analyticσ : AnalyticAt ℝ σ t :=
    (show AnalyticAt ℝ τ (A t) by rwa [atBase]).comp analyticA
  have base : σ t = e p := by change τ (A t) = _; rw [atBase, atPoint]
  have lifted : ∀ᶠ r in 𝓝 t, (X ∘ e.symm) (σ r) = A r := along.eventually inverse
  have derivative := immersionComplexCoefficient_hasFDerivAt analytic.differentiableAt
  have atLift : HasFDerivAt (X ∘ e.symm)
      (nullRealDerivative (immersionComplexCoefficient (X ∘ e.symm) (e p))) (σ t) := by
    rw [base]
    exact derivative
  have composite := atLift.comp_hasDerivAt t analyticσ.differentiableAt.hasDerivAt
  have lineDerivative : HasDerivAt A V t := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [A, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, id_eq] using
      ((hasDerivAt_id t).mul_const (V j)).const_add (P j)
  have liftedEq : (X ∘ e.symm) ∘ σ =ᶠ[𝓝 t] A := lifted
  have same : nullRealDerivative (immersionComplexCoefficient (X ∘ e.symm) (e p))
      (deriv σ t) = V := (composite.congr_of_eventuallyEq liftedEq.symm).unique lineDerivative
  intro zero
  have coordinate := congrFun same j
  simp only [nullRealDerivative_apply, zero, mul_zero, zero_re] at coordinate
  exact direction coordinate.symm

/-- At every point of the actual vertical axis, the physical height
differential is nonzero in the harmonic atlas. -/
theorem physical_vertical_axis_height_regular {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {X : M → Fin 3 → ℝ} (embedded : IsEmbedding X)
    (charts : ∀ e ∈ atlas ℂ M, HarmonicImmersionChart X e)
    (axis : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range X)
    {p : M} {t : ℝ} (point : X p = ![0, 0, t]) :
    immersionComplexCoefficient (X ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) 2 ≠ 0 := by
  let e := chartAt ℂ p
  have ep : p ∈ e.source := mem_chart_source ℂ p
  have data := charts e (chart_mem_atlas ℂ p) (e p) (e.map_source ep)
  apply embedded_line_coordinate_regular embedded e ep
    (analyticAt_pi_iff.mpr (fun j => _root_.HarmonicAt.analyticAt (data.1 j))) data.2.2
    0 ![0, 0, 1] _ (t := t) _ (j := 2) (by norm_num)
  · intro r
    convert axis r using 1
    ext j
    fin_cases j <;> simp
  · convert point using 1
    ext j
    fin_cases j <;> simp

/-- Every height has exactly one point on the vertical axis, and that
point has a genuine local height coordinate on the surface. -/
theorem physical_vertical_axis_height_charts {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    {X : M → Fin 3 → ℝ} (embedded : IsEmbedding X)
    (charts : ∀ e ∈ atlas ℂ M, HarmonicImmersionChart X e)
    (axis : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range X) (t : ℝ) :
    ∃ p : M, X p = ![0, 0, t] ∧
      (∀ q : M, X q = ![0, 0, t] → q = p) ∧
      ∃ e : OpenPartialHomeomorph M (ℝ × ℝ), p ∈ e.source ∧
        ∀ w ∈ e.target, X (e.symm w) 2 = w.2 := by
  obtain ⟨p, point⟩ := axis t
  exact ⟨p, point, fun q hq => embedded.injective (hq.trans point.symm),
    physical_height_regular_point_chart charts
      (physical_vertical_axis_height_regular embedded charts axis point)⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.embedded_line_coordinate_regular
#print axioms TwoAxisHelicoid.physical_vertical_axis_height_charts
