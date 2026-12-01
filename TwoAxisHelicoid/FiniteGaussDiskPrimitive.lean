import TwoAxisHelicoid.ActualNullDifferentialRegularity

namespace TwoAxisHelicoid
open Complex Set Metric InnerProductSpace
open scoped Topology ContDiff

/-- A holomorphic Gauss function on a whole disk supplies an actual
normalized minimal immersion on that disk. The primitive is constructed,
not postulated as part of the data. -/
theorem finite_gauss_disk_primitive {g : ℂ → ℂ} {a : ℂ} {r : ℝ}
    (analytic : AnalyticOnNhd ℂ g (ball a r)) :
    ∃ X : ℂ → Fin 3 → ℝ, X a = 0 ∧
      AnalyticOnNhd ℝ X (ball a r) ∧ HarmonicOnNhd X (ball a r) ∧
      ∀ z ∈ ball a r,
        HasFDerivAt X (nullRealDerivative (finiteGaussTriple (g z) 1)) z ∧
        Function.Injective (fderiv ℝ X z) ∧ coordinateMeanCurvature X z = 0 := by
  let Φ := fun z => finiteGaussTriple (g z) 1
  have differential : DifferentiableOn ℂ Φ (ball a r) :=
    (finite_gauss_differential_analytic analytic).differentiableOn
  obtain ⟨F, center, derivative⟩ := differential.isExactOn_ball.with_val_at a 0
  let X := fun z => coordinateRealPart (F z)
  have dX (z : ℂ) (hz : z ∈ ball a r) :
      HasFDerivAt X (nullRealDerivative (finiteGaussTriple (g z) 1)) z :=
    realPart_primitive_hasFDerivAt (derivative z hz)
  obtain ⟨smooth, harmonic, regular⟩ := actual_finite_gauss_primitive_regular isOpen_ball analytic dX
  refine ⟨X, ?_, smooth, harmonic, fun z hz => ⟨dX z hz, regular z hz⟩⟩
  change coordinateRealPart (F a) = 0
  rw [center, map_zero]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.finite_gauss_disk_primitive
