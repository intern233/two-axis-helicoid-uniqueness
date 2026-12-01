import TwoAxisHelicoid.PositiveHarmonicDiskGradient
import TwoAxisHelicoid.FiniteGaussDifferentialMetric
import TwoAxisHelicoid.ActualNullDifferentialRegularity

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- A positive physical height on the actual conformal minimal disk
controls every directional height derivative relative to physical speed.
The constant uses only the constructed disk radius. -/
theorem finite_gauss_positive_height_tangent_bound {F : ℂ → Fin 3 → ℝ}
    {G : ℂ → ℂ} {R h : ℝ} (Rp : 0<R) (center : F 0=0)
    (analytic : AnalyticOnNhd ℂ G (ball 0 R))
    (derivative : ∀ z∈ball 0 R, HasFDerivAt F (nullRealDerivative (finiteGaussTriple (G z) 1)) z)
    (N : SurfaceEuclideanSpace) (positive : ∀ z∈ball 0 R, 0<⟪N,coordinateToEuclidean (F z)⟫+h)
    (v : ℂ) :
    |⟪N,coordinateToEuclidean (fderiv ℝ F 0 v)⟫| ≤
      (8*h/R)*‖coordinateToEuclidean (fderiv ℝ F 0 v)‖ := by
  have zero : (0:ℂ)∈ball 0 R := mem_ball_self Rp
  let L := (innerSL ℝ N).comp coordinateToEuclidean
  let H := fun z => L (F z)+h
  obtain ⟨_, harmonic, _⟩ := actual_finite_gauss_primitive_regular isOpen_ball analytic derivative
  have hH : HarmonicOnNhd H (ball 0 R) := fun z hz =>
    ((harmonic z hz).comp_CLM L).add (harmonicAt_const h)
  have Hzero : H 0=h := by simp [H, center]
  have hp : 0<h := by simpa only [center, map_zero, inner_zero_right, zero_add] using positive 0 zero
  have dH : HasFDerivAt H (L.comp (nullRealDerivative (finiteGaussTriple (G 0) 1))) 0 :=
    (L.hasFDerivAt.comp 0 (derivative 0 zero)).add_const h
  have gradient := positive_harmonic_disk_gradient Rp hH (by rwa [Hzero])
    (fun z hz => (positive z hz).le) v
  rw [dH.fderiv, Hzero, Real.norm_eq_abs] at gradient
  change |⟪N,coordinateToEuclidean (nullRealDerivative (finiteGaussTriple (G 0) 1) v)⟫|≤_ at gradient
  rw [(derivative 0 zero).fderiv]
  apply gradient.trans
  rw [finite_gauss_differential_speed]
  have factor : (4*h/R)≤(8*h/R)*((1+normSq (G 0))/2) := by
    have nonnegative : 0≤4*h/R := by positivity
    calc
      4*h/R = (4*h/R)*1 := by ring
      _ ≤ (4*h/R)*(1+normSq (G 0)) :=
        mul_le_mul_of_nonneg_left (by linarith [normSq_nonneg (G 0)]) nonnegative
      _ = _ := by ring
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right factor (norm_nonneg v)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.finite_gauss_positive_height_tangent_bound
