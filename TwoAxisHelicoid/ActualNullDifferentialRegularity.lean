import TwoAxisHelicoid.MinimalFiniteGaussDifferential
import TwoAxisHelicoid.CoordinateMeanCurvature
import Mathlib.Analysis.Calculus.MeanValue

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology Matrix InnerProductSpace
open scoped Topology ContDiff

/-- An actual primitive of a regular holomorphic null differential is
real analytic and harmonic. Local primitives are compared by their actual
derivatives; no regularity of the supplied primitive is assumed. -/
theorem actual_holomorphic_null_primitive_regular {Φ : ℂ → Fin 3 → ℂ} {X : ℂ → Fin 3 → ℝ}
    {U : Set ℂ} (openU : IsOpen U) (analytic : AnalyticOnNhd ℂ Φ U)
    (null : ∀ z ∈ U, ComplexNull (Φ z)) (nonzero : ∀ z ∈ U, Φ z ≠ 0)
    (derivative : ∀ z ∈ U, HasFDerivAt X (nullRealDerivative (Φ z)) z) :
    AnalyticOnNhd ℝ X U ∧ HarmonicOnNhd X U ∧
      ∀ z ∈ U, Function.Injective (fderiv ℝ X z) ∧ coordinateMeanCurvature X z = 0 := by
  have localRegular (z : ℂ) (hz : z ∈ U) : AnalyticAt ℝ X z ∧ HarmonicAt X z := by
    obtain ⟨r, rp, sub, Y, center, ay, hy, jets⟩ :=
      holomorphic_null_local_immersion openU analytic null nonzero hz
    let Z := fun w => Y w+X z
    have dZ (w : ℂ) (hw : w ∈ ball z r) : HasFDerivAt Z (nullRealDerivative (Φ w)) w := by
      have h := (ay w hw).differentiableAt.hasFDerivAt.add_const (X z)
      rwa [(jets w hw).1] at h
    have equal : EqOn X Z (ball z r) := isOpen_ball.eqOn_of_fderiv_eq
      (convex_ball z r).isPreconnected
      (fun w hw => (derivative w (sub hw)).differentiableAt.differentiableWithinAt)
      (fun w hw => (dZ w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (derivative w (sub hw)).fderiv.trans (dZ w hw).fderiv.symm)
      (mem_ball_self rp) (by simp [Z, center])
    have germ : X =ᶠ[𝓝 z] Z := by
      filter_upwards [ball_mem_nhds z rp] with w hw
      exact equal hw
    exact ⟨((ay z (mem_ball_self rp)).add analyticAt_const).congr germ.symm,
      (harmonicAt_congr_nhds germ).mpr ((hy z (mem_ball_self rp)).add (harmonicAt_const (X z)))⟩
  refine ⟨fun z hz => (localRegular z hz).1, fun z hz => (localRegular z hz).2, ?_⟩
  intro z hz
  have d := (derivative z hz).fderiv
  refine ⟨by rw [d]; exact nullRealDerivative_injective (null z hz) (nonzero z hz), ?_⟩
  obtain ⟨_, aa, bb, ab⟩ := nullRealDerivative_conformal (null z hz) (nonzero z hz)
  have a : fderiv ℝ X z 1 ⬝ᵥ fderiv ℝ X z 1 = nullMetric (Φ z) := by
    simpa only [d, dotProduct, pow_two] using aa
  have b : fderiv ℝ X z I ⬝ᵥ fderiv ℝ X z I = nullMetric (Φ z) := by
    simpa only [d, dotProduct, pow_two] using bb
  have orth : fderiv ℝ X z 1 ⬝ᵥ fderiv ℝ X z I = 0 := by simpa only [d, dotProduct] using ab
  exact conformal_harmonic_coordinate_mean_curvature_zero (localRegular z hz).2 a b orth

theorem finite_gauss_differential_analytic {g : ℂ → ℂ} {U : Set ℂ}
    (analytic : AnalyticOnNhd ℂ g U) :
    AnalyticOnNhd ℂ (fun z => finiteGaussTriple (g z) 1) U := by
  intro z hz
  have hg := analytic z hz
  apply analyticAt_pi_iff.mpr
  intro j
  fin_cases j <;> dsimp [finiteGaussTriple] <;> fun_prop

theorem actual_finite_gauss_primitive_regular {g : ℂ → ℂ} {X : ℂ → Fin 3 → ℝ}
    {U : Set ℂ} (openU : IsOpen U) (analytic : AnalyticOnNhd ℂ g U)
    (derivative : ∀ z ∈ U, HasFDerivAt X (nullRealDerivative (finiteGaussTriple (g z) 1)) z) :
    AnalyticOnNhd ℝ X U ∧ HarmonicOnNhd X U ∧
      ∀ z ∈ U, Function.Injective (fderiv ℝ X z) ∧ coordinateMeanCurvature X z = 0 := by
  apply actual_holomorphic_null_primitive_regular openU (finite_gauss_differential_analytic analytic)
    (fun z _ => finiteGaussTriple_null (g z) 1) _ derivative
  intro z _ zero
  have h := finiteGaussTriple_horizontal (g z) 1
  rw [zero] at h
  norm_num [nullHorizontalMinus] at h

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.actual_holomorphic_null_primitive_regular
#print axioms TwoAxisHelicoid.actual_finite_gauss_primitive_regular
