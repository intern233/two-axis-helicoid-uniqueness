import TwoAxisHelicoid.PositiveHolomorphicSecondDerivative
import TwoAxisHelicoid.LocalFiniteGaussCurvature

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology InnerProductSpace
open scoped Topology ContDiff

/-- The actual third coordinate of a normalized finite-Gauss immersion
has a holomorphic height potential whose derivative is the measured
Gauss function. No primitive is supplied as a hypothesis. -/
theorem finite_gauss_actual_height_potential {X : ℂ → Fin 3 → ℝ} {G : ℂ → ℂ}
    {R h : ℝ} (analytic : AnalyticOnNhd ℂ G (ball 0 R))
    (derivative : ∀ z∈ball 0 R, HasFDerivAt X (nullRealDerivative (finiteGaussTriple (G z) 1)) z) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball 0 R) ∧
      ∀ z∈ball 0 R, (F z).re=X z 2+h ∧ deriv F z=G z := by
  obtain ⟨_,harmonic,_⟩ := actual_finite_gauss_primitive_regular isOpen_ball analytic derivative
  let H := fun z => X z 2+h
  have hH : HarmonicOnNhd H (ball 0 R) := fun z hz =>
    ((harmonic z hz).comp_CLM (ContinuousLinearMap.proj 2)).add (harmonicAt_const h)
  obtain ⟨F,hF,realpart⟩ := hH.exists_analyticOnNhd_ball_re_eq
  refine ⟨F,hF,?_⟩
  intro z hz
  refine ⟨realpart hz,?_⟩
  have germ : H =ᶠ[𝓝 z] reCLM ∘ F := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (realpart hw).symm
  have dF := (reCLM.hasFDerivAt.comp z
    (((hF z hz).differentiableAt.hasDerivAt.hasFDerivAt).restrictScalars ℝ)).congr_of_eventuallyEq germ
  have dG := ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => ℝ) 2).hasFDerivAt.comp z
    (derivative z hz)).add_const h
  have equality := dF.unique dG
  have real := DFunLike.congr_fun equality 1
  have imaginary := DFunLike.congr_fun equality I
  change (1*deriv F z).re=(1*(G z*1)).re at real
  change (I*deriv F z).re=(I*(G z*1)).re at imaginary
  simp only [one_mul,mul_one] at real
  simp only [mul_one,mul_re,I_re,I_im,zero_mul,one_mul,zero_sub] at imaginary
  exact Complex.ext real (neg_injective imaginary)

/-- A positive physical height gives an explicit curvature bound on a
normalized conformal minimal disk. Unlike a compactness-only estimate,
the constant and its dependence on the actual center height are explicit. -/
theorem finite_gauss_positive_height_curvature {X : ℂ → Fin 3 → ℝ} {G : ℂ → ℂ}
    {R h : ℝ} (Rp : 0<R) (analytic : AnalyticOnNhd ℂ G (ball 0 R))
    (derivative : ∀ z∈ball 0 R, HasFDerivAt X (nullRealDerivative (finiteGaussTriple (G z) 1)) z)
    (positive : ∀ z∈ball 0 R, 0<X z 2+h) :
    chartCurvatureScale X 0≤384*(X 0 2+h)/R^2 := by
  obtain ⟨F,hF,identity⟩ := finite_gauss_actual_height_potential (h:=h) analytic derivative
  have zero : (0:ℂ)∈ball 0 R := mem_ball_self Rp
  have equal : deriv F =ᶠ[𝓝 0] G := by
    filter_upwards [ball_mem_nhds (0:ℂ) Rp] with z hz
    exact (identity z hz).2
  have estimate := positive_real_part_second_derivative Rp hF (fun z hz => by
    rw [(identity z hz).1]
    exact positive z hz)
  rw [equal.deriv_eq,(identity 0 zero).1] at estimate
  rw [local_actual_finite_gauss_curvature isOpen_ball analytic derivative zero]
  calc
    _ ≤ 4*‖deriv G 0‖ := div_le_self (by positivity) (by nlinarith [normSq_nonneg (G 0)])
    _ ≤ 4*(96*(X 0 2+h)/R^2) := mul_le_mul_of_nonneg_left estimate (by norm_num)
    _ = 384*(X 0 2+h)/R^2 := by ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.finite_gauss_actual_height_potential
#print axioms TwoAxisHelicoid.finite_gauss_positive_height_curvature
