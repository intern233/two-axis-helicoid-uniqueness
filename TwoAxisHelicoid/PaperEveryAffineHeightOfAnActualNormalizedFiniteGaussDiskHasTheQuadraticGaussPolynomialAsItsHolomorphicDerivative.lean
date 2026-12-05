import TwoAxisHelicoid.PaperTheScalarAffineHeightPolynomialOfAFiniteGaussChartHasAUniformlySimpleDerivativeAtEverySufficientlySmallValue
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Filter Metric Topology InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff

theorem affineGaussPolynomial_real_derivative (n:E3)(g v:ℂ):
    inner ℝ n (coordinateToEuclidean (nullRealDerivative (finiteGaussTriple g 1) v))=(v*affineGaussPolynomial n g).re:=by
  rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,Fin.sum_univ_three,Pi.star_apply,star_trivial]
  change n 0*(v*(finiteGaussTriple g 1 0)).re+n 1*(v*(finiteGaussTriple g 1 1)).re+n 2*(v*(finiteGaussTriple g 1 2)).re=_
  have id:v*affineGaussPolynomial n g=
      (n 0:ℂ)*(v*(finiteGaussTriple g 1 0))+(n 1:ℂ)*(v*(finiteGaussTriple g 1 1))+(n 2:ℂ)*(v*(finiteGaussTriple g 1 2)):=by
    simp [affineGaussPolynomial,affineGaussLeading,affineGaussConstant,finiteGaussTriple]
    ring
  rw [id]
  simp only [add_re,Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]

theorem the_actual_affine_height_of_a_normalized_minimal_gauss_disk_has_a_holomorphic_potential_with_derivative_the_unit_height_polynomial
    (n:E3)(c:ℝ){X:ℂ→Fin 3→ℝ}{g:ℂ→ℂ}{R:ℝ}(an:AnalyticOnNhd ℂ g (ball 0 R))
    (law:∀z∈ball 0 R,HasFDerivAt X (nullRealDerivative (finiteGaussTriple (g z) 1)) z):
    ∃F:ℂ→ℂ,AnalyticOnNhd ℂ F (ball 0 R) ∧ ∀z∈ball 0 R,
      (F z).re=inner ℝ n (coordinateToEuclidean (X z))+c ∧ deriv F z=affineGaussPolynomial n (g z):=by
  obtain ⟨_,harm,_⟩:=actual_finite_gauss_primitive_regular isOpen_ball an law
  let H:=fun z=>inner ℝ n (coordinateToEuclidean (X z))+c
  have hh:HarmonicOnNhd H (ball 0 R):=fun z hz=>(((harm z hz).comp_CLM coordinateToEuclidean).comp_CLM (innerSL ℝ n)).add (harmonicAt_const c)
  obtain ⟨F,af,real⟩:=hh.exists_analyticOnNhd_ball_re_eq
  refine ⟨F,af,?_⟩
  intro z hz
  refine ⟨real hz,?_⟩
  have eq:H=ᶠ[𝓝 z] reCLM ∘ F:=by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (real hw).symm
  have df:=(reCLM.hasFDerivAt.comp z (((af z hz).differentiableAt.hasDerivAt.hasFDerivAt).restrictScalars ℝ)).congr_of_eventuallyEq eq
  have dh:=((innerSL ℝ n).hasFDerivAt.comp z (coordinateToEuclidean.hasFDerivAt.comp z (law z hz))).add_const c
  have point(v:ℂ):(v*deriv F z).re=(v*affineGaussPolynomial n (g z)).re:=by
    exact (DFunLike.congr_fun (df.unique dh) v).trans (affineGaussPolynomial_real_derivative n (g z) v)
  exact Complex.ext (by simpa only [one_mul] using point 1) (neg_injective (by simpa only [I_mul_re] using point I))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_actual_affine_height_of_a_normalized_minimal_gauss_disk_has_a_holomorphic_potential_with_derivative_the_unit_height_polynomial
