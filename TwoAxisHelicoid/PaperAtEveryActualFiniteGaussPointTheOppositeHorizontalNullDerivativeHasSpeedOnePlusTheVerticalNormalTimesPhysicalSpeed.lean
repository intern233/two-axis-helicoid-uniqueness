import TwoAxisHelicoid.PaperAnySmallComplexDifferentialRelativeToPhysicalConformalSpeedHasSmallOscillationOnEveryShortContinuousMaterialPath
import TwoAxisHelicoid.PaperOmissionOfOneNorthPolarCapMakesTheHorizontalMinusNullCoefficientUniformlyDominatePhysicalSpeed
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Complex Function
open scoped Topology Manifold ContDiff

/-- In a true maximal chart, on the finite Gauss patch, the absolute
derivative of the opposite horizontal null primitive is exactly one plus
the vertical normal coordinate times the physical conformal speed. -/
theorem the_true_opposite_horizontal_complex_differential_has_the_exact_vertical_normal_factor_in_physical_speed
    {M:Set E3}(raw:IsEmbeddedMinimalPuncturedTorus M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {T:ChartedSpace ℂ M}(hT:IsComplexStructureOf M N T):
    letI:=T
    ∀ e∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M,∀ z∈e.target,
    let X:=fun w=>(e.symm w:E3)
    let Y:=(fun p:M=>WithLp.ofLp (p:E3)) ∘ e.symm
    let P:=immersionComplexCoefficient Y z
    let n:=N (e.symm z:E3)
    n 2<1 → ∃s:ℝ,0<s ∧ DifferentiableAt ℝ X z ∧
      ∀v:ℂ,‖fderiv ℝ X z v‖=s*‖v‖ ∧ ‖v*nullHorizontalPlus P‖=(1+n 2)*‖fderiv ℝ X z v‖:=by
  let _:=T
  let _:=hT.1
  intro e he z hz X Y P n low
  have charts:∀d∈atlas ℂ M,HarmonicImmersionChart (fun q:M=>WithLp.ofLp (q:E3)) d:=by
    intro t ht w hw
    obtain ⟨reg,harm⟩:=paper_induced_atlas_harmonic raw hT normal.continuous normal.unit t ht
    exact ⟨fun k=>(harm w hw).1.comp_CLM (ContinuousLinearMap.proj k),(harm w hw).2,(reg w hw).2⟩
  obtain ⟨ha,co,ri⟩:=harmonic_immersion_chart_maximal charts he z hz
  have ya:DifferentiableAt ℝ Y z:=(analyticAt_pi_iff.mpr (fun k=>_root_.HarmonicAt.analyticAt (ha k))).differentiableAt
  have dl:HasFDerivAt X (coordinateToEuclidean.comp (nullRealDerivative P)) z:=
    coordinateToEuclidean.hasFDerivAt.comp z (immersionComplexCoefficient_hasFDerivAt ya)
  have pn:P≠0:=immersionComplexCoefficient_regular ya ri
  have nul:ComplexNull P:=immersionComplexCoefficient_null co
  obtain ⟨_,inj,control⟩:=a_north_cap_bound_controls_the_physical_chart_derivative_by_the_horizontal_minus raw normal hT e he z hz (n 2) low le_rfl
  have ln:nullHorizontalMinus P≠0:=by
    intro zero
    have trivial:=control 1
    change ‖fderiv ℝ X z 1‖≤(1-n 2)⁻¹*‖nullHorizontalMinus P*1‖ at trivial
    rw [zero,zero_mul,norm_zero,mul_zero] at trivial
    exact one_ne_zero (inj ((norm_le_zero_iff.mp trivial).trans (map_zero _).symm))
  let g:=nullGauss P
  let L:=nullHorizontalMinus P
  have h:g*L=P 2:=div_mul_cancel₀ _ ln
  have pl:nullHorizontalPlus P= -(g^2*L):=by
    apply mul_left_cancel₀ ln
    rw [null_horizontal_product nul,←h]
    change -(g*L)^2=L* -(g^2*L)
    ring
  have north:n≠e3:=by intro es;rw [es] at low;norm_num [e3,coordinateToEuclidean] at low
  have ng:stereoGauss n=g:=(paper_maximal_chart_weierstrass raw hT normal.continuous normal.unit e he z hz).2
  have sq:=stereoGauss_norm_sq (normal.unit _ (e.symm z).property) north
  rw [ng] at sq
  change ‖g‖^2=(1+n 2)/(1-n 2) at sq
  have factor:(1+n 2)*((1+normSq g)/2)=‖g‖^2:=by
    rw [←Complex.sq_norm,sq]
    field_simp [(sub_pos.mpr low).ne']
    ring
  refine ⟨Real.sqrt (nullMetric P),Real.sqrt_pos.2 (nullMetric_pos nul pn),dl.differentiableAt,?_⟩
  intro v
  rw [dl.fderiv]
  change ‖coordinateToEuclidean (nullRealDerivative P v)‖=_ ∧ ‖v*nullHorizontalPlus P‖=(1+n 2)*‖coordinateToEuclidean (nullRealDerivative P v)‖
  refine ⟨nullRealDerivative_euclidean_norm nul pn v,?_⟩
  rw [physical_speed_in_finite_gauss_chart nul ln,←mul_assoc,factor,pl]
  simp only [norm_mul,norm_neg,norm_pow,L,g]
  ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_true_opposite_horizontal_complex_differential_has_the_exact_vertical_normal_factor_in_physical_speed
