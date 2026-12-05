import TwoAxisHelicoid.PaperThePrincipalCurvatureOfAnyRegularMinimalParametrizationInTheTraceOfAProperlyEmbeddedPointedPlaneEqualsTheCurvatureOfItsActualLocalChart
import TwoAxisHelicoid.PaperNonzeroMaterialCurvaturePersistsInGaussLimit
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- In a controlled unit window centered on arbitrary moving material marks, the intrinsic
principal curvatures at the marks converge to the true curvature of a minimal chart at
their limiting position. All chart points are limits along the same material indices. -/
theorem every_original_sequence_of_marks_with_a_unit_curvature_window_has_an_actual_minimal_chart_with_exact_convergence_of_the_principal_curvatures
    (s:PaperSurface)(l:Ultrafilter ℕ)(q t:ℕ→s.carrier)(b:ℕ→ℝ)(bp:∀i,0<b i)(c:Fin 3→ℝ)
    (hit:Tendsto (fun i=>centeredCurvatureDilation s.position (q i) (b i) (t i)) (l:Filter ℕ) (𝓝 c))
    (bounded:∀ᶠ i in (l:Filter ℕ),∀w:s.carrier,‖coordinateToEuclidean (centeredCurvatureDilation s.position (t i) (b i) w)‖≤1→
      surfaceCurvatureScale (centeredCurvatureDilation s.position (t i) (b i)) w≤2):
    let D:=ball (0:ℂ) (1/4096)
    ∃H:ℂ→Fin 3→ℝ,H 0=c ∧ AnalyticOnNhd ℝ H D ∧
      (∀z∈D,Injective (fderiv ℝ H z) ∧ coordinateMeanCurvature H z=0) ∧
      (∀z∈D,∃v:ℕ→s.carrier,Tendsto (fun i=>centeredCurvatureDilation s.position (q i) (b i) (v i)) (l:Filter ℕ) (𝓝 (H z))) ∧
      Tendsto (fun i=>surfaceCurvatureScale (fun w=>b i • s.position w) (t i)) (l:Filter ℕ) (𝓝 (chartCurvatureScale H 0)):=by
  classical
  intro D
  let good:=fun i=>∀w:s.carrier,‖coordinateToEuclidean (centeredCurvatureDilation s.position (t i) (b i) w)‖≤1→surfaceCurvatureScale (centeredCurvatureDilation s.position (t i) (b i)) w≤2
  have tail:∀ᶠ i in (l:Filter ℕ),good i:=bounded
  obtain ⟨j,hj⟩:=tail.exists
  let τ:=fun i=>if good i then i else j
  have all(i:ℕ):good (τ i):=by dsimp [τ];split <;> assumption
  obtain ⟨φ,G,_,_,jets,_⟩:=paper_normalized_bounded_dilations_minimal_limit_along s l (b ∘ τ) (fun i=>bp _) (t ∘ τ) all
  let Y:=fun i=>centeredCurvatureDilation s.position (q i) (b i)
  let B:=fun i=>centeredCurvatureDilation s.position (t (τ i)) (b (τ i)) ∘ φ i
  obtain ⟨g,X,ag,_,valL,derL,xzero,_,_,dx,xlim,_⟩:=bounded_gauss_minimal_disk_limit l B G (by norm_num : (0:ℝ)<1/4096) (by norm_num : (0:ℝ)<6)
    (fun i=>by change centeredCurvatureDilation s.position (t (τ i)) (b (τ i)) (φ i 0)=0;rw [(jets i).1];exact centeredCurvatureDilation_center _ _ _)
    (fun i=>(jets i).2.2.1) (fun i z hz=>((jets i).2.2.2 z hz).1) (fun i z hz=>((jets i).2.2.2 z hz).2)
  let H:=fun z=>c+X z
  have d(z:ℂ)(hz:z∈D):HasFDerivAt H (nullRealDerivative (finiteGaussTriple (g z) 1)) z:=(dx z hz).1.const_add c
  obtain ⟨analytic,_,reg⟩:=actual_finite_gauss_primitive_regular isOpen_ball ag d
  have zero:(0:ℂ)∈D:=mem_ball_self (by norm_num)
  have pos(v:ℂ):0<1+normSq v:=by linarith [normSq_nonneg v]
  have exactH:chartCurvatureScale H 0=4*‖deriv g 0‖/(1+normSq (g 0))^2:=by
    have one:=local_minimal_normal_derivative_length isOpen_ball (fun z hz=>⟨(analytic z hz).contDiffAt,(reg z hz).1⟩) zero (reg 0 zero).2 (1:ℂ)
    rw [actual_finite_gauss_normal_derivative isOpen_ball ag d zero,(d 0 zero).fderiv,finite_gauss_differential_speed,norm_one,mul_one,mul_one] at one
    have h:=(div_eq_iff (pos _).ne').mp one
    apply (eq_div_iff (pow_ne_zero 2 (pos _).ne')).mpr
    nlinarith only [h]
  have original(i:ℕ):surfaceCurvatureScale (fun w=>b (τ i) • s.position w) (t (τ i))=4*‖deriv (G i) 0‖/(1+normSq (G i 0))^2:=by
    have cf:ContinuousOn (φ i) D:=by
      apply (centeredCurvatureDilation_closedEmbedding s.closedEmbedding (t (τ i)) (bp _)).isEmbedding.continuousOn_iff.mpr
      exact fun w hw=>((jets i).2.2.2 w hw).2.continuousAt.continuousWithinAt
    have h:=normalized_gauss_chart_physical_curvature s.regular_charts s.minimal (bp (τ i)) (s.position (t (τ i))) isOpen_ball cf (jets i).2.2.1 (fun z hz=>((jets i).2.2.2 z hz).2) zero
    rw [(jets i).1] at h
    have κ:=positive_surface_dilation_curvature s.regular_charts s.minimal (bp (τ i)) 0 (t (τ i))
    simp only [sub_zero] at κ
    rw [κ]
    exact (eq_div_iff (pow_ne_zero 2 (pos _).ne')).mpr h
  refine ⟨H,by simp only [H,xzero,add_zero],analytic,reg,?_,?_⟩
  · intro z hz
    refine ⟨fun i=>φ i z,((hit.add (xlim.tendsto_at hz)).congr' ?_)⟩
    filter_upwards [tail] with i hi
    simp only [B,τ,ite_eq_left hi,comp_apply,centeredCurvatureDilation,smul_sub]
    abel
  · rw [exactH]
    have left:=((derL.tendsto_at zero).norm.const_mul 4)
    have right:=((Complex.continuous_normSq.continuousAt.tendsto.comp (valL.tendsto_at zero)).const_add 1).pow 2
    apply (left.div right (pow_ne_zero 2 (pos _).ne')).congr'
    filter_upwards [tail] with i hi
    change 4*‖deriv (G i) 0‖/(1+normSq (G i 0))^2=surfaceCurvatureScale (fun w=>b i • s.position w) (t i)
    simpa only [τ,ite_eq_left hi] using (original i).symm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_sequence_of_marks_with_a_unit_curvature_window_has_an_actual_minimal_chart_with_exact_convergence_of_the_principal_curvatures

