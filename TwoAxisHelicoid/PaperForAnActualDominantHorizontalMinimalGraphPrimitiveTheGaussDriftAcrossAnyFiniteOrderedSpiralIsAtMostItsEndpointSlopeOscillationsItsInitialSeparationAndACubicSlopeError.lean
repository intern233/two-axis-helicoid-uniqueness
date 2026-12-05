import TwoAxisHelicoid.PaperOnAFinitePhysicalRectangleTheActualDominantHorizontalGraphDifferentialGivesUniformQuadraticRelativePositionErrorFromTheSlopeBoundAlone
import TwoAxisHelicoid.PaperTheTrueAngularGaussCoordinatesAtTheTwoEndsOfAnyFinitePhysicalRectangleSatisfyOneDriftEstimateIndependentOfItsRadialLength
import TwoAxisHelicoid.UTSMinimalGraphGauss
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex MeasureTheory Topology
open scoped Interval ContDiff ComplexConjugate
private theorem physical_gauss_vanishes_at_zero:utsMgGauss 0=0:=by simp [utsMgGauss]
private theorem physical_gauss_norm(p:ℂ):‖conj (utsMgGauss p)‖≤‖p‖:=by
  simpa only [Complex.norm_conj,physical_gauss_vanishes_at_zero,sub_zero] using uts_mg_gauss_lipschitz p 0
private theorem physical_gauss_change(p q:ℂ):‖conj (utsMgGauss p)-conj (utsMgGauss q)‖≤‖p-q‖:=by
  rw [←map_sub,Complex.norm_conj];exact uts_mg_gauss_lipschitz _ _

/-- Quantitative drift of the stereographic normal on a genuine finite graph.
The absolute primitive-position errors and radial primitive seam estimates
are deduced internally from its horizontal differential and actual slope. -/
theorem for_a_true_graph_with_its_dominant_horizontal_primitive_the_stereographic_gauss_drift_between_marks_is_uniformly_controlled_by_end_circle_oscillations_exponentially_decaying_slope_separation_and_the_cube_of_the_slope_bound
    (W p:ℂ→ℂ){T k R e δ S:ℝ}(tp:0≤T)(kp:0<k)(rp:0<R)(ep:0≤e)(unit:e≤1)(sp:0≤S)
    (p₀ p₁:ℂ)(base₀:‖p₀‖≤e)(base₁:‖p₁‖≤e):
    let Z:=physicalSpiralLogPoint
    let Q:=materialHorizontalLogProjection R
    let G:=fun z=>conj (utsMgGauss (p z))
    let η:=(1+k)*(2*e^2)
    let J:=Icc (0:ℝ) T
    let K:=Icc (0:ℝ) k
    η≤1/2 → W (Z 0 0)=Q (Z 0 0) →
    (∀x∈J,∀t∈K,let z:=Z x t
      ContDiffAt ℝ 2 W z ∧ ‖p z‖≤e ∧ (∀v,fderiv ℝ W z v=v*Q z-horizontalGraphConjugateError (p z) (v*Q z)) ∧
      ∃A:ℂ→ℂ,AnalyticAt ℂ A (W z) ∧ G=ᶠ[𝓝 z]A∘W) →
    (∀x∈J,Q (Z x k)=Q (Z x 0)) →
    (∀t∈K,‖p (Z 0 t)-p₀‖≤δ ∧ ‖p (Z T t)-p₁‖≤δ) →
    (∀x∈J,‖p (Z x k)-p (Z x 0)‖≤S*Real.exp (-(3/4)*x)) →
    ‖conj (utsMgGauss p₁)-conj (utsMgGauss p₀)‖≤2*(4*δ+10*e*η)+(4*S+e*(2*(4*e*S)+8*(2*η+4*(4*e*S))))/(3/4)/k:=by
  intro Z Q G η J K small mark data peri flat split
  have h₀:(0:ℝ)∈J:=⟨le_rfl,tp⟩
  have l:(0:ℝ)∈K:=⟨le_rfl,kp.le⟩
  have u:k∈K:=⟨kp.le,le_rfl⟩
  have tiny:2*e^2≤1:=by dsimp [η] at small;nlinarith only [small,mul_nonneg kp.le (sq_nonneg e)]
  have fields:=the_actual_horizontal_graph_differential_with_initial_mark_at_its_projection_has_uniform_quadratic_relative_position_and_tangential_errors_on_a_finite_physical_spiral W p rp ep tiny kp.le mark
    (fun x hx t ht=>⟨(data x hx t ht).1,(data x hx t ht).2.1,(data x hx t ht).2.2.1⟩)
  refine the_two_marked_gauss_coordinates_on_a_finite_physical_spiral_stay_close_in_terms_of_the_actual_full_turn_slope_and_horizontal_errors G W Q tp kp rp ep (by dsimp [η];positivity) small sp (show 0≤4*e*S by positivity) _ _ ((physical_gauss_norm p₀).trans base₀) ((physical_gauss_norm p₁).trans base₁) ?_ fields (peri 0 h₀) ?_ ?_
  · intro x hx t ht
    let z:=Z x t
    obtain ⟨w,_,_,A,a,ag⟩:=data x hx t ht
    have aw:ContDiffAt ℝ 1 A (W z):=a.restrictScalars.contDiffAt
    have chain:=((a.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp z (w.differentiableAt (by decide)).hasFDerivAt)
    refine ⟨(aw.comp z (w.of_le (by norm_num))).congr_of_eventuallyEq ag,w,?_⟩
    have df:fderiv ℝ G z=fderiv ℝ (A ∘ W) z:=ag.fderiv_eq
    change fderiv ℝ G z 1*fderiv ℝ W z I=fderiv ℝ G z I*fderiv ℝ W z 1
    rw [df,chain.fderiv]
    change (fderiv ℝ W z 1*deriv A (W z))*(fderiv ℝ W z I)=(fderiv ℝ W z I*deriv A (W z))*(fderiv ℝ W z 1)
    ring
  · intro t ht
    exact ⟨(physical_gauss_change _ _).trans (flat t ht).1,(physical_gauss_change _ _).trans (flat t ht).2⟩
  · intro x hx
    obtain ⟨_,hi,dl,_⟩:=data x hx 0 l
    obtain ⟨_,hj,du,_⟩:=data x hx k u
    refine ⟨(physical_gauss_norm _).trans hi,(physical_gauss_change _ _).trans (split x hx),?_⟩
    change ‖fderiv ℝ W (Z x k) 1-fderiv ℝ W (Z x 0) 1‖≤_
    rw [du 1,dl 1,one_mul,one_mul,peri x hx,sub_sub_sub_cancel_left,norm_sub_rev]
    have d:=the_horizontal_graph_conjugate_error_tensor_is_lipschitz_in_two_unit_slopes_with_constant_proportional_to_their_sum (p (Z x k)) (p (Z x 0)) (Q (Z x 0)) (hi.trans unit)
    apply d.trans
    rw [(material_log_projection_over_a_spiral_has_norm_the_physical_radius_and_derivative_complex_multiplication R x 0 rp.le).1]
    calc
      _≤(2*(e+e))*(S*Real.exp (-(3/4)*x))*(R*Real.exp x):=by gcongr;exact split x hx
      _=(4*e*S*R)*(Real.exp (-(3/4)*x)*Real.exp x):=by ring
      _=4*e*S*R*Real.exp (x/4):=by rw [←Real.exp_add];congr 2;ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.for_a_true_graph_with_its_dominant_horizontal_primitive_the_stereographic_gauss_drift_between_marks_is_uniformly_controlled_by_end_circle_oscillations_exponentially_decaying_slope_separation_and_the_cube_of_the_slope_bound
