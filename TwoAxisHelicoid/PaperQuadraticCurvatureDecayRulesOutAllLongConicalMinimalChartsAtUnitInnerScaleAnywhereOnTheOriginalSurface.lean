import TwoAxisHelicoid.PaperQuadraticCurvatureDecayBoundsTheAreasOfAllTrueIntrinsicBallsUniformlyOverEveryMaterialCenter
import TwoAxisHelicoid.PaperAConcreteIntrinsicBallAroundTheInnerMaterialAnchorOfASingleOriginalConicalMinimalGraphCarriesSuperQuadraticLogarithmicArea
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology Manifold Bundle MeasureTheory Matrix
open scoped Topology Manifold ContDiff ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure

/-- At fixed inner scale, quadratic curvature decay forbids a long conical
minimal chart anywhere on the actual surface. Its center and anchor are
unrestricted. The lower and upper area bounds use the very same intrinsic ball. -/
theorem quadratic_curvature_decay_on_the_original_surface_excludes_every_sufficiently_long_conical_chart_with_unit_inner_scale
    {s:PaperSurface}{C r:ℝ}
    (decay:∀q:s.carrier,r≤‖coordinateToEuclidean (s.position q)‖→
      ‖coordinateToEuclidean (s.position q)‖*surfaceCurvatureScale s.position q≤C)
    {P Q:ℝ}(pp:0<P)(qp:0<Q):
    ∀ᶠ T:ℝ in atTop,∀{U:Set ℂ}{h:ℂ→ℝ}(_orig:CMOneActualConicalGraph T P Q U h)
    {p:s.carrier}{E:(Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)}{φ:ℂ→s.carrier}
    (_inj:InjOn φ U)(_orth:∀v w,E v ⬝ᵥ E w=v ⬝ᵥ w)
    (_graph:∀z∈U,E (s.position (φ z)-s.position p)=logarithmicGraph h z),False:=by
  let _ := s.physical_sigmaCompactSpace
  let _ : MeasurableSpace s.carrier := borel s.carrier
  let _ : BorelSpace s.carrier := ⟨rfl⟩
  let _ : IsFiniteMeasureOnCompacts s.physicalRiemannianArea := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I:=𝓘(ℝ,ℂ)) (M:=s.carrier) s.physicalInducedMetric
  obtain ⟨L,lp,upper⟩:=quadratic_curvature_decay_bounds_true_intrinsic_area_by_the_same_quadratic_logarithm_uniformly_over_all_centers s decay
  let B:=4*Real.exp 1+2
  have bp:0<B:=by dsimp [B];positivity
  let K:=3*L*B^2+1
  have kp:0<K:=by dsimp [K];positivity
  have growth:Tendsto (fun T:ℝ=>Real.exp (T/2)) atTop atTop:=by
    apply Real.tendsto_exp_atTop.comp
    simpa [div_eq_mul_inv,mul_comm] using tendsto_id.const_mul_atTop (by norm_num:0<(1/2:ℝ))
  have lower:=an_actual_intrinsic_ball_of_universal_linear_radius_about_the_inner_material_anchor_of_one_conical_minimal_graph_has_super_quadratic_logarithmic_area pp qp kp
  filter_upwards [lower,(growth.const_mul_atTop bp).eventually upper,growth.eventually_ge_atTop B,growth.eventually_ge_atTop (Real.exp 1)] with T bot top rb re
  intro U h orig p E φ inj orth graph
  let y:=φ ⟨1,0⟩
  let R:=Real.exp (T/2)
  have rp:0<R:=Real.exp_pos _
  have lr:1≤Real.log R:=by rw [←Real.log_exp 1];exact Real.log_le_log (Real.exp_pos 1) re
  have lb:Real.log B≤Real.log R:=Real.log_le_log bp rb
  let S:={q|riemannianEDistOf s.physicalInducedMetric y q<ENNReal.ofReal (B*R)}
  have low:ENNReal.ofReal (K*R^2*Real.log R)≤ s.physicalRiemannianArea S:=bot orig inj orth graph
  have high:s.physicalRiemannianArea.real S≤L*(B*R)^2*(1+Real.log (B*R)):=top y
  have sub:S⊆{q|riemannianEDistOf s.physicalInducedMetric y q≤ENNReal.ofReal (B*R)}:=fun q hq=>(show riemannianEDistOf s.physicalInducedMetric y q<ENNReal.ofReal (B*R) from hq).le
  have finite:s.physicalRiemannianArea S≠⊤:=((measure_mono sub).trans_lt (all_closed_intrinsic_balls_for_the_original_physical_metric_are_compact s y (mul_nonneg bp.le rp.le)).measure_lt_top).ne
  have positive:0≤K*R^2*Real.log R:=mul_nonneg (mul_nonneg kp.le (sq_nonneg R)) (by linarith)
  have low':K*R^2*Real.log R≤ s.physicalRiemannianArea.real S:=by
    change K*R^2*Real.log R≤(s.physicalRiemannianArea S).toReal
    simpa only [ENNReal.toReal_ofReal positive] using (ENNReal.toReal_mono finite low)
  rw [Real.log_mul bp.ne' rp.ne'] at high
  have mult:=mul_le_mul_of_nonneg_left (by linarith only [lr,lb]:1+(Real.log B+Real.log R)≤3*Real.log R) (show 0≤L*(B*R)^2 by positivity)
  dsimp only [K] at low'
  nlinarith only [low',high,mult,mul_pos (sq_pos_of_pos rp) (by linarith:0<Real.log R)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.quadratic_curvature_decay_on_the_original_surface_excludes_every_sufficiently_long_conical_chart_with_unit_inner_scale
