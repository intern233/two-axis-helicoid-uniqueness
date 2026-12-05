import TwoAxisHelicoid.PaperAConcreteIntrinsicBallAroundTheInnerMaterialAnchorOfASingleOriginalConicalMinimalGraphCarriesSuperQuadraticLogarithmicArea
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology Manifold Bundle MeasureTheory Matrix
open scoped Topology Manifold ContDiff ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure
/-- The area comparison occurs in ordinary whole-surface intrinsic balls centered at one fixed o. The anchor is permitted to vary over a linearly growing intrinsic ball. -/
theorem a_fixed_center_upper_area_bound_of_order_radius_squared_times_log_radius_rules_out_large_original_conical_windows_with_linearly_accessible_inner_anchors
    {s : PaperSurface} (o : s.carrier) {C L P Q : ℝ} (c0 : 0 ≤ C) (l0 : 0 ≤ L)
    (pp : 0 < P) (qp : 0 < Q)
    (upper : ∀ᶠ r : ℝ in atTop, s.physicalRiemannianArea
      {q | riemannianEDistOf s.physicalInducedMetric o q < ENNReal.ofReal r} ≤ ENNReal.ofReal (C*r^2*Real.log r)) :
    ∀ᶠ T : ℝ in atTop, ∀ {U : Set ℂ} {h : ℂ→ℝ} (_orig : CMOneActualConicalGraph T P Q U h)
    {p : s.carrier} {E : (Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)} {φ : ℂ→s.carrier}
    (_inj : InjOn φ U) (_orth : ∀v w,E v ⬝ᵥ E w=v ⬝ᵥ w)
    (_graph : ∀z∈U,E (s.position (φ z)-s.position p)=logarithmicGraph h z),
    ENNReal.ofReal (L*Real.exp (T/2)) < riemannianEDistOf s.physicalInducedMetric o (φ ⟨1,0⟩) := by
  let B := 4*Real.exp 1+2
  have bp : 0 < B := by dsimp [B];positivity
  let A := L+B
  have ap : 0 < A := add_pos_of_nonneg_of_pos l0 bp
  let K := 2*C*A^2+1
  have kp : 0 < K := by dsimp [K];positivity
  have growth : Tendsto (fun T:ℝ => Real.exp (T/2)) atTop atTop := by
    apply Real.tendsto_exp_atTop.comp
    simpa [div_eq_mul_inv,mul_comm] using tendsto_id.const_mul_atTop (by norm_num : 0 < (1/2:ℝ))
  have all := an_actual_intrinsic_ball_of_universal_linear_radius_about_the_inner_material_anchor_of_one_conical_minimal_graph_has_super_quadratic_logarithmic_area pp qp kp
  filter_upwards [all,(growth.const_mul_atTop ap).eventually upper,growth.eventually_gt_atTop (max A 1)] with T large cap high
  intro U h orig p E φ inj orth graph
  by_contra! near
  let R := Real.exp (T/2)
  have rp : 0 < R := Real.exp_pos _
  have lpos : 0 < Real.log R := Real.log_pos ((le_max_right _ _).trans_lt high)
  have aR : A ≤ R := (le_max_left _ _).trans high.le
  have sub : {q|riemannianEDistOf s.physicalInducedMetric (φ ⟨1,0⟩) q < ENNReal.ofReal (B*R)} ⊆
    {q|riemannianEDistOf s.physicalInducedMetric o q < ENNReal.ofReal (A*R)} := by
    intro q hq
    have tt := (riemannianEDistOf_triangle s.physicalInducedMetric o (φ ⟨1,0⟩) q).trans_lt (ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top near) near hq)
    have nn : 0 ≤ L*R := mul_nonneg l0 rp.le
    rw [←ENNReal.ofReal_add nn (mul_nonneg bp.le rp.le),←add_mul] at tt
    exact tt
  have bad := (large orig inj orth graph).trans ((measure_mono sub).trans cap)
  have est : C*(A*R)^2*Real.log (A*R) < K*R^2*Real.log R := by
    rw [Real.log_mul ap.ne' rp.ne']
    have ll := Real.log_le_log ap aR
    have e := mul_le_mul_of_nonneg_left ll (show 0 ≤ C*(A*R)^2 by positivity)
    dsimp only [K]
    nlinarith only [e,mul_pos (sq_pos_of_pos rp) lpos]
  exact (not_lt_of_ge bad) ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < K*R^2*Real.log R)).mpr est)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_fixed_center_upper_area_bound_of_order_radius_squared_times_log_radius_rules_out_large_original_conical_windows_with_linearly_accessible_inner_anchors
