import TwoAxisHelicoid.PaperRadialAndAngularArcsOfOneActualLogarithmicMinimalGraphHaveTrueIntrinsicDistanceCostsLinearInPhysicalRadiusAndPhysicalArclength
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology Manifold Bundle MeasureTheory Matrix
open scoped Topology Manifold ContDiff ENNReal RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure
/-- The measured rectangle lies in a true intrinsic ball about the inner material anchor. Every point is reached by traveling radially to the square root radius, winding there, then following its own ray outward. -/
theorem an_actual_intrinsic_ball_of_universal_linear_radius_about_the_inner_material_anchor_of_one_conical_minimal_graph_has_super_quadratic_logarithmic_area
    {P Q K : ℝ} (pp : 0 < P) (qp : 0 < Q) (kp : 0 < K) :
    ∀ᶠ T : ℝ in atTop, ∀ {U : Set ℂ} {h : ℂ→ℝ} (_orig : CMOneActualConicalGraph T P Q U h)
    {s : PaperSurface} {p : s.carrier} {E : (Fin 3→ℝ)≃L[ℝ](Fin 3→ℝ)} {φ : ℂ→s.carrier}
    (_inj : InjOn φ U) (_orth : ∀v w,E v ⬝ᵥ E w=v ⬝ᵥ w)
    (_graph : ∀z∈U,E (s.position (φ z)-s.position p)=logarithmicGraph h z),
    let R := Real.exp (T/2)
    ENNReal.ofReal (K*R^2*Real.log R) ≤ s.physicalRiemannianArea
      {q|riemannianEDistOf s.physicalInducedMetric (φ ⟨1,0⟩) q < ENNReal.ofReal ((4*Real.exp 1+2)*R)} := by
  have ln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c := 2*K/Real.log 2
  have cp : 0 < c := div_pos (by positivity) ln2
  obtain ⟨n,hn⟩ := exists_nat_gt (5*(c+1))
  have grown := the_first_side_wall_of_an_ordered_minimal_graph_in_a_truncated_cone_requires_arbitrarily_many_times_log_radius_of_angular_travel pp qp (show 0 ≤ 2*Q by positivity) n (a:=1/5) (b:=2/3) (by norm_num) (by norm_num) (by norm_num)
  have growth : Tendsto (fun x:ℝ=>Real.exp (x/4)/x) atTop atTop := by
    simpa [div_eq_mul_inv,mul_comm] using (tendsto_exp_mul_div_rpow_atTop 1 (1/4) (by norm_num))
  filter_upwards [grown,eventually_gt_atTop (6*Real.log 2),eventually_gt_atTop P,eventually_gt_atTop (4:ℝ),growth.eventually_gt_atTop (2*(c+1))] with T wide big bigp big4 fast
  intro U h orig s p E φ inj orth graph
  let R := Real.exp (T/2)
  let D := riemannianEDistOf s.physicalInducedMetric
  have tp : 0 < T := by linarith
  have rp : 0 < R := Real.exp_pos _
  have sR : Real.exp (T/4) ≤ R := Real.exp_le_exp.mpr (by linarith)
  obtain ⟨g,_,inside⟩ := one_minimal_graph_with_only_true_conical_side_boundary_supplies_the_entire_harnack_window_including_both_first_walls tp.le pp orig
  have rays := radial_and_circular_travel_on_one_original_minimal_logarithmic_graph_have_linear_true_intrinsic_cost orig.isOpen orig.minimal orth graph
  have strip (y θ : ℝ) (yl : T/4 ≤ y) (yu : y ≤ T/2) (θ0 : 0 ≤ θ) (θhi : θ ≤ P+c*T) : (⟨y,θ⟩:ℂ)∈U := by
    have band : y ∈ Icc ((1/5)*T) ((2/3)*T) := ⟨by linarith,by linarith⟩
    have low := wide g y band
    apply inside y ⟨by linarith,by linarith⟩
    rw [abs_of_nonneg θ0]
    nlinarith only [low,mul_le_mul_of_nonneg_left band.1 (Nat.cast_nonneg n),mul_lt_mul_of_pos_right hn tp,bigp,θhi]
  let S : Set ℂ := {z|T/2-Real.log 2<z.re ∧ z.re<T/2 ∧ P<z.im ∧ z.im<P+c*T}
  have opened : IsOpen S := (isOpen_lt continuous_const continuous_re).inter ((isOpen_lt continuous_re continuous_const).inter ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)))
  have sub : S ⊆ U := by intro z hz;obtain ⟨l,u,j,k⟩:=hz;exact strip _ _ (by linarith) u.le (pp.trans j).le k.le
  have path (z:ℂ)(hz:z∈S) : D (φ ⟨1,0⟩) (φ z) < ENNReal.ofReal ((4*Real.exp 1+2)*R) := by
    obtain ⟨l,u,j,k⟩ := hz
    have θ0 := (pp.trans j).le
    have r₁ := rays.1 1 (T/4) 0 (by linarith) (fun y hy=>orig.seed y ⟨by linarith only [hy.1],by linarith only [hy.2,tp]⟩)
    have r₂ := rays.2 (T/4) 0 z.im θ0 (fun θ ht=>strip _ _ le_rfl (by linarith) ht.1 (ht.2.trans k.le))
    have r₃ := rays.1 (T/4) z.re z.im (by linarith) (fun y hy=>strip _ _ hy.1 (hy.2.trans u.le) θ0 k.le)
    have c₁ : 2*Real.exp 1*(Real.exp (T/4)-Real.exp 1) ≤ 2*Real.exp 1*R := by nlinarith only [mul_le_mul_of_nonneg_left sR (show 0 ≤ 2*Real.exp 1 by positivity),sq_nonneg (Real.exp 1)]
    have c₃ : 2*Real.exp 1*(Real.exp z.re-Real.exp (T/4)) ≤ 2*Real.exp 1*R := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sub_le_self _ (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr u.le)
    have c₂ : 2*Real.exp (T/4)*(z.im-0) ≤ R := by
      have key := (lt_div_iff₀ tp).mp fast
      have w : 2*z.im < Real.exp (T/4) := by nlinarith only [key,k,bigp]
      have e : Real.exp (T/4)*Real.exp (T/4)=R := by rw [←Real.exp_add];dsimp only [R];congr 1;ring
      nlinarith only [e,mul_lt_mul_of_pos_right w (Real.exp_pos (T/4))]
    have d₁ := r₁.trans (ENNReal.ofReal_le_ofReal c₁)
    have d₂ := r₂.trans (ENNReal.ofReal_le_ofReal c₂)
    have d₃ := r₃.trans (ENNReal.ofReal_le_ofReal c₃)
    have bd := (riemannianEDistOf_triangle s.physicalInducedMetric (φ ⟨1,0⟩) (φ ⟨T/4,0⟩) (φ z)).trans (add_le_add d₁ ((riemannianEDistOf_triangle s.physicalInducedMetric (φ ⟨T/4,0⟩) (φ ⟨T/4,z.im⟩) (φ z)).trans (add_le_add d₂ d₃)))
    have nneg : 0 ≤ 2*Real.exp 1*R := by positivity
    rw [←ENNReal.ofReal_add rp.le nneg,←ENNReal.ofReal_add nneg (by positivity)] at bd
    exact bd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by nlinarith only [rp]))
  have rad : ∀z∈S,R/2 ≤ Real.exp z.re := by
    intro z hz
    have e := Real.exp_le_exp.mpr hz.1.le
    rwa [Real.exp_sub,Real.exp_log (by norm_num : 0 < (2:ℝ))] at e
  have gr (z:ℂ) (hz:z∈S) : E ((1:ℝ) • s.position (φ z) - (1:ℝ) • s.position p)=logarithmicGraph h z := by simpa using graph z (sub hz)
  have area := an_injected_smooth_logarithmic_patch_on_any_open_domain_of_an_original_surface_has_true_rescaled_area_at_least_its_lebesgue_area_times_the_squared_inner_radius (by norm_num : 0 < (1:ℝ)) opened (inj.mono sub) (fun z hz=>orig.minimal.smooth z (sub hz)) orth gr (half_pos rp) rad
  have vol : volume S=ENNReal.ofReal (Real.log 2)*ENNReal.ofReal (c*T) := by rw [show volume S=_ from log_rectangle_volume _ _ _ _];ring_nf
  rw [vol,←mul_assoc,←ENNReal.ofReal_mul (sq_nonneg _),←ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) ln2.le)] at area
  have alg : (R/2)^2*Real.log 2*(c*T)=K*R^2*Real.log R := by rw [show Real.log R=T/2 from Real.log_exp _];dsimp only [c];field_simp [ln2.ne']
  rw [alg] at area
  have image : φ '' S ⊆ {q|D (φ ⟨1,0⟩) q < ENNReal.ofReal ((4*Real.exp 1+2)*R)} := by rintro q ⟨z,hz,rfl⟩;exact path z hz
  simpa only [ENNReal.ofReal_one,one_pow,one_mul] using area.trans (mul_le_mul_of_nonneg_left (measure_mono image) bot_le)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_actual_intrinsic_ball_of_universal_linear_radius_about_the_inner_material_anchor_of_one_conical_minimal_graph_has_super_quadratic_logarithmic_area
