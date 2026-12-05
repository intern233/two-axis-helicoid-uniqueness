import TwoAxisHelicoid.PaperActualLogarithmicGaussFieldsOfShallowMinimalGraphsHaveALinearGradientBoundAndACubicCauchyRiemannDefectOnEveryPhysicalCartesianDiskOfProportionalRadius
import TwoAxisHelicoid.PaperTheTrueCartesianSlopeDifferenceOfTwoSmallSlopePhysicalGraphsOnAUnitLogDiskIsBoundedLinearlyByTheirPositivePhysicalSeparationDividedByTheActualHorizontalRadius
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Metric Topology
open scoped Topology ComplexConjugate ContDiff
private theorem min_shift(u:ℂ→ℝ)(b t:ℂ)(m:MinimalGraphEquation u (t-b)):
    MinimalGraphEquation (fun x=>u (x-b)) t:=by
  have gs(v:ℂ):graphSlope (fun x=>u (x-b)) v=fun x=>graphSlope u v (x-b):=by funext x;unfold graphSlope;rw [fderiv_comp_sub]
  simpa only [MinimalGraphEquation,gs,fderiv_comp_sub] using m

theorem each_true_unit_logarithmic_minimal_graph_disk_has_an_actual_cartesian_minimal_chart_on_one_eighth_of_the_projection_radius_with_exact_slope_germ
    (h:ℂ→ℝ)(a:ℂ){M:ℝ}
    (data:∀z∈ball a 1,ContDiffAt ℝ ∞ h z ∧ coordinateMeanCurvature (logarithmicGraph h) z=0 ∧ ‖materialCartesianSlopeOfLogHeight h 1 z‖≤M):
    ∃ V:ℂ→ℝ,(materialCartesianSlopeOfLogHeight h 1=ᶠ[𝓝 a] utsMgGrad V ∘ Complex.exp) ∧
      ∀w∈ball (Complex.exp a) (‖Complex.exp a‖/8),ContDiffAt ℝ ∞ V w ∧ MinimalGraphEquation V w ∧ ‖utsMgGrad V w‖≤M:=by
  let Q:=Complex.exp
  let q:=Q a
  let S:=logarithmicGraphBranch a
  let V:=fun w:ℂ=>h (S (w-q))
  have qp:0<‖q‖:=norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have inside(w:ℂ)(hw:w∈ball q (‖q‖/8)):w-q∈ball (0:ℂ) (‖q‖/2):=by
    rw [mem_ball_zero_iff]
    simpa only [dist_eq_norm] using (mem_ball.mp hw).trans (show ‖q‖/8<‖q‖/2 by linarith only [qp])
  have bdata(w:ℂ)(hw:w∈ball (0:ℂ) (‖q‖/2)):=logarithmic_minimal_graph_cartesian_branch (fun z hz=>(data z hz).1) (fun z hz=>(data z hz).2.1) w hw
  have iD(w:ℂ)(hw:w∈ball q (‖q‖/8)):HasDerivAt (fun t=>S (t-q)) w⁻¹ w:=by
    have iw:=inside w hw
    have ctrl:=logarithmicGraphBranch_control iw
    have eq:(Q ∘ S)=ᶠ[𝓝 (w-q)] (fun v=>q+v):=by
      filter_upwards [isOpen_ball.mem_nhds iw] with v hv
      exact (logarithmicGraphBranch_control hv).2.2
    have ds:=(ctrl.2.1.differentiableAt.hasDerivAt)
    have de:=((Complex.hasDerivAt_exp _).comp (w-q) ds).congr_of_eventuallyEq eq.symm
    have compare:=de.unique (by simpa only [id_eq] using (hasDerivAt_id' (w-q)).const_add q)
    have qq:Q (S (w-q))=w:=(ctrl.2.2).trans (by dsimp [q,Q];ring)
    have eqd:deriv S (w-q)=w⁻¹:=by
      change Q (S (w-q))*deriv S (w-q)=1 at compare
      rw [qq] at compare
      have ne:w≠0:=qq ▸ Complex.exp_ne_zero _
      field_simp [ne];linear_combination compare
    have ds':HasDerivAt S w⁻¹ (w-q):=eqd ▸ ds
    have trans:=ds'.comp w ((hasDerivAt_id' w).sub_const q)
    simpa only [mul_one,Function.comp_def,id_eq] using trans
  have sdata(w:ℂ)(hw:w∈ball q (‖q‖/8)):
      ContDiffAt ℝ ∞ V w ∧ MinimalGraphEquation V w ∧ utsMgGrad V w=materialCartesianSlopeOfLogHeight h 1 (S (w-q)):=by
    have iw:=inside w hw
    have ctrl:=logarithmicGraphBranch_control iw
    have x:=bdata (w-q) iw
    have dsub:ContDiffAt ℝ ∞ (fun t:ℂ=>t-q) w:=contDiffAt_id.sub contDiffAt_const
    have ss:ContDiffAt ℝ ∞ V w:=by
      change ContDiffAt ℝ ∞ ((h ∘ S) ∘ (fun t:ℂ=>t-q)) w
      exact x.1.comp w dsub
    have dh:=((data _ ctrl.1).1.differentiableAt (by simp)).hasFDerivAt.comp w ((iD w hw).hasFDerivAt.restrictScalars ℝ)
    have eq:materialHorizontalLogProjection 1 (S (w-q))=w:=by
      change Complex.exp (S (w-q))*(1:ℂ)=w
      rw [mul_one,ctrl.2.2];dsimp [q,Q];ring
    refine ⟨ss,min_shift (h ∘ S) q w x.2.1,?_⟩
    rw [genuine_material_slope_coordinate_formula zero_lt_one _ ((data _ ctrl.1).1.differentiableAt (by simp)),eq]
    unfold utsMgGrad
    rw [show fderiv ℝ V w=_ from dh.fderiv]
    congr 1; simp [ContinuousLinearMap.comp_apply]
  have ident:materialCartesianSlopeOfLogHeight h 1=ᶠ[𝓝 a] (fun w=>utsMgGrad V (Q w)):=by
    have near:=the_true_logarithmic_horizontal_projection_has_a_canonical_two_sided_inverse_germ_and_cartesian_derivative (R:=1) zero_lt_one a
    have branch:∀ᶠ w in 𝓝 a,S (Q w-q)=w:=by
      filter_upwards [near.2.2.2.2.2] with w hw
      change a+Complex.log (1+(Q w-q)/q)=w
      change a+Complex.log (materialHorizontalLogProjection 1 w/materialHorizontalLogProjection 1 a)=w at hw
      simp only [materialHorizontalLogProjection,Complex.ofReal_one,mul_one] at hw
      rwa [show 1+(Q w-q)/q=Q w/q by field_simp [norm_pos_iff.mp qp];ring]
    have qn:Q ⁻¹' ball q (‖q‖/8)∈𝓝 a:=Complex.continuous_exp.continuousAt (ball_mem_nhds _ (by positivity))
    filter_upwards [branch,qn] with w bw qw
    rw [(sdata _ qw).2.2,bw]
  have ps(w:ℂ)(hw:w∈ball q (‖q‖/8)):‖utsMgGrad V w‖≤M:=by
    rw [(sdata w hw).2.2];exact (data _ (logarithmicGraphBranch_control (inside w hw)).1).2.2
  exact ⟨V,ident,fun w hw=>⟨(sdata w hw).1,(sdata w hw).2.1,ps w hw⟩⟩

theorem the_canonical_cartesian_gauss_map_of_a_true_minimal_log_height_on_a_unit_disk_has_linear_first_derivative_and_cubic_antiholomorphic_error_at_its_center
    (h:ℂ→ℝ)(a:ℂ){M:ℝ}(small:M≤1/3)
    (data:∀z∈ball a 1,ContDiffAt ℝ ∞ h z ∧ coordinateMeanCurvature (logarithmicGraph h) z=0 ∧ ‖materialCartesianSlopeOfLogHeight h 1 z‖≤M):
    let G:=fun z=>conj (utsMgGauss (materialCartesianSlopeOfLogHeight h 1 z))
    ContDiffAt ℝ 1 G a ∧ ‖fderiv ℝ G a‖≤4096*M ∧ ‖I*fderiv ℝ G a 1-fderiv ℝ G a I‖≤8192*M^3:=by
  intro G
  let Q:=Complex.exp
  let q:=Q a
  have qp:0<‖q‖:=norm_pos_iff.mpr (Complex.exp_ne_zero _)
  obtain ⟨V,base,sdata⟩:=each_true_unit_logarithmic_minimal_graph_disk_has_an_actual_cartesian_minimal_chart_on_one_eighth_of_the_projection_radius_with_exact_slope_germ h a data
  have ident:G=ᶠ[𝓝 a](fun w=>conj (utsMgGauss (utsMgGrad V (Q w)))):=base.mono (fun w hw=>congrArg (fun p=>conj (utsMgGauss p)) hw)
  have ps:=fun w hw=>(sdata w hw).2.2
  have dQ:=((Complex.hasDerivAt_exp a).hasFDerivAt.restrictScalars ℝ)
  have estimate:=on_each_true_cartesian_graph_disk_of_one_eighth_the_projection_radius_the_actual_logarithmic_gauss_field_has_linear_gradient_and_cubic_cauchy_riemann_error G Q V qp small dQ.differentiableAt (fun v=>by rw [show fderiv ℝ Q a=_ from dQ.fderiv];rfl) (fun w hw=>(sdata w hw).1) (fun w hw=>(sdata w hw).2.1) ps ident
  obtain ⟨W,A,w0,ana,localLaw⟩:=every_actual_small_slope_minimal_graph_has_a_dominant_horizontal_coordinate_and_a_holomorphic_gauss_germ_in_that_same_coordinate (show 0<‖q‖/8 by positivity) (fun w hw=>(sdata w hw).1) (fun w hw=>(sdata w hw).2.1) (fun w hw=>(ps w hw).trans small)
  have aA:ContDiffAt ℝ 1 A (W q):=w0 ▸ ana.restrictScalars.contDiffAt
  have cc:ContDiffAt ℝ 1 (fun w=>conj (utsMgGauss (utsMgGrad V w))) q:=(aA.comp q (localLaw.self_of_nhds.1.of_le (by simp))).congr_of_eventuallyEq (localLaw.mono (fun w hw=>hw.2.2))
  have cQ:ContDiffAt ℝ 1 Q a:=Complex.contDiff_exp.contDiffAt
  exact ⟨(cc.comp a cQ).congr_of_eventuallyEq ident,estimate.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_canonical_cartesian_gauss_map_of_a_true_minimal_log_height_on_a_unit_disk_has_linear_first_derivative_and_cubic_antiholomorphic_error_at_its_center
