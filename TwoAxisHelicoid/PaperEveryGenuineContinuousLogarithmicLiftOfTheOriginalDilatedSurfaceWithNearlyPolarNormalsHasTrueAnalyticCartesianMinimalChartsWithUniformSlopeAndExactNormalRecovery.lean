import TwoAxisHelicoid.PaperTheActualLogarithmicMaterialHeightAndItsCartesianSlopeAgreeWithAnyTrueLocalCartesianGraphThroughTheCanonicalExponentialCoordinate
import TwoAxisHelicoid.PaperTheActualAnalyticHeightAndPhysicalSteepestSlopeOfEveryContinuousCartesianSectionOfTheOriginalDilatedSurfaceRecoverItsTrueFramedNormalAndSatisfyTheClassicalMinimalGraphEquation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology
open scoped Topology RealInnerProductSpace ContDiff

theorem every_true_continuous_material_logarithmic_section_of_the_original_dilated_surface_has_actual_cartesian_minimal_graph_germs_with_uniform_slope_and_true_normal_recovery
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {a:ℝ}(ap:0<a){m:E3}(unit:‖m‖=1){Ω:Set ℂ}(op:IsOpen Ω)
    {f:ℂ→s.carrier}(cf:ContinuousOn f Ω)
    (proj:∀w∈Ω,concentrationPlaneProjection unit (a • coordinateToEuclidean (s.position (f w)))=exp w)
    {δ:ℝ}(dp:0≤δ)(ds:δ≤1/4)
    (pole:∀w∈Ω,let v:=N (coordinateToEuclidean (s.position (f w)));‖v-m‖≤δ ∨ ‖v+m‖≤δ):
    let X:=fun q:s.carrier=>coordinateToEuclidean (s.position q)
    let h:=fun w=>inner ℝ (a • X (f w)) m
    ∀z∈Ω,∃u:ℂ→ℝ, (h=ᶠ[𝓝 z] u ∘ exp) ∧
      (∀ᶠ y in 𝓝 (exp z),AnalyticAt ℝ u y ∧ MinimalGraphEquation u y ∧ ‖utsMgGrad u y‖≤2*δ) ∧
      concentrationPlaneProjection unit (N (X (f z)))=
        -(inner ℝ (N (X (f z))) m) • utsMgGrad u (exp z):=by
  intro X h z hz
  let q:=exp z
  let K:=materialHorizontalLogInverse 1 z
  obtain ⟨kq,cc,back,forward⟩:=the_true_unit_logarithmic_projection_has_a_continuous_local_two_sided_inverse_in_a_whole_neighborhood z
  have kt:Tendsto K (𝓝 q) (𝓝 z):=by simpa only [kq] using cc.self_of_nhds.tendsto
  have window:∀ᶠ y in 𝓝 q,K y∈Ω ∧ ContinuousAt K y ∧ exp (K y)=y:=by
    filter_upwards [kt (op.mem_nhds hz),cc,back] with y hy cy eq
    exact ⟨hy,cy,eq⟩
  obtain ⟨r,rp,good⟩:=Metric.mem_nhds_iff.mp window
  let B:=ball q r
  let ψ:=f ∘ K
  let u:=fun t=>inner ℝ (a • X (ψ t)) m
  have cψ:ContinuousOn ψ B:=fun y hy=>(((cf _ (good hy).1).continuousAt (op.mem_nhds (good hy).1)).comp (good hy).2.1).continuousWithinAt
  have pψ(y:ℂ)(hy:y∈B):concentrationPlaneProjection unit (a • X (ψ y))=y:=(proj _ (good hy).1).trans (good hy).2.2
  have near(y:ℂ)(hy:y∈B):1-δ≤|inner ℝ (N (X (ψ y))) m| ∧ ‖concentrationPlaneProjection unit (N (X (ψ y)))‖≤δ:=
    near_either_fixed_normal_pole_the_vertical_component_is_separated_from_zero_and_the_horizontal_component_is_small unit (pole _ (good hy).1)
  have tr(y:ℂ)(hy:y∈B):inner ℝ (N (X (ψ y))) m≠0:=by
    have bd:0 < |inner ℝ (N (X (ψ y))) m|:=lt_of_lt_of_le (by linarith : 0<1-δ) (near y hy).1
    exact abs_pos.mp bd
  have chart:=an_actual_continuous_cartesian_section_of_the_original_surface_has_analytic_minimal_height_and_recovers_the_projected_normal_from_its_slope s normal ap unit isOpen_ball cψ pψ tr
  have full(y:ℂ)(hy:y∈B):‖utsMgGrad u y‖≤2*δ:=by
    have eq:=congrArg norm (chart y hy).2.2
    change ‖concentrationPlaneProjection unit (N (X (ψ y)))‖=‖-(inner ℝ (N (X (ψ y))) m) • utsMgGrad u y‖ at eq
    rw [norm_smul,Real.norm_eq_abs,abs_neg] at eq
    have bound:|inner ℝ (N (X (ψ y))) m| * ‖utsMgGrad u y‖≤δ:=eq ▸ (near y hy).2
    nlinarith only [bound,mul_le_mul_of_nonneg_right (near y hy).1 (norm_nonneg (utsMgGrad u y)),mul_le_mul_of_nonneg_right ds (norm_nonneg (utsMgGrad u y)),dp]
  have qin:q∈B:=mem_ball_self rp
  refine ⟨u,?_,?_,?_⟩
  · filter_upwards [forward] with t eq
    change K (exp t)=t at eq
    change h t=h (K (exp t));rw [eq]
  · filter_upwards [ball_mem_nhds q rp] with y hy
    exact ⟨(chart y hy).1,(chart y hy).2.1,full y hy⟩
  · have atq:ψ q=f z:=congrArg f kq
    have trueN:= (chart q qin).2.2
    change concentrationPlaneProjection unit (N (X (ψ q)))= -(inner ℝ (N (X (ψ q))) m) • utsMgGrad u q at trueN
    rwa [atq] at trueN
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_true_continuous_material_logarithmic_section_of_the_original_dilated_surface_has_actual_cartesian_minimal_graph_germs_with_uniform_slope_and_true_normal_recovery
