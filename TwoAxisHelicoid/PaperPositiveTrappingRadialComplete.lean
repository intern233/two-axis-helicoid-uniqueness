import TwoAxisHelicoid.PaperPhysicalRadialBallLimitTransfer
import TwoAxisHelicoid.PaperPhysicalRadialBallCompleteness

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Manifold Topology Bundle
open DifferentialGeometry
open scoped Topology ContDiff Manifold ENNReal NNReal
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

set_option backward.isDefEq.respectTransparency false in
/-- A global planar immersive parametrization is radially complete if every
finite radial ball has its physical image trapped in a compact of the open
halfspace, and its physical differential dominates height times Euclidean speed. -/
theorem complete_physical_radial_metric_from_trapped_intrinsic_balls
    (T:E3→L[ℝ]ℝ) {W:ℂ→E3} (pos:∀z,0<T (W z)) (low:∀z v,T (W z)*‖v‖≤‖fderiv ℝ W z v‖)
    (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ) (gs:∀z v,Real.sqrt (g.inner z v v)=‖fderiv ℝ W z v‖/‖W z‖)
    (trapped:∀R:ℝ≥0,∃C:Set E3,IsCompact C ∧ C⊆{v:E3|0<T v} ∧ ∀z:ℂ,riemannianEDistOf g 0 z≤R→W z∈C):
    DifferentialGeometry.RiemannianMetricComplete g:=by
  apply planar_metric_complete_of_bounded_radial_balls g
  intro R
  obtain ⟨C,kc,sub,cap⟩:=trapped (R+1)
  have nz:C.Nonempty:=⟨W 0,cap 0 (by rw [riemannianEDistOf_self];exact zero_le)⟩
  obtain ⟨m,hm,least⟩:=kc.exists_isMinOn nz T.continuous.continuousOn
  obtain ⟨B,upper⟩:=kc.bddAbove_image (f:=fun v:E3=>‖v‖) continuous_norm.continuousOn
  have mp:0<T m:=sub hm
  have bn:0≤B:=(norm_nonneg m).trans (upper ⟨m,hm,rfl⟩)
  let k:ℝ≥0:=⟨B/T m,div_nonneg bn mp.le⟩
  have speed(z:ℂ)(hz:riemannianEDistOf g 0 z≤((R+1:ℝ≥0):ℝ≥0∞))(v:ℂ):‖v‖≤k*Real.sqrt (g.inner z v v):=by
    have havez:=cap z hz
    have small:T m≤T (W z):=least havez
    have big:‖W z‖≤B:=upper ⟨_,havez,rfl⟩
    have wp:0<‖W z‖:=norm_pos_iff.mpr (fun eq=>by have hp:=pos z;rw [eq,map_zero] at hp;exact lt_irrefl _ hp)
    calc
      ‖v‖ ≤ ‖fderiv ℝ W z v‖/T m := (le_div_iff₀ mp).mpr
        (by rw [mul_comm];exact (mul_le_mul_of_nonneg_right small (norm_nonneg _)).trans (low z v))
      _ = (‖W z‖/T m)*Real.sqrt (g.inner z v v):=by rw [gs];field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right big mp.le) (Real.sqrt_nonneg _)
  refine ⟨(k:ℝ)*(R+1),fun z hz=>?_⟩
  exact bounded_parameter_of_intrinsic_ball_tangent_control g (R+1) k speed
    (hz.trans_lt (ENNReal.coe_lt_coe.mpr (by simp)))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.complete_physical_radial_metric_from_trapped_intrinsic_balls
