import TwoAxisHelicoid.PaperJointLocallyUniformControlInAFixedMovingSampleBall
import TwoAxisHelicoid.PaperOneFixedSmallBallMeetsOnlyOneComponentOfEachMaterialHeightInAC1RegularDirection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology

/-- For every fixed linear height, each regular parameter point has one
fixed neighborhood on which samples of every exact height lie in a
single level component of the actual approximating parameter disk. -/
theorem ActualRegularLimitPatch.regular_linear_height_points_uniformly_meet_only_one_actual_parameter_level_component
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{L:Set E3}{x:E3}
    (Q:ActualRegularLimitPatch s a l L x)(P:(Fin 3→ℝ)→L[ℝ]ℝ)
    (z:ℂ)(hz:z∈ball 0 (1/4096:ℝ))(nz:fderiv ℝ (P ∘ Q.position) z≠0):
    let U:=ball (0:ℂ) (1/4096:ℝ)
    let F:=fun j w=>P (a j • s.position (Q.parameter j w))
    ∃δ:ℝ,0<δ ∧ ball z δ⊆U ∧ ∀ᶠ j in (l:Filter ℕ),∀p∈ball z δ,∀q∈ball z δ,F j q=F j p→
      q∈connectedComponentIn {w:ℂ|w∈U ∧ F j w=F j p} p:=by
  let U:=ball (0:ℂ) (1/4096:ℝ)
  let X:=fun j w=>a j • s.position (Q.parameter j w)
  let F:=fun j=>P ∘ X j
  let D:=fderiv ℝ (P ∘ Q.position) z
  obtain ⟨u,hu⟩:∃u:ℂ,D u≠0:=by
    by_contra! all
    apply nz
    ext t
    exact all t
  let v:ℂ:=(D u)⁻¹ • u
  have dv:D v=1:=by change D ((D u)⁻¹ • u)=1;rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hu]
  have center:D=P.comp (fderiv ℝ Q.position z):=
    (P.hasFDerivAt.comp z (Q.analytic z hz).differentiableAt.hasFDerivAt).fderiv
  have diff(j:ℕ)(w:ℂ)(hw:w∈U):HasFDerivAt (F j) (P.comp (fderiv ℝ (X j) w)) w:=
    P.hasFDerivAt.comp w (Q.differentiable j w hw).hasFDerivAt
  apply locally_uniform_positive_directional_control_gives_one_component_in_a_fixed_small_ball (l:Filter ℕ) F U z v (P (Q.position z)) (fun j w hw=>(diff j w hw).differentiableAt)
  · intro ε ep
    obtain ⟨r,rp,_,bound⟩:=locally_uniform_continuous_limit_controls_all_moving_values_in_a_single_ball
      isOpen_ball hz (P.uniformContinuous.comp_tendstoLocallyUniformlyOn Q.values)
      (P.continuous.continuousAt.comp (Q.analytic z hz).continuousAt) ε ep
    exact ⟨r,rp,by simpa only [Real.dist_eq,Function.comp_apply,F,X] using bound⟩
  · let E:(ℂ→L[ℝ](Fin 3→ℝ))→L[ℝ]ℝ:=P.comp (ContinuousLinearMap.apply ℝ (Fin 3→ℝ) v)
    have cder:ContinuousAt (fderiv ℝ Q.position) z:=(Q.analytic z hz).contDiffAt.continuousAt_fderiv (n:=2) (by norm_num)
    obtain ⟨r,rp,sub,bound⟩:=locally_uniform_continuous_limit_controls_all_moving_values_in_a_single_ball
      isOpen_ball hz (E.uniformContinuous.comp_tendstoLocallyUniformlyOn Q.derivatives)
      (E.continuous.continuousAt.comp cder) (1/2) (by norm_num)
    have ev:E (fderiv ℝ Q.position z)=1:=by change P ((fderiv ℝ Q.position z) v)=1;rw [center] at dv;exact dv
    refine ⟨r,rp,sub,?_⟩
    filter_upwards [bound] with j hj w hw
    have h:=hj w hw
    simp only [Function.comp_apply,ev,Real.dist_eq] at h
    rw [abs_sub_comm] at h
    rw [(diff j w (sub hw)).fderiv]
    exact h.le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.ActualRegularLimitPatch.regular_linear_height_points_uniformly_meet_only_one_actual_parameter_level_component
