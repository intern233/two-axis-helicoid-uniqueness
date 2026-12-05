import TwoAxisHelicoid.SublinearSeparationLogFlux
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Topology Metric Complex
open scoped ContDiff Topology Matrix
/-- The nonlinear logarithmic equation is local even next to a truncated chart boundary. No fixed-radius disk of minimality around the test point is needed. -/
theorem the_logarithmic_minimal_graph_equation_at_one_point_follows_from_its_rescaled_spatial_mean_curvature_at_that_point
    {u : ℂ→ℝ} {a : ℂ} (smooth : ContDiffAt ℝ 2 u a)
    (minimal : coordinateMeanCurvature (logarithmicGraph u) a = 0) : SublinearSepLogMinimal u a := by
  let s := logarithmicGraphBranch a
  let v := u ∘ s
  let c : Fin 3 → ℝ := ![(exp a).re,(exp a).im,0]
  have zp : 0 < ‖exp a‖/2 := half_pos (norm_pos_iff.mpr (exp_ne_zero a))
  have ma : (0:ℂ) ∈ ball 0 (‖exp a‖/2) := mem_ball_self zp
  have sa : s 0=a := logarithmicGraphBranch_center a
  have ss : ContDiffAt ℝ 2 s 0 := (logarithmicGraphBranch_control ma).2.1.contDiffAt.restrict_scalars ℝ
  have su : ContDiffAt ℝ 2 u (s 0) := sa ▸ smooth
  have sv : ContDiffAt ℝ 2 v 0 := su.comp 0 ss
  have eq (y : ℂ) (hy : y ∈ ball 0 (‖exp a‖/2)) : logarithmicGraph u (s y)=c+euclideanGraph v y := by
    have h := (logarithmicGraphBranch_control hy).2.2
    ext i
    fin_cases i <;> simp [logarithmicGraph,euclideanGraph,c,v,s,h,add_re,add_im]
  have germ : euclideanGraph v=ᶠ[𝓝 0] (fun y=>logarithmicGraph u (s y)-c) := by
    filter_upwards [isOpen_ball.mem_nhds ma] with y hy
    rw [eq y hy];abel
  have lg : ContDiffAt ℝ 2 (logarithmicGraph u) (s 0) := by
    apply contDiffAt_pi.mpr
    intro i
    have e : ContDiffAt ℝ 2 exp (s 0) := (show ContDiff ℂ 2 exp from Complex.contDiff_exp).contDiffAt.restrict_scalars ℝ
    fin_cases i
    · exact reCLM.contDiff.contDiffAt.comp _ e
    · exact imCLM.contDiff.contDiffAt.comp _ e
    · exact su
  have composed : coordinateMeanCurvature (logarithmicGraph u ∘ s) 0=0 :=
    minimal_surface_reparametrization lg ss (sa ▸ minimal)
  have trans : coordinateMeanCurvature (fun y=>logarithmicGraph u (s y)-c) 0=0 := by
    simpa only [one_smul,Function.comp_apply] using coordinate_minimal_dilation_translation (a:=1) one_ne_zero c composed
  have mv : MinimalGraphEquation v 0 := (euclideanGraph_zero_mean_curvature_iff sv).mp (by rw [coordinateMeanCurvature_congr germ];exact trans)
  let D := {z:ℂ | DifferentiableAt ℝ v (exp z-exp a)}
  have nearby : ∀ᶠ y in 𝓝 (0:ℂ), DifferentiableAt ℝ v y := (sv.eventually (by simp)).mono fun _ hy => hy.differentiableAt (by norm_num)
  have tend : Tendsto (fun z:ℂ=>exp z-exp a) (𝓝 a) (𝓝 0) := by
    rw [←sub_self (exp a)]
    exact (continuous_exp.tendsto a).sub tendsto_const_nhds
  have Dmem : D ∈ 𝓝 a := tend nearby
  refine sublinear_sep_log_minimal_of_cartesian (v:=v) (inter_mem (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : 0 < (1:ℝ)))) Dmem) ?_ (fun _ hz=>hz.2) sv mv
  intro z hz
  filter_upwards [isOpen_ball.mem_nhds hz.1] with y hy
  simp only [v,s,Function.comp_apply,sublinear_sep_branch_exp hy]
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.the_logarithmic_minimal_graph_equation_at_one_point_follows_from_its_rescaled_spatial_mean_curvature_at_that_point
