import TwoAxisHelicoid.LogarithmicGraphCoordinates
import TwoAxisHelicoid.MinimalSurfaceGraphChart
import TwoAxisHelicoid.CurvatureScaleDilation

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology Matrix
open scoped Topology ContDiff

theorem logarithmicGraph_contDiffAt {u : ℂ → ℝ} {z : ℂ}
    (smooth : ContDiffAt ℝ ∞ u z) : ContDiffAt ℝ ∞ (logarithmicGraph u) z := by
  apply contDiffAt_pi.mpr
  intro j
  have exponential : ContDiffAt ℝ ∞ exp z :=
    (show ContDiff ℂ ∞ exp from Complex.contDiff_exp).contDiffAt.restrict_scalars ℝ
  fin_cases j
  · exact reCLM.contDiff.contDiffAt.comp z exponential
  · exact imCLM.contDiff.contDiffAt.comp z exponential
  · exact smooth

theorem logarithmicGraph_fderiv {u : ℂ → ℝ} {z : ℂ}
    (diff : DifferentiableAt ℝ u z) (v : ℂ) :
    fderiv ℝ (logarithmicGraph u) z v= ![(v*exp z).re,(v*exp z).im,fderiv ℝ u z v] := by
  let A := ((1 : ℂ →L[ℂ] ℂ).smulRight (exp z)).restrictScalars ℝ
  have exponential : HasFDerivAt exp A z := (hasDerivAt_exp z).hasFDerivAt.restrictScalars ℝ
  let D : Fin 3 → ℂ →L[ℝ] ℝ := ![reCLM.comp A,imCLM.comp A,fderiv ℝ u z]
  have d : HasFDerivAt (logarithmicGraph u) (ContinuousLinearMap.pi D) z := by
    apply hasFDerivAt_pi.mpr
    intro j
    fin_cases j
    · exact reCLM.hasFDerivAt.comp z exponential
    · exact imCLM.hasFDerivAt.comp z exponential
    · exact diff.hasFDerivAt
  rw [d.fderiv]
  funext j
  fin_cases j <;> rfl

theorem logarithmicGraph_immersion {u : ℂ → ℝ} {z : ℂ}
    (diff : DifferentiableAt ℝ u z) : Function.Injective (fderiv ℝ (logarithmicGraph u) z) := by
  intro v w equal
  rw [logarithmicGraph_fderiv diff,logarithmicGraph_fderiv diff] at equal
  exact mul_right_cancel₀ (exp_ne_zero z) (Complex.ext (congrFun equal 0) (congrFun equal 1))

/-- A log-parametrized minimal graph supplies a genuine Cartesian minimal
graph on a horizontal disk of a controlled radius. The branch, its
regularity, and its minimal graph equation are proved from the actual
spatial map. -/
theorem logarithmic_minimal_graph_cartesian_branch {u : ℂ → ℝ} {a : ℂ}
    (smooth : ∀ z∈ball a 1, ContDiffAt ℝ ∞ u z)
    (minimal : ∀ z∈ball a 1, coordinateMeanCurvature (logarithmicGraph u) z=0) :
    let s := logarithmicGraphBranch a
    let v := u ∘ s
    let c : Fin 3 → ℝ := ![(exp a).re,(exp a).im,0]
    ∀ w∈ball 0 (‖exp a‖/2), ContDiffAt ℝ ∞ v w ∧ MinimalGraphEquation v w ∧
      logarithmicGraph u (s w)=c+euclideanGraph v w := by
  intro s v c w hw
  have branch := logarithmicGraphBranch_control hw
  have ss : ContDiffAt ℝ ∞ s w := branch.2.1.contDiffAt.restrict_scalars ℝ
  have sv : ContDiffAt ℝ ∞ v w := (smooth _ branch.1).comp w ss
  have equality (t : ℂ) (ht : t∈ball 0 (‖exp a‖/2)) :
      logarithmicGraph u (s t)=c+euclideanGraph v t := by
    have e := (logarithmicGraphBranch_control ht).2.2
    ext j
    fin_cases j <;> simp [logarithmicGraph,euclideanGraph,c,v,Function.comp_apply,s,e,
      add_re,add_im]
  have germ : euclideanGraph v=ᶠ[𝓝 w]
      (fun t => logarithmicGraph u (s t)-c) := by
    filter_upwards [isOpen_ball.mem_nhds hw] with t ht
    rw [equality t ht]
    abel
  have composed : coordinateMeanCurvature (logarithmicGraph u ∘ s) w=0 :=
    minimal_surface_reparametrization ((logarithmicGraph_contDiffAt (smooth _ branch.1)).of_le (by norm_num))
      (ss.of_le (by norm_num)) (minimal _ branch.1)
  have translated : coordinateMeanCurvature (fun t => logarithmicGraph u (s t)-c) w=0 := by
    simpa only [one_smul,Function.comp_apply] using
      coordinate_minimal_dilation_translation (a:=1) one_ne_zero c composed
  refine ⟨sv,(euclideanGraph_zero_mean_curvature_iff (sv.of_le (by norm_num))).mp ?_,equality w hw⟩
  rw [coordinateMeanCurvature_congr germ]
  exact translated

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.logarithmicGraph_fderiv
#print axioms TwoAxisHelicoid.logarithmicGraph_immersion
#print axioms TwoAxisHelicoid.logarithmic_minimal_graph_cartesian_branch
