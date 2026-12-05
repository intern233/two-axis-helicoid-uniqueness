import TwoAxisHelicoid.PaperEveryStrictLowerBoundForTheTruePrincipalCurvatureOfAChartOfThePointedPlaneIsRealizedByASingleOriginalMaterialSequenceConvergingToItsExactCenter
import TwoAxisHelicoid.SmoothImmersionLeftInverse
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff

/-- The curvature of the actual chart is intrinsic to its spatial image. Any other
regular minimal parametrization through the point whose image lies in the same
embedded trace has exactly the same principal curvature there. -/
theorem CenteredOriginalPlaneCharts.principal_curvature_of_any_regular_minimal_patch_with_values_in_the_embedded_trace_agrees_with_the_true_pointed_chart
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{F:ℂ→E3}
    (A:CenteredOriginalPlaneCharts s q b l F)(emb:IsEmbedding F)(u:ℂ)(H:ℂ→Fin 3→ℝ)
    {V:Set ℂ}(op:IsOpen V)(zero:(0:ℂ)∈V)
    (data:∀z∈V,ContDiffAt ℝ ∞ H z ∧ Injective (fderiv ℝ H z))
    (minimal:coordinateMeanCurvature H 0=0)(center:coordinateToEuclidean (H 0)=F u)
    (inside:∀z∈V,coordinateToEuclidean (H z)∈range F):
    chartCurvatureScale H 0=chartCurvatureScale (A.disk u).position 0:=by
  classical
  let Q:=A.disk u
  let D:=ball (0:ℂ) (A.radius u)
  let p:D:=⟨0,mem_ball_self (A.positive u)⟩
  have q0:(0:ℂ)∈ball 0 Q.radius:=mem_ball_self Q.positive
  have qreg(z:ℂ)(hz:z∈ball 0 Q.radius):ContDiffAt ℝ ∞ Q.position z ∧ Injective (fderiv ℝ Q.position z):=⟨(Q.analytic z hz).contDiffAt,Q.regular z hz⟩
  have x0:H 0=Q.position 0:=by
    have eq:=center.trans ((congrArg F (A.center u)).symm.trans (A.factor u p))
    exact surfaceCartesianEquiv.symm.injective eq
  obtain ⟨g,U,uo,uz,gs,left⟩:=smooth_local_left_inverse (qreg 0 q0).1 (qreg 0 q0).2
  let f:=fun z=>if h:coordinateToEuclidean (H z)∈range F then h.choose else u
  have eq(z:ℂ)(hz:z∈V):F (f z)=coordinateToEuclidean (H z):=by simp only [f,dite_eq_left (inside z hz)];exact (inside z hz).choose_spec
  have f0:f 0=u:=emb.injective ((eq 0 zero).trans center)
  have germ:F ∘ f=ᶠ[𝓝 0] coordinateToEuclidean ∘ H:=eventually_of_mem (op.mem_nhds zero) (fun _ h=>eq _ h)
  have fc:ContinuousAt f 0:=emb.isInducing.continuousAt_iff.mpr ((coordinateToEuclidean.continuous.continuousAt.comp (data 0 zero).1.continuousAt).congr_of_eventuallyEq germ)
  let O:=(A.parameter u) '' (Subtype.val ⁻¹' U)
  have opening:IsOpen O:=(A.open_embedding u).isOpenMap _ (uo.preimage continuous_subtype_val)
  have here:u∈O:=⟨p,uz,A.center u⟩
  let φ:=g ∘ H
  have φ0:φ 0=0:=by change g (H 0)=0;rw [x0];exact left 0 uz
  have changeChart:H=ᶠ[𝓝 0] Q.position ∘ φ:=by
    filter_upwards [fc.tendsto (opening.mem_nhds (f0.symm ▸ here)),op.mem_nhds zero] with z hz inV
    obtain ⟨w,good,same⟩:=hz
    have val:Q.position w=H z:=surfaceCartesianEquiv.symm.injective ((A.factor u w).symm.trans ((congrArg F same).trans (eq z inV)))
    change H z=Q.position (g (H z))
    rw [←val,left w good]
  have smooth:ContDiffAt ℝ ∞ φ 0:=(x0.symm ▸ gs).comp 0 (data 0 zero).1
  have datum:=harmonicChartNormal_data (Q.analytic 0 q0) (Q.conformal 0 q0) (Q.regular 0 q0)
  have mean:coordinateMeanCurvature Q.position 0=0:=by
    rw [conformal_coordinate_mean_curvature_formula datum.2.1.ne' rfl datum.2.2.1.symm datum.2.2.2.1,(Q.harmonic 0 q0).2.eq_of_nhds]
    simp
  have exactCurv:=local_minimal_curvature_scale_of_change op isOpen_ball data qreg zero (φ0.symm ▸ q0) minimal (φ0.symm ▸ mean) changeChart (smooth.of_le (by simp))
  simpa only [φ0] using exactCurv
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalPlaneCharts.principal_curvature_of_any_regular_minimal_patch_with_values_in_the_embedded_trace_agrees_with_the_true_pointed_chart

