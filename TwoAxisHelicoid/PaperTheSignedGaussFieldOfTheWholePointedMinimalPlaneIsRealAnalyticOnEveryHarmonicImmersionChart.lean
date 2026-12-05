import TwoAxisHelicoid.PaperTheSameEntireNonflatPointedMinimalPlaneFromEveryOriginalCurvatureSingularityHasADenseSignedGaussImageApproachedByComparablyCurvedOriginalMaterialInEveryCap
import TwoAxisHelicoid.HarmonicChartUnitNormal
import TwoAxisHelicoid.ChartSecondFundamentalWeingarten
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Manifold
open scoped Topology Manifold ContDiff RealInnerProductSpace
/-- In every actual conformal minimal chart of the pointed plane, the signed spatial normal is
real analytic. Continuity fixes the local sign of the normalized tangent cross product. -/
theorem CenteredOriginalPlaneCharts.signed_geometric_normal_analytic_on_each_actual_minimal_chart
    {s:PaperSurface}{q:ℕ→s.carrier}{b:ℕ→ℝ}{l:Ultrafilter ℕ}{F:ℂ→E3}
    (A:CenteredOriginalPlaneCharts s q b l F){ν:E3→E3}(field:IsGeometricUnitNormalField (range F) ν)(u:ℂ):
    AnalyticOnNhd ℝ (ν ∘ coordinateToEuclidean ∘ (A.disk u).position) (ball 0 (A.radius u)):=by
  let Q:=A.disk u
  let D:=ball (0:ℂ) (A.radius u)
  let H:=coordinateToEuclidean ∘ Q.position
  let J:=coordinateToEuclidean ∘ harmonicChartNormal Q.position
  let V:=ν ∘ H
  let e:OpenPartialHomeomorph ℂ ℂ:=(Homeomorph.refl ℂ).toOpenPartialHomeomorph
  have sub:D⊆ball 0 Q.radius:=ball_subset_ball (A.small u).le
  have im(z:ℂ)(hz:z∈D):H z∈range F:=⟨A.parameter u ⟨z,hz⟩,A.factor u ⟨z,hz⟩⟩
  have window(z:ℂ)(hz:z∈D):∀ᶠ w in 𝓝 z,w∈D:=isOpen_ball.mem_nhds hz
  have id(z:ℂ)(hz:z∈D):J z=euclideanUnitChartNormal Q.position z:=by
    have eq:=(harmonicChartNormal_data (Q.analytic z (sub hz)) (Q.conformal z (sub hz)) (Q.regular z (sub hz))).2.2.2.2.1
    rw [euclidean_chart_normal_eq_unitCross]
    exact congrArg coordinateToEuclidean eq
  have an(z:ℂ)(hz:z∈D):AnalyticAt ℝ J z:=coordinateToEuclidean.analyticAt _ |>.comp (harmonicChartNormal_data (Q.analytic z (sub hz)) (Q.conformal z (sub hz)) (Q.regular z (sub hz))).1
  have unit(z:ℂ)(hz:z∈D):‖J z‖=1:=by rw [id z hz];exact euclideanUnitChartNormal_unit (Q.regular z (sub hz))
  have alt(z:ℂ)(hz:z∈D):V z=J z ∨ V z= -J z:=by
    let T:=coordinateToEuclidean.comp (fderiv ℝ Q.position z)
    have dt:HasFDerivAt H T z:=coordinateToEuclidean.hasFDerivAt.comp z (Q.analytic z (sub hz)).differentiableAt.hasFDerivAt
    have pn(v:ℂ):inner ℝ (T v) (J z)=0:=by
      rw [id z hz]
      apply (chartEuclideanTangent_iff_unitNormal (F:=Q.position) (e:=e) (Q.regular z (sub hz)) _).mp
      exact ⟨v,rfl⟩
    have pm(v:ℂ):inner ℝ (T v) (V z)=0:=field.perpendicular H z T dt ((window z hz).mono (fun w hw=>im w hw)) v
    exact regular_plane_unit_normal_choices (surfaceCartesianEquiv.symm.injective.comp (Q.regular z (sub hz))) (unit z hz) (field.unit _ (im z hz)) pn pm
  intro z hz
  change AnalyticAt ℝ V z
  have hc:ContinuousAt H z:=coordinateToEuclidean.continuous.continuousAt.comp (Q.analytic z (sub hz)).continuousAt
  have vc:ContinuousAt V z:=(field.continuous _ (im z hz)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hc,(window z hz).mono (fun w hw=>im w hw)⟩)
  have diff:ContinuousAt (fun w=>‖V w-J w‖) z:=(vc.sub (an z hz).continuousAt).norm
  have minus(w:ℂ)(hw:w∈D)(h:V w= -J w):‖V w-J w‖=2:=by
    rw [h,sub_eq_add_neg,←neg_add,←two_smul ℝ (J w),norm_neg,norm_smul,Real.norm_of_nonneg (by norm_num:0≤(2:ℝ)),unit w hw,mul_one]
  rcases alt z hz with pos|neg
  · have lt:‖V z-J z‖<1:=by rw [pos,sub_self,norm_zero];norm_num
    apply (an z hz).congr
    filter_upwards [isOpen_ball.mem_nhds hz,diff.eventually_lt_const lt] with w hw small
    exact ((alt w hw).resolve_right (fun h=>by linarith only [small,minus w hw h])).symm
  · have gt:1<‖V z-J z‖:=by rw [minus z hz neg];norm_num
    apply (an z hz).neg.congr
    filter_upwards [isOpen_ball.mem_nhds hz,diff.eventually_const_lt gt] with w hw large
    exact ((alt w hw).resolve_left (fun h=>by rw [h,sub_self,norm_zero] at large;linarith)).symm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalPlaneCharts.signed_geometric_normal_analytic_on_each_actual_minimal_chart
