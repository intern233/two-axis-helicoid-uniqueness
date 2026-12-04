import TwoAxisHelicoid.PaperParabolicMaximumHessian
import TwoAxisHelicoid.ChartSecondFundamentalWeingarten
import Mathlib.Analysis.InnerProductSpace.Calculus
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric
open scoped Topology ContDiff RealInnerProductSpace

theorem physical_squared_radius_first_derivative {Y:ℂ→Fin 3→ℝ} {z:ℂ}
    (sm:DifferentiableAt ℝ Y z) (b:SurfaceEuclideanSpace) (v:ℂ) :
    fderiv ℝ (fun w=>‖coordinateToEuclidean (Y w)-b‖^2) z v=
      2*⟪coordinateToEuclidean (Y z)-b,coordinateToEuclidean (fderiv ℝ Y z v)⟫ := by
  have d:=((coordinateToEuclidean.hasFDerivAt.comp z sm.hasFDerivAt).sub_const b).norm_sq.fderiv
  simpa only [two_smul,add_apply,ContinuousLinearMap.comp_apply,innerSL_apply_apply,two_mul,Function.comp_apply] using DFunLike.congr_fun d v

/-- The ordinary chart Hessian of the physical squared radius, computed in
any smooth chart in the actual Cartesian coordinates of the immersion. -/
theorem physical_squared_radius_chart_hessian {Y:ℂ→Fin 3→ℝ} {z:ℂ}
    (sm:ContDiffAt ℝ 2 Y z) (b:SurfaceEuclideanSpace) (v:ℂ) :
    fderiv ℝ (fderiv ℝ (fun w=>‖coordinateToEuclidean (Y w)-b‖^2)) z v v=
      2*(‖coordinateToEuclidean (fderiv ℝ Y z v)‖^2+
        ⟪coordinateToEuclidean (Y z)-b,coordinateToEuclidean (fderiv ℝ (fderiv ℝ Y) z v v)⟫) := by
  let X:=fun w=>coordinateToEuclidean (Y w)-b
  let D:=fun w=>coordinateToEuclidean (fderiv ℝ Y w v)
  let f:=fun w=>‖X w‖^2
  have sf:ContDiffAt ℝ 2 f z:=((coordinateToEuclidean.contDiff.contDiffAt.comp z sm).sub contDiffAt_const).norm_sq (𝕜:=ℝ)
  have dx:=((coordinateToEuclidean.hasFDerivAt.comp z (sm.differentiableAt two_ne_zero).hasFDerivAt).sub_const b)
  let ev: (ℂ→L[ℝ]Fin 3→ℝ)→L[ℝ](Fin 3→ℝ):=ContinuousLinearMap.apply ℝ (Fin 3→ℝ) v
  have ds:=(sm.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have dv:=coordinateToEuclidean.hasFDerivAt.comp z (ev.hasFDerivAt.comp z ds.hasFDerivAt)
  have data:=((dx.inner ℝ dv).const_smul (2:ℝ))
  have germ:(fun w=>fderiv ℝ f w v)=ᶠ[𝓝 z](fun w=>(2:ℝ) • inner ℝ (X w) (D w)):=by
    filter_upwards [sm.eventually (by norm_num)] with w hw
    exact physical_squared_radius_first_derivative (hw.differentiableAt (by norm_num)) b v
  rw [←parabolic_hessian_apply sf v v]
  have result:=DFunLike.congr_fun ((germ.fderiv_eq (𝕜:=ℝ)).trans data.fderiv) v
  change _=2*(⟪X z,coordinateToEuclidean (fderiv ℝ (fderiv ℝ Y) z v v)⟫+⟪D z,D z⟫) at result
  rw [real_inner_self_eq_norm_sq] at result
  exact result.trans (by change 2*(_+‖D z‖^2)=2*(‖D z‖^2+_);ring)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_squared_radius_first_derivative
#print axioms TwoAxisHelicoid.Paper.physical_squared_radius_chart_hessian
