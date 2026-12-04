import TwoAxisHelicoid.PaperSpinPhysicalDipoleCut
import TwoAxisHelicoid.PaperRegularFiberSingularIntersection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Complex CategoryTheory
open scoped Topology ContDiff Manifold
variable {Y X:Type} [TopologicalSpace Y] [TopologicalSpace X]
theorem spin_slit_regular_pullback (e:OpenPartialHomeomorph Y ℂ) {s:ℝ} (u:C(OrientationCircle,Y))
    (v:C(OrientationCircle,OrientationCircle)) (same:∀t,v t=spinSurfaceSlitCut e s (u t))
    (coords:∀t:ℝ,u (t:OrientationCircle)∈e.source → DifferentiableAt ℝ (fun w:ℝ=>e (u (w:OrientationCircle))) t)
    (transv:∀t:ℝ,u (t:OrientationCircle)∈e.source→(e (u (t:OrientationCircle))).im=s→
      deriv (fun w:ℝ=>(e (u (w:OrientationCircle))).im) t≠0):
    spinCircleZeroRegular v:=by
  intro t hz
  rw [same,spinSurfaceSlitCut_zero] at hz
  let z (w:ℝ):=e (u (w:OrientationCircle))
  have df:DifferentiableAt ℝ z t:=coords t hz.1
  have di:DifferentiableAt ℝ (fun w=>(z w).im) t:=Complex.imCLM.differentiableAt.comp t df
  have dr:DifferentiableAt ℝ (fun w=>(z w).re) t:=Complex.reCLM.differentiableAt.comp t df
  let n:=deriv (fun w=>(z w).im) t
  have nz:n≠0:=transv t hz.1 hz.2.2
  let A (w:ℝ):=spinSlitWidth (z w).re
  have da:DifferentiableAt ℝ A t:=((dr.mul (dr.const_sub 1)).div_const 4)
  have pos:0<A t:=spin_slit_width_pos.mpr hz.2.1
  let h (w:ℝ):=((z w).im-s)/A w/2
  have dh:HasDerivAt h (n/A t/2) t:=by
    dsimp only [h]
    convert (((di.hasDerivAt.sub_const s).div da.hasDerivAt pos.ne').div_const 2) using 1
    rw [show (z t).im=s from hz.2.2]
    dsimp only [n]
    field_simp
    ring
  refine ⟨h,n/A t/2,div_ne_zero (div_ne_zero nz pos.ne') (by norm_num),dh,?_⟩
  have ru:ContinuousAt (fun w:ℝ=>u (w:OrientationCircle)) t:=(u.continuous.comp QuotientAddGroup.continuous_mk).continuousAt
  filter_upwards [ru (e.open_source.mem_nhds hz.1),df.continuousAt.eventually (spin_slit_real_coordinate_near hz.2.1 hz.2.2)] with w ws wv
  change u (w:OrientationCircle)∈e.source at ws
  rw [same,spinSurfaceSlitCut,ite_eq_left ws]
  exact wv.symm
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_slit_regular_pullback
