import TwoAxisHelicoid.PaperSpinMarkedCoordinateDerivative
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Filter Complex Manifold
open scoped Topology Manifold ContDiff Bundle
open scoped SmoothPlanarSpin
variable {Y Z:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
variable (f:ContMDiffMap 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Y Z ∞)

def spinMarkRatio (L:ℂ→L[ℝ]ℂ) (w:ℂ) : ℂ := L w/(spinMarkDz L*w)

theorem spinMark_ratio_in_chart (p y:Y) (hy:y∈(chartAt ℂ p).source) (hz:f y∈(chartAt ℂ (f p)).source) (v:ℂ) :
    spinMarkRatio (spinMarkDerivative f y) v=spinMarkRatio (spinMarkLocalDerivative f p y) (spinMarkCoframe p y*v) := by
  have mulY:=spinMark_frame_inverse hy
  have mulZ:=spinMark_frame_inverse hz
  have nz:spinMarkCoframe (f p) (f y)≠0:=by intro h;rw [h,zero_mul] at mulZ;exact zero_ne_one mulZ
  have reduce : spinMarkFrame p y*(spinMarkCoframe p y*v)=v := by rw [←mul_assoc,mul_comm (spinMarkFrame p y),mulY,one_mul]
  rw [spinMarkRatio,spinMarkRatio,spinMark_local_derivative f p y hy hz,reduce,(spinMark_chart_change (spinMark_local_derivative f p y hy hz)).1]
  have den : spinMarkCoframe (f p) (f y)*spinMarkDz (spinMarkDerivative f y)*spinMarkFrame p y*(spinMarkCoframe p y*v)=
      spinMarkCoframe (f p) (f y)*(spinMarkDz (spinMarkDerivative f y)*v) := by linear_combination (norm:=ring) (spinMarkCoframe (f p) (f y)*spinMarkDz (spinMarkDerivative f y))*reduce
  rw [den,mul_div_mul_left _ _ nz]

theorem spinMark_curve_ratio_continuous (oriented:∀ y,0<LinearMap.det (spinMarkDerivative f y).toLinearMap)
    (u:C(OrientationCircle,Y)) (sm:ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (circleRealParameter u)) (reg:∀ t,surfaceCurveVelocity u t≠0) :
    Continuous (fun t:unitInterval=>spinMarkRatio (spinMarkDerivative f (u (t.val:OrientationCircle))) (surfaceCurveVelocity u t.val)) := by
  let y:=fun t:unitInterval=>u (t.val:OrientationCircle)
  have cy:Continuous y:=sm.continuous.comp continuous_subtype_val
  let v:=fun t:unitInterval=>surfaceCurveVelocity u t.val
  apply continuous_iff_continuousAt.mpr
  intro t
  let e:=trivializationAt ℂ (TangentSpace 𝓘(ℂ) :Y→Type) (y t)
  let w:=fun s:unitInterval=>(e (surfaceCurveVelocityField u sm s)).2
  have et:y t∈(chartAt ℂ (y t)).source:=mem_chart_source _ _
  have src : (surfaceCurveVelocityField u sm t)∈e.source:=et
  have cet : ContinuousAt w t :=
    continuous_snd.continuousAt.comp ((e.continuousAt src).comp (surfaceCurveVelocityField u sm).continuous.continuousAt)
  have coord (s) (h:y s∈(chartAt ℂ (y t)).source) : w s=spinMarkCoframe (y t) (y s)*v s := by
    have a:=SmoothPlanarSpin.surface_tangent_real_complex_change h (v s)
    exact a.symm.trans (((trivializationAt ℂ (TangentSpace 𝓘(ℝ,ℂ) :Y→Type) (y t)).continuousLinearMapAt_apply_of_mem ℝ h (v s)).symm.trans (spinMark_real_read h _))
  let D:=fun s:unitInterval=>spinMarkLocalDerivative f (y t) (y s)
  have cD : ContinuousAt D t:=((f.contMDiff (y t)).mfderiv_const (by simp : ∞+1≤∞)).continuousAt.comp cy.continuousAt
  have dz:=spinMarkPart_smooth.continuous.continuousAt.comp cD
  have zt : f (y t)∈(chartAt ℂ (f (y t))).source:=mem_chart_source _ _
  have invY:=spinMark_frame_inverse et
  have invZ:=spinMark_frame_inverse zt
  have nw:w t≠0:=by rw [coord t et];exact mul_ne_zero (fun h=>by simp [h] at invY) (reg t.val)
  have powz:spinMarkDz (spinMarkDerivative f (y t))≠0:=(spinMark_positive_unit ((spinMark_positive_det_iff _).mp (oriented _)) (v:=(1:ℂ)) one_ne_zero).1
  have nD:spinMarkDz (D t)≠0 := by
    rw [show spinMarkDz (D t)=_ from (spinMark_chart_change (spinMark_local_derivative f (y t) (y t) et zt)).1]
    exact mul_ne_zero (mul_ne_zero (fun h=>by simp [h] at invZ) powz) (fun h=>by simp [h] at invY)
  have con := (cD.clm_apply cet).div (dz.mul cet) (mul_ne_zero nD nw)
  refine con.congr_of_eventuallyEq ?_
  filter_upwards [cy.continuousAt ((chartAt ℂ (y t)).open_source.mem_nhds et),
    (f.contMDiff.continuous.comp cy).continuousAt ((chartAt ℂ (f (y t))).open_source.mem_nhds zt)] with s hs hz
  exact (spinMark_ratio_in_chart f (y t) (y s) hs hz (v s)).trans (congrArg (spinMarkRatio (D s)) (coord s hs).symm)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinMark_curve_ratio_continuous
