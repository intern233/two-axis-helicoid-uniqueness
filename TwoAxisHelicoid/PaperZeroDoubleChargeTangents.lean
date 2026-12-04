import TwoAxisHelicoid.PaperRegularSurfaceDoubleCharge
import TwoAxisHelicoid.PaperSurfaceSingleBumpTransversality

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1600000
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
theorem doubleCharged_preserves_regular_velocity_at_charge_zero
    (y : Y) (β : SurfaceCircleBump) (u w : RegularSpinCurve Y)
    (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter u.map))
    (hw : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (circleRealParameter w.map))
    (supp : tsupport β.charge⊆u.map ⁻¹' (chartAt ℂ y).source) (z : ℂ × ℂ)
    (stays : SurfaceDoubleChargeStays (chartAt ℂ y) u.map β.charge z)
    (wmap : ∀ p,w.map p=surfaceDoubleCharged (chartAt ℂ y) u.map β.charge z p)
    (t : ℝ) (zero : β.value (t:OrientationCircle)=0) :
    let f := circleRealParameter u.map
    let v := circleRealParameter w.map
    v t=f t ∧ deriv (chartAt ℂ (v t) ∘ v) t=deriv (chartAt ℂ (f t) ∘ f) t := by
  intro f v
  let c := chartAt ℂ y
  have ⟨pz,dz⟩ := β.charge_value_and_derivative_zero t zero
  have pv : v t=f t := (wmap _).trans (surfaceChartBumped_at_zero_value _ pz)
  refine ⟨pv,?_⟩
  by_cases m : f t∈c.source
  · have mv : v t∈c.source := pv.symm ▸ m
    have near : ∀ᶠ s in 𝓝 t,f s∈c.source := f.continuous.continuousAt (c.open_source.mem_nhds m)
    let θ := circleRealParameter β.charge
    have coord : c ∘ v=ᶠ[𝓝 t] (fun s=>c (f s)+θ s*z.1+(θ s)^2*z.2) := by
      filter_upwards [near] with s hs
      change c (w.map (s:OrientationCircle))=_
      rw [wmap]
      exact surfaceDoubleCharged_coordinates stays hs
    have smooth := ((smoothSurfaceChart_at y m).comp t (hu t)).contDiffAt
    have dθ := (β.charge_smooth.differentiable (by simp) t).hasDerivAt
    have dθ' : HasDerivAt θ 0 t := dz ▸ dθ
    have dη : HasDerivAt (fun t=>θ t^2) 0 t := by
      have h := dθ'.pow 2
      rw [mul_zero] at h
      exact h
    have d := (((smooth.differentiableAt (by simp)).hasDerivAt.add (dθ'.mul_const z.1)).add (dη.mul_const z.2)).deriv
    have eq : deriv (c ∘ v) t=deriv (c ∘ f) t := by
      rw [coord.deriv_eq]
      rw [zero_mul,zero_mul,add_zero,add_zero] at d
      exact d
    have ef := chartVelocity_complex_frame (⟨hu t,u.regular t⟩ : SmoothRegularSurfaceGerm f t) y m
    have ev := chartVelocity_complex_frame (⟨hw t,w.regular t⟩ : SmoothRegularSurfaceGerm v t) y mv
    dsimp only at ef ev
    have aux : ∀ (z0 : Y) (hz0 : z0 = f t) (mz0 : z0 ∈ c.source),
        (trivializationAt ℂ (TangentSpace 𝓘(ℂ)) y).continuousLinearEquivAt ℂ z0 mz0 (deriv (chartAt ℂ z0 ∘ v) t) =
          (trivializationAt ℂ (TangentSpace 𝓘(ℂ)) y).continuousLinearEquivAt ℂ (f t) m (deriv (chartAt ℂ (f t) ∘ f) t) →
        deriv (chartAt ℂ z0 ∘ v) t = deriv (chartAt ℂ (f t) ∘ f) t := by
      rintro _ rfl mz0 hL
      let L := (trivializationAt ℂ (TangentSpace 𝓘(ℂ)) y).continuousLinearEquivAt ℂ (f t) m
      exact L.injective hL
    exact aux (v t) pv mv (ev.symm.trans (eq.trans ef))
  · have ns : (t:OrientationCircle)∉tsupport β.charge := fun n=> m (supp n)
    have near := (QuotientAddGroup.continuous_mk : Continuous (fun s : ℝ=>(s:OrientationCircle))).continuousAt.eventually
      ((isClosed_tsupport β.charge).isOpen_compl.mem_nhds ns)
    have stable : v=ᶠ[𝓝 t] f := by
      filter_upwards [near] with s hs
      exact (wmap _).trans (surfaceChartBumped_at_zero_value _ (image_eq_zero_of_notMem_tsupport hs))
    rw [pv,(stable.fun_comp _).deriv_eq]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.doubleCharged_preserves_regular_velocity_at_charge_zero
