import TwoAxisHelicoid.PaperSpinMarkedCoordinateDerivative
import TwoAxisHelicoid.PaperRealPlanarTangentTurning
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Filter Complex Manifold
open scoped Topology Manifold ContDiff Bundle
open scoped SmoothPlanarSpin
variable {Y Z:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
variable (F:ContMDiffMap 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Y Z ∞)

omit [IsManifold 𝓘(ℂ) ω Y] [IsManifold 𝓘(ℂ) ω Z] in
/-- The ordinary real chain rule for the intrinsic chart velocities in the paper. -/
theorem spinMarked_velocity_chain (u:C(OrientationCircle,Y)) (smooth:ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (circleRealParameter u)) (t:ℝ) :
    surfaceCurveVelocity ((⟨F,F.contMDiff.continuous⟩ : C(Y,Z)).comp u) t =
        spinMarkDerivative F (u (t:OrientationCircle)) (surfaceCurveVelocity u t) := by
    let y := u (t : OrientationCircle)
    let z := F y
    let f : ℝ → ℂ := fun r => chartAt ℂ y (u (r : OrientationCircle))
    let g : ℂ → ℂ := chartAt ℂ z ∘ F ∘ (chartAt ℂ y).symm
    have hf_cd : ContDiffAt ℝ 1 f t := (contMDiffAt_iff_target.mp (smooth t)).2.contDiffAt
    have hf : HasDerivAt f (surfaceCurveVelocity u t) t :=
      (hf_cd.differentiableAt (by simp)).hasDerivAt
    have hmd : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F y := F.contMDiff.mdifferentiable (by simp) y
    let L_F : ℂ →L[ℝ] ℂ :=
      (tangentSpaceCastModel 𝓘(ℝ,ℂ) z).toContinuousLinearMap.comp
        ((mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F y).comp (tangentSpaceCastModel 𝓘(ℝ,ℂ) y).symm.toContinuousLinearMap)
    have hg_fd : HasFDerivAt g L_F (f t) := by
      have h1 : HasFDerivWithinAt g L_F univ (f t) := by
        simpa only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
          OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
          modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id,
          g, f, z, y, L_F] using hmd.hasMFDerivAt.2
      exact hasFDerivWithinAt_univ.mp h1
    have hcomp_d : HasDerivAt (g ∘ f)
        (L_F (surfaceCurveVelocity u t)) t := by
      simpa [ContinuousLinearMap.comp_apply] using
        (hg_fd.comp t hf.hasFDerivAt).hasDerivAt
    have hev : (fun r : ℝ => chartAt ℂ z (((⟨F,F.contMDiff.continuous⟩ : C(Y,Z)).comp u) (r : OrientationCircle))) =ᶠ[𝓝 t] (g ∘ f) := by
      have hsrc : ∀ᶠ r : ℝ in 𝓝 t, u (r : OrientationCircle) ∈ (chartAt ℂ y).source :=
        smooth.continuous.continuousAt ((chartAt ℂ y).open_source.mem_nhds (mem_chart_source ℂ y))
      filter_upwards [hsrc] with r hr
      change chartAt ℂ z (F (u (r : OrientationCircle))) =
        chartAt ℂ z (F ((chartAt ℂ y).symm (chartAt ℂ y (u (r : OrientationCircle)))))
      rw [(chartAt ℂ y).left_inv hr]
    exact (hcomp_d.congr_of_eventuallyEq hev).deriv

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinMarked_velocity_chain
