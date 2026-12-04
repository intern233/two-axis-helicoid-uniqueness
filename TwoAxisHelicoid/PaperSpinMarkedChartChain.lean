import TwoAxisHelicoid.PaperSpinMarkedCoordinateDerivative
import TwoAxisHelicoid.PaperNativePunctureOneForm

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex Function Bundle
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff Manifold SmoothPlanarSpin

variable {Y Z:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]

/-- Restrict a complex manifold derivative to the underlying real tangent planes. -/
theorem spinMark_has_real_derivative {f:Y→Z} {x:Y} (h:MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) :
    HasMFDerivAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f x
      ((show ℂ→L[ℂ]ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) f x).restrictScalars ℝ) := by
  refine ⟨h.continuousAt,?_⟩
  let g:ℂ→ℂ:=chartAt ℂ (f x) ∘ f ∘ (chartAt ℂ x).symm
  let L:= (show ℂ→L[ℂ]ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) f x)
  have hc:HasFDerivWithinAt g L univ (chartAt ℂ x x) := by
    let M := (tangentSpaceCastModel 𝓘(ℂ) (f x)).toContinuousLinearMap.comp
      ((mfderiv 𝓘(ℂ) 𝓘(ℂ) f x).comp (tangentSpaceCastModel 𝓘(ℂ) x).symm.toContinuousLinearMap)
    have hM:M=L:=by apply ContinuousLinearMap.ext; intro v; rfl
    rw [←hM]
    simpa only [writtenInExtChartAt,extChartAt,OpenPartialHomeomorph.extend_coe,OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.comp_id,Function.id_comp,range_id,g,M] using h.hasMFDerivAt.2
  have hr:HasFDerivWithinAt g (L.restrictScalars ℝ) univ (chartAt ℂ x x) :=
    ((hasFDerivWithinAt_univ.mp hc).restrictScalars ℝ).hasFDerivWithinAt
  let N := (tangentSpaceCastModel 𝓘(ℝ,ℂ) (f x)).toContinuousLinearMap.comp
      ((L.restrictScalars ℝ).comp (tangentSpaceCastModel 𝓘(ℝ,ℂ) x).symm.toContinuousLinearMap)
  have hN:N=L.restrictScalars ℝ:=by apply ContinuousLinearMap.ext; intro v; rfl
  rw [←hN] at hr
  simpa only [writtenInExtChartAt,extChartAt,OpenPartialHomeomorph.extend_coe,OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.comp_id,Function.id_comp,range_id,g,L,N] using hr


/-- Wirtinger covariance between any two maximal analytic charts, not just the
chosen atlas guards used by the tangent-bundle implementation. -/
theorem spinMark_arbitrary_charts (f:Y→Z) (e:OpenPartialHomeomorph Y ℂ) (d:OpenPartialHomeomorph Z ℂ)
    (he:e∈IsManifold.maximalAtlas 𝓘(ℂ) ω Y) (hd:d∈IsManifold.maximalAtlas 𝓘(ℂ) ω Z)
    (z:ℂ) (hz:z∈e.target) (hy:f (e.symm z)∈d.source)
    (hf:MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f (e.symm z)) :
    spinMarkDz (fderiv ℝ (d ∘ f ∘ e.symm) z) =
      (show ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) d (f (e.symm z)) (1:ℂ)) * spinMarkDz (spinMarkDerivative f (e.symm z)) *
        (show ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) e.symm z (1:ℂ)) := by
  have hi:=spinMark_has_real_derivative ((contMDiffAt_symm_of_mem_maximalAtlas he hz).mdifferentiableAt (by simp))
  have ho:=spinMark_has_real_derivative ((contMDiffAt_of_mem_maximalAtlas hd hy).mdifferentiableAt (by simp))
  apply (spinMark_chart_change (L:=spinMarkDerivative f (e.symm z)) ?_).1
  intro w
  have chain:=mfderiv_comp_apply z ho.mdifferentiableAt (hf.comp z hi.mdifferentiableAt) w
  rw [mfderiv_comp_apply z hf hi.mdifferentiableAt,hi.mfderiv] at chain
  simp only [Function.comp_apply] at chain
  rw [ho.mfderiv,mfderiv_eq_fderiv] at chain
  apply chain.trans
  exact (spinMark_line_scalar (mfderiv 𝓘(ℂ) 𝓘(ℂ) d (f (e.symm z))) _).trans (by
    exact congrArg (fun v:ℂ=>(show ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) d (f (e.symm z)) (1:ℂ))*spinMarkDerivative f (e.symm z) v) (spinMark_line_scalar (mfderiv 𝓘(ℂ) 𝓘(ℂ) e.symm z) w))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinMark_has_real_derivative
#print axioms TwoAxisHelicoid.Paper.spinMark_arbitrary_charts
