import TwoAxisHelicoid.PaperCompactCoreTiltDomain

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Function Set Matrix Topology Metric Filter
open scoped Topology ContDiff Manifold

/-- At a zero of the global defining function the cutoff is strictly
positive, and the corresponding logarithmic level is the parameter itself. -/
theorem physical_tilt_zero_log_level {M:Type*} {Y:M→Fin 3→ℝ} {χ:M→ℝ} {v:(Fin 3→ℝ)×ℝ} {q:M}
    (zero:physicalTiltDefining Y χ v q=0):
    0<χ q ∧ Real.log (χ q)+v.1 ⬝ᵥ Y q=v.2 := by
  have eq:χ q*Real.exp (v.1 ⬝ᵥ Y q)=Real.exp v.2:=sub_eq_zero.mp zero
  have pos:0<χ q:=pos_of_mul_pos_left (eq ▸ Real.exp_pos _) (Real.exp_pos _).le
  refine ⟨pos,Real.exp_injective ?_⟩
  rwa [Real.exp_add,Real.exp_log pos]

/-- Each nonzero differential of the logarithmically tilted function in
a chart gives a nonzero differential of the global smooth defining function. -/
theorem physical_tilt_nondegenerate_in_chart {Y:ℂ→Fin 3→ℝ} {χ:ℂ→ℝ} {z:ℂ} (v:(Fin 3→ℝ)×ℝ)
    (sy:DifferentiableAt ℝ Y z) (sc:DifferentiableAt ℝ χ z) (pos:0<χ z)
    (nz:∃ e:ℂ,planePartial e (fun w=>Real.log (χ w)) z+v.1 ⬝ᵥ planePartial e Y z≠0):
    fderiv ℝ (physicalTiltDefining Y χ v) z≠0 := by
  let L:=spatialDotBilinear v.1
  let h:=fun w=>Real.log (χ w)+L (Y w)
  have lp:DifferentiableAt ℝ (fun w=>Real.log (χ w)) z:=(Real.differentiableAt_log pos.ne').comp z sc
  have dy:HasFDerivAt (fun w=>L (Y w)) (L.comp (fderiv ℝ Y z)) z:=L.hasFDerivAt.comp z sy.hasFDerivAt
  let D:=fderiv ℝ (fun w=>Real.log (χ w)) z + L.comp (fderiv ℝ Y z)
  have dh:HasFDerivAt h D z:=lp.hasFDerivAt.add dy
  have sm:HasFDerivAt (fun w=>Real.exp (h w)-Real.exp v.2) (Real.exp (h z) • D) z:=
    ((Real.hasDerivAt_exp _).comp_hasFDerivAt z dh).sub_const _
  have same:(fun w=>Real.exp (h w)-Real.exp v.2)=ᶠ[𝓝 z] physicalTiltDefining Y χ v:=by
    filter_upwards [sc.continuousAt.eventually (Ioi_mem_nhds pos)] with w hw
    simp only [h,Real.exp_add,Real.exp_log hw,physicalTiltDefining,L]
    rfl
  have eq:=sm.congr_of_eventuallyEq same.symm
  intro van
  obtain ⟨e,ne⟩:=nz
  have zer:=congrArg (fun T:ℂ→L[ℝ]ℝ=>T e) (eq.fderiv.symm.trans van)
  change Real.exp (h z)*(planePartial e (fun w=>Real.log (χ w)) z+v.1 ⬝ᵥ planePartial e Y z)=0 at zer
  exact ne ((mul_eq_zero.mp zer).resolve_left (Real.exp_pos _).ne')

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_tilt_nondegenerate_in_chart
