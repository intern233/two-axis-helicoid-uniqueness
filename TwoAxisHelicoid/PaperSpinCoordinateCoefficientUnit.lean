import TwoAxisHelicoid.PaperSpinCoordinateUnitFrame
import TwoAxisHelicoid.PaperSpinMarkedTangentFrames

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Complex Bundle Topology
open scoped Topology ContDiff Manifold

variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

theorem spin_chart_inverse_unit {d:OpenPartialHomeomorph Y ℂ} (hd:d∈IsManifold.maximalAtlas 𝓘(ℂ) ω Y)
    {z:ℂ} (hz:z∈d.target) :
    mfderiv 𝓘(ℂ) 𝓘(ℂ) d (d.symm z) (mfderiv 𝓘(ℂ) 𝓘(ℂ) d.symm z (1:ℂ))=(1:ℂ) := by
  have chain:=mfderiv_comp_apply z ((contMDiffAt_of_mem_maximalAtlas hd (d.map_target hz)).mdifferentiableAt (by simp))
    ((contMDiffAt_symm_of_mem_maximalAtlas hd hz).mdifferentiableAt (by simp)) (1:ℂ)
  have germ:(d ∘ d.symm : ℂ→ℂ)=ᶠ[𝓝 z] id:=by filter_upwards [d.open_target.mem_nhds hz] with w hw using d.right_inv hw
  rw [←chain,mfderiv_eq_fderiv,germ.fderiv_eq (𝕜:=ℂ),fderiv_id]
  rfl

theorem spin_chart_unit_iff_covector {d:OpenPartialHomeomorph Y ℂ} (hd:d∈IsManifold.maximalAtlas 𝓘(ℂ) ω Y)
    {z:ℂ} (hz:z∈d.target) (η:ℂ→L[ℂ]ℂ) :
    η (mfderiv 𝓘(ℂ) 𝓘(ℂ) d.symm z (1:ℂ))=1 ↔
    η=(show ℂ→L[ℂ]ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) d (d.symm z)) := by
  let v:ℂ:=mfderiv 𝓘(ℂ) 𝓘(ℂ) d.symm z (1:ℂ)
  let D:ℂ→L[ℂ]ℂ:=mfderiv 𝓘(ℂ) 𝓘(ℂ) d (d.symm z)
  have u:D v=1:=spin_chart_inverse_unit hd hz
  constructor
  · intro h
    change η v=1 at h
    have nv:v≠0:=by intro eq; simp [eq] at h
    have eq:η 1=D 1:=mul_right_cancel₀ nv ((spinMark_line_scalar η v).symm.trans (h.trans (u.symm.trans (spinMark_line_scalar D v))))
    apply ContinuousLinearMap.ext
    intro w
    exact (spinMark_line_scalar η w).trans ((congrArg (·*w) eq).trans (spinMark_line_scalar D w).symm)
  · rintro rfl;exact u

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_chart_unit_iff_covector
