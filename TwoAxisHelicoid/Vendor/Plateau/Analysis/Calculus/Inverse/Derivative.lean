/- Local adaptation, 2026-11-27: copied under Apache-2.0 from
qinz1yang/differential-geometry at 13c41a632efb8fbf93101c8a20f2a9214ab33240.
Import paths are relocated and autoImplicit=false is made explicit,
matching the upstream lakefile; mathematical namespaces and theorem
statements are retained. See SOURCE_MAP.json and
MODIFICATIONS.md at TwoAxisHelicoid/Vendor/Plateau. -/
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Calculus.Inverse.LocalInverse

set_option autoImplicit false

section

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace OpenPartialHomeomorph

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem fderiv_comp_symm_eq_id
    (e : OpenPartialHomeomorph E F) {z : F} (hz : z ∈ e.target)
    (he : DifferentiableAt ℝ e (e.symm z)) (hi : DifferentiableAt ℝ e.symm z) :
    (fderiv ℝ e (e.symm z)).comp (fderiv ℝ e.symm z) = ContinuousLinearMap.id ℝ F := by
  have hh := (he.hasFDerivAt.comp z hi.hasFDerivAt).fderiv
  have heq : (fun w => e (e.symm w)) =ᶠ[𝓝 z] id := e.eventually_right_inverse hz
  have hd := heq.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (fun w => e (e.symm w)) z = _ at hh
  rw [hh] at hd
  exact hd.trans fderiv_id

theorem fderiv_ne_zero_of_differentiable_symm [Nontrivial F]
    (e : OpenPartialHomeomorph E F) {z : F} (hz : z ∈ e.target)
    (he : DifferentiableAt ℝ e (e.symm z)) (hi : DifferentiableAt ℝ e.symm z) :
    fderiv ℝ e (e.symm z) ≠ 0 := by
  intro hzero
  have hh := e.fderiv_comp_symm_eq_id hz he hi
  rw [hzero, ContinuousLinearMap.zero_comp] at hh
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  have hc := congrArg (fun L : F →L[ℝ] F => L v) hh
  exact hv hc.symm

end OpenPartialHomeomorph

end

end
