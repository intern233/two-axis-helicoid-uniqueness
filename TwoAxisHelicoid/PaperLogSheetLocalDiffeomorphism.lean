import TwoAxisHelicoid.LogarithmicGraphRegularity
import TwoAxisHelicoid.SmoothImmersionLeftInverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex
open scoped Topology ContDiff

/-- The log-plane to physical-chart transition of an actual regular
sheet is a local diffeomorphism: the smooth chart inverse is supplied
by the ambient immersion and the horizontal exponential has full rank. -/
theorem log_graph_change_maps_neighborhoods {Y : ℂ → Fin 3 → ℝ} {G : ℂ → ℂ} {u : ℂ → ℝ} {z : ℂ}
    (sy : ContDiffAt ℝ ∞ Y (G z)) (iy : Injective (fderiv ℝ Y (G z)))
    (cg : ContinuousAt G z) (su : ContDiffAt ℝ ∞ u z)
    (same : Y ∘ G =ᶠ[𝓝 z] logarithmicGraph u) :
    ContDiffAt ℝ ∞ G z ∧ map G (𝓝 z)=𝓝 (G z) := by
  have sg := contDiffAt_of_comp_immersion sy iy cg ((logarithmicGraph_contDiffAt su).congr_of_eventuallyEq same)
  let L := fderiv ℝ G z
  let D := fderiv ℝ Y (G z)
  have dg := sg.differentiableAt (by simp)
  have eq : D.comp L=fderiv ℝ (logarithmicGraph u) z :=
    (fderiv_comp z (sy.differentiableAt (by simp)) dg).symm.trans same.fderiv_eq
  have inj : Injective L := by
    intro p q h
    apply logarithmicGraph_immersion (su.differentiableAt (by simp))
    rw [←eq]
    exact congrArg D h
  let e := (LinearEquiv.ofInjectiveEndo L.toLinearMap inj).toContinuousLinearEquiv
  have d : HasFDerivAt G (e:ℂ →L[ℝ] ℂ) z := dg.hasFDerivAt
  let k := sg.toOpenPartialHomeomorph G d (by simp)
  have inside : z∈k.source := sg.mem_toOpenPartialHomeomorph_source d (by simp)
  exact ⟨sg,k.map_nhds_eq inside⟩

end TwoAxisHelicoid.Paper
