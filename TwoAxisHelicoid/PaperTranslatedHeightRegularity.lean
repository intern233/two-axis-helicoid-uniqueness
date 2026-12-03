import TwoAxisHelicoid.LogarithmicGraphRegularity
import TwoAxisHelicoid.ConformalPlaneDistortion

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Topology Complex
open scoped Topology ContDiff

/-- Translating the origin of logarithmic radius preserves real
operator distortion, smoothness, and the local open mapping property. -/
theorem translated_height_regularity {W:ℂ→ℂ} (s z : ℂ) (sm : ContDiffAt ℝ ∞ W (z+s))
    (dist : ‖fderiv ℝ W (z+s)‖^2≤4*|(fderiv ℝ W (z+s)).det|)
    (op : 𝓝 (W (z+s))≤map W (𝓝 (z+s))) :
    let F := fun w:ℂ => W (w+s)
    ContDiffAt ℝ ∞ F z ∧ ‖fderiv ℝ F z‖^2≤4*|(fderiv ℝ F z).det| ∧ 𝓝 (F z)≤map F (𝓝 z) := by
  intro F
  let T := fun w:ℂ => w+s
  have ds : HasFDerivAt T (ContinuousLinearMap.id ℝ ℂ) z := (hasFDerivAt_id z).add_const s
  have cs : ContDiffAt ℝ ∞ T z := contDiffAt_id.add contDiffAt_const
  have df := (sm.differentiableAt (by simp)).hasFDerivAt.comp z ds
  have same : fderiv ℝ F z=fderiv ℝ W (z+s) := by
    change fderiv ℝ (W ∘ T) z=_
    simpa only [ContinuousLinearMap.comp_id] using df.fderiv
  have eq : map T (𝓝 z)=𝓝 (z+s) := (Homeomorph.addRight s).map_nhds_eq z
  refine ⟨sm.comp z cs,?_,?_⟩
  · rw [same]
    exact dist
  · change 𝓝 (W (z+s)) ≤ map (W ∘ T) (𝓝 z)
    rwa [←Filter.map_map,eq]

end TwoAxisHelicoid.Paper
