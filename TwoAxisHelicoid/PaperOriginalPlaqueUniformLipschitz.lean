import TwoAxisHelicoid.PaperSingleSheetShortOriginalPaths
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Function Filter Topology InnerProductSpace
open scoped Topology ContDiff NNReal

/-- On a fixed compact subdisk of an actual regular limit plaque, all
original physical charts have a common Lipschitz constant eventually
on the original ultrafilter. -/
theorem ActualRegularLimitPatch.original_uniform_physical_lipschitz
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{L:Set E3}{x:E3}(Q:ActualRegularLimitPatch s a l L x)
    {d:ℝ}(dr:d<1/4096):∃K:ℝ≥0,∀ᶠ j in (l:Filter ℕ),
      LipschitzOnWith K (fun z=>a j • coordinateToEuclidean (s.position (Q.parameter j z))) (closedBall (0:ℂ) d):=by
  let U:=closedBall (0:ℂ) d
  have sub:U⊆ball 0 (1/4096):=closedBall_subset_ball dr
  have smooth:ContinuousOn (fderiv ℝ Q.position) U:=fun z hz=>
    (((Q.analytic z (sub hz)).contDiffAt : ContDiffAt ℝ ∞ Q.position z).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨B,bd⟩:=(isCompact_closedBall (0:ℂ) d).exists_bound_of_continuousOn smooth
  let K:ℝ≥0:=⟨|B|+1,by positivity⟩
  have ek:(K:ℝ)=|B|+1:=rfl
  have unif:=(tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall (0:ℂ) d)).mp
    (Q.derivatives.mono sub)
  refine ⟨‖coordinateToEuclidean‖₊*K,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp unif 1 zero_lt_one] with j close
  let F(z:ℂ):=a j • s.position (Q.parameter j z)
  have lip:LipschitzOnWith K F U:=by
    apply (convex_closedBall (0:ℂ) d).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜:=ℝ) (fun z hz=>Q.differentiable _ _ (sub hz))
    intro z hz
    change ‖fderiv ℝ F z‖≤(K:ℝ)
    have near:=close z hz
    have tri:=norm_le_norm_add_norm_sub (fderiv ℝ Q.position z) (fderiv ℝ F z)
    rw [ek]
    rw [dist_eq_norm] at near
    change ‖fderiv ℝ Q.position z-fderiv ℝ F z‖<1 at near
    linarith [bd z hz,le_abs_self B]
  have total:=coordinateToEuclidean.lipschitzWith.comp_lipschitzOnWith lip
  simpa only [F,Function.comp_def,map_smul] using total
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.ActualRegularLimitPatch.original_uniform_physical_lipschitz
