import TwoAxisHelicoid.GaussPolarImmersion
import TwoAxisHelicoid.MinimalGraphCurvatureEstimate
import TwoAxisHelicoid.LocalMinimalCurvatureTransport
import TwoAxisHelicoid.GraphPhysicalGeometry
import TwoAxisHelicoid.RegularGraphCoordinates

/-!
# Phase C of CM II Lemma 1.10: Heinz on the Radó graph

If near `z₀` a Gauss polar immersion `F` is the Cartesian graph of `v` over its horizontal
projection `q = Π₁₂ ∘ F`, and `v` is a smooth minimal graph on the disk of radius `ρ` about
`q z₀`, then the curvature scale satisfies `κ z₀ ≤ 3072 / ρ`
(`lemma110_rado_graph_curvature`). The curvature scale of `F` is that of the graph
(`chart_normal_derivative_length_of_change`, `local_minimal_normal_derivative_length`), which is
bounded by the Heinz-type estimate `minimal_graph_disk_curvature_bound`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Metric Topology Complex Filter
open scoped Topology ContDiff

/-- **Heinz estimate on the Radó graph.** -/
theorem lemma110_rado_graph_curvature {F : ℂ → Fin 3 → ℝ} {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    {κ : ℂ → ℝ} {R : ℝ} (h : GaussPolarImmersion F b κ R) {v : ℂ → ℝ} {z₀ : ℂ}
    (hz₀ : z₀ ∈ ball (0:ℂ) R)
    (graph : ∀ᶠ z in 𝓝 z₀, F z = euclideanGraph v (spatialGraphProjection 0 1 (F z)))
    {ρ : ℝ} (hρ : 0 < ρ)
    (disk : ∀ w ∈ ball (spatialGraphProjection 0 1 (F z₀)) ρ,
      ContDiffAt ℝ ∞ v w ∧ MinimalGraphEquation v w) :
    κ z₀ ≤ 3072 / ρ := by
  have heinz : chartCurvatureScale (euclideanGraph v) (spatialGraphProjection 0 1 (F z₀)) ≤
      3072 / ρ :=
    minimal_graph_disk_curvature_bound hρ (fun w hw => (disk w hw).1) (fun w hw => (disk w hw).2)
  have ry : ∀ w ∈ ball (spatialGraphProjection 0 1 (F z₀)) ρ,
      ContDiffAt ℝ ∞ (euclideanGraph v) w ∧ Function.Injective (fderiv ℝ (euclideanGraph v) w) :=
    fun w hw => ⟨euclideanGraph_contDiffAt (disk w hw).1,
      euclideanGraph_immersion ((disk w hw).1.differentiableAt (by simp))⟩
  have center : spatialGraphProjection 0 1 (F z₀) ∈ ball (spatialGraphProjection 0 1 (F z₀)) ρ :=
    mem_ball_self hρ
  have my : coordinateMeanCurvature (euclideanGraph v) (spatialGraphProjection 0 1 (F z₀)) = 0 :=
    (euclideanGraph_zero_mean_curvature_iff ((disk _ center).1.of_le (by norm_num))).mpr
      (disk _ center).2
  have lengthG := local_minimal_normal_derivative_length isOpen_ball ry center my
  have germ : F =ᶠ[𝓝 z₀] euclideanGraph v ∘ fun z => spatialGraphProjection 0 1 (F z) := graph
  have sk : ContDiffAt ℝ 2 (fun z => spatialGraphProjection 0 1 (F z)) z₀ :=
    (spatialGraphProjection 0 1).contDiff.contDiffAt.comp z₀
      ((h.smooth z₀ hz₀).of_le (by norm_num))
  have rx : ∀ᶠ w in 𝓝 z₀, ContDiffAt ℝ 2 F w ∧ Function.Injective (fderiv ℝ F w) := by
    filter_upwards [isOpen_ball.mem_nhds hz₀] with w hw
    exact ⟨(h.smooth w hw).of_le (by norm_num), h.immersion w hw⟩
  have ry' : ∀ᶠ w in 𝓝 (spatialGraphProjection 0 1 (F z₀)),
      ContDiffAt ℝ 2 (euclideanGraph v) w ∧ Function.Injective (fderiv ℝ (euclideanGraph v) w) := by
    filter_upwards [isOpen_ball.mem_nhds center] with w hw
    exact ⟨(ry w hw).1.of_le (by norm_num), (ry w hw).2⟩
  have change := chart_normal_derivative_length_of_change germ sk rx ry' 1
  have hGd : DifferentiableAt ℝ (euclideanGraph v) (spatialGraphProjection 0 1 (F z₀)) :=
    (ry _ center).1.differentiableAt (by simp)
  have hqd : DifferentiableAt ℝ (fun z => spatialGraphProjection 0 1 (F z)) z₀ :=
    sk.differentiableAt two_ne_zero
  have tangent : fderiv ℝ F z₀ 1 = fderiv ℝ (euclideanGraph v) (spatialGraphProjection 0 1 (F z₀))
      (fderiv ℝ (fun z => spatialGraphProjection 0 1 (F z)) z₀ 1) := by
    have hd := (hGd.hasFDerivAt.comp z₀ hqd.hasFDerivAt).congr_of_eventuallyEq germ
    rw [hd.fderiv]
    rfl
  have curvature := h.curvature z₀ hz₀ 1
  rw [change, lengthG, ← tangent] at curvature
  have nonzero : ‖coordinateToEuclidean (fderiv ℝ F z₀ 1)‖ ≠ 0 := by
    intro zero
    have h0 : coordinateToEuclidean (fderiv ℝ F z₀ 1) = 0 := norm_eq_zero.mp zero
    have h1 : fderiv ℝ F z₀ 1 = 0 := by
      have := congrArg surfaceCartesianEquiv h0
      rwa [surfaceCartesian_toEuclidean, map_zero] at this
    exact one_ne_zero (h.immersion z₀ hz₀ (h1.trans (map_zero _).symm))
  have equal : κ z₀ = chartCurvatureScale (euclideanGraph v) (spatialGraphProjection 0 1 (F z₀)) :=
    (mul_right_cancel₀ nonzero curvature).symm
  rw [equal]
  exact heinz

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.lemma110_rado_graph_curvature
