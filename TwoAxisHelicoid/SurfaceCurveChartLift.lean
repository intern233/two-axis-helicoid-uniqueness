import TwoAxisHelicoid.SmoothSurfaceOrbit
import TwoAxisHelicoid.ImmersedTangentProjection

namespace TwoAxisHelicoid
open Complex Set Filter Topology
open scoped Topology ContDiff

/-- Differentiability of the actual image curve on a regular embedded
surface implies differentiability in its surface chart. The chart
velocity maps to the given ambient velocity under the actual derivative.
No differentiability of the inverse embedding is assumed. -/
theorem embedded_surface_curve_chart_derivative {M : Type*} [TopologicalSpace M]
    {Y : M → Fin 3 → ℝ} (embedded : IsEmbedding Y)
    {e : OpenPartialHomeomorph M ℂ} (regular : RegularImmersionChart Y e)
    {γ : ℝ → M} {t : ℝ} {u : Fin 3 → ℝ}
    (inside : γ t ∈ e.source) (curve : HasDerivAt (Y ∘ γ) u t) :
    ∃ v : ℂ, HasDerivAt (e ∘ γ) v t ∧
      fderiv ℝ (Y ∘ e.symm) (e (γ t)) v = u := by
  let z := e (γ t)
  have cγ : ContinuousAt γ t := embedded.isInducing.continuousAt_iff.mpr curve.continuousAt
  have ce : ContinuousAt (e ∘ γ) t := (e.continuousAt inside).comp cγ
  have data := regular z (e.map_source inside)
  obtain ⟨τ, smooth, inverse⟩ := regular_smooth_surface_local_inverse
    (data.1.of_le (by norm_num)) data.2
  have point : (Y ∘ e.symm) z = Y (γ t) := congrArg Y (e.left_inv inside)
  have dτ : HasFDerivAt τ (fderiv ℝ τ (Y (γ t))) (Y (γ t)) :=
    ((point ▸ smooth).differentiableAt (by norm_num)).hasFDerivAt
  have inverseCurve : e ∘ γ =ᶠ[𝓝 t] τ ∘ (Y ∘ γ) := by
    filter_upwards [cγ.eventually (e.open_source.mem_nhds inside), ce.eventually inverse] with s hs hi
    change e (γ s) = τ (Y (γ s))
    simpa only [Function.comp_apply, e.left_inv hs] using hi.symm
  let v := fderiv ℝ τ (Y (γ t)) u
  have coordinate : HasDerivAt (e ∘ γ) v t :=
    (dτ.comp_hasDerivAt t curve).congr_of_eventuallyEq inverseCurve
  have position : Y ∘ γ =ᶠ[𝓝 t] (Y ∘ e.symm) ∘ (e ∘ γ) := by
    filter_upwards [cγ.eventually (e.open_source.mem_nhds inside)] with s hs
    exact (congrArg Y (e.left_inv hs)).symm
  have ambient := (data.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t coordinate
  exact ⟨v, coordinate, (ambient.congr_of_eventuallyEq position).unique curve⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.embedded_surface_curve_chart_derivative
