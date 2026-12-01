import TwoAxisHelicoid.ConformalMinimalGraphContact
import TwoAxisHelicoid.RegularMinimalIsothermal

/-!
# Local strong maximum principles for a minimal chart (CM II Lemma 1.10, Radó step)

For an arbitrary (not necessarily conformal) regular minimal chart `X : ℂ → ℝ³` the comparison
arguments of CM II Lemma 1.10 need two local rigidity statements at an interior point `z₀`:

* `lemma110_rado_graph_contact`: if `X` touches an analytic minimal Cartesian graph `g` at `z₀`
  from one side, then `X` lies on the graph near `z₀`;
* `lemma110_rado_linear_contact`: if a linear function `ℓ ∘ X` has a local maximum at `z₀`, then it
  is constant near `z₀`.

Both are transported from the conformal case through local conformal harmonic parameters
(`lemma110_rado_conformal_chart`, from `regular_minimal_chart_actual_complex_data`), where the
first is `harmonic_immersion_one_sided_minimal_graph` and the second is
`planar_drift_one_sided_contact` with zero drift.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Topology InnerProductSpace Laplacian
open scoped Topology ContDiff

/-- Local conformal harmonic parameters of a regular minimal chart. -/
theorem lemma110_rado_conformal_chart {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ}
    (smooth : ContDiffAt ℝ 2 X z₀) (immersion : Function.Injective (fderiv ℝ X z₀))
    (minimal : ∀ᶠ z in 𝓝 z₀, coordinateMeanCurvature X z = 0) :
    ∃ k : OpenPartialHomeomorph ℂ ℂ, z₀ ∈ k.source ∧
      (∀ᶠ w in 𝓝 (k z₀), HarmonicAt (X ∘ k.symm) w ∧
        (∀ j, HarmonicAt (fun v => (X ∘ k.symm) v j) w) ∧
        ConformalCoordinateDerivatives (X ∘ k.symm) w) ∧
      Function.Injective (fderiv ℝ (X ∘ k.symm) (k z₀)) := by
  obtain ⟨k, hz, -, -, factor, harmonic, -⟩ :=
    regular_minimal_chart_actual_complex_data smooth immersion minimal
  refine ⟨k, hz, ?_, ?_⟩
  · filter_upwards [harmonic.eventually, factor] with w hw hf
    obtain ⟨c, hc, hg⟩ := hf
    obtain ⟨ha, hb, -⟩ := conformal_immersion_of_metric_factor _ hc hg
    exact ⟨hw, fun j => hw.comp_CLM (ContinuousLinearMap.proj j),
      (conformalCoordinateDerivatives_iff_dot (hw.1.differentiableAt two_ne_zero)).mpr ⟨ha, hb⟩⟩
  · obtain ⟨c, hc, hg⟩ := factor.self_of_nhds
    exact (conformal_immersion_of_metric_factor _ hc hg).2.2

/-- **One-sided contact with a minimal graph.** A regular minimal chart touching an analytic
minimal Cartesian graph from one side at `z₀` lies on the graph near `z₀`. -/
theorem lemma110_rado_graph_contact {X : ℂ → Fin 3 → ℝ} {g : ℂ → ℝ} {z₀ : ℂ}
    (smooth : ContDiffAt ℝ 2 X z₀) (immersion : Function.Injective (fderiv ℝ X z₀))
    (minimal : ∀ᶠ z in 𝓝 z₀, coordinateMeanCurvature X z = 0)
    (analytic : AnalyticAt ℝ g (spatialGraphProjection 0 1 (X z₀)))
    (equation : ∀ᶠ w in 𝓝 (spatialGraphProjection 0 1 (X z₀)),
      cartesianMinimalGraphOperator g w = 0)
    (touch : immersionGraphDifference X g z₀ = 0)
    (side : (∀ᶠ z in 𝓝 z₀, 0 ≤ immersionGraphDifference X g z) ∨
      (∀ᶠ z in 𝓝 z₀, immersionGraphDifference X g z ≤ 0)) :
    ∀ᶠ z in 𝓝 z₀, immersionGraphDifference X g z = 0 := by
  obtain ⟨k, hz, conformal, injective⟩ := lemma110_rado_conformal_chart smooth immersion minimal
  have back : k.symm (k z₀) = z₀ := k.left_inv hz
  have value : (X ∘ k.symm) (k z₀) = X z₀ := by simp only [Function.comp_apply, back]
  have tendsto : Tendsto k.symm (𝓝 (k z₀)) (𝓝 z₀) := by
    have := k.continuousAt_symm (k.map_source hz)
    rw [ContinuousAt, back] at this
    exact this
  have difference (w : ℂ) : immersionGraphDifference (X ∘ k.symm) g w =
      immersionGraphDifference X g (k.symm w) := rfl
  have contact := harmonic_immersion_one_sided_minimal_graph
    (conformal.mono fun w hw => hw.2) injective (by rw [value]; exact analytic)
    (by rw [value]; exact equation) (by rw [difference, back]; exact touch) (by
      rcases side with h | h
      · exact Or.inl ((tendsto.eventually h).mono fun w hw => by rw [difference]; exact hw)
      · exact Or.inr ((tendsto.eventually h).mono fun w hw => by rw [difference]; exact hw))
  filter_upwards [k.open_source.mem_nhds hz, (k.continuousAt hz).eventually contact]
    with z hz' hc
  simp only [Function.comp_apply, k.left_inv hz'] at hc
  unfold immersionGraphDifference
  rw [hc, sub_self]

/-- **Local strong maximum principle for linear functions.** If a linear function of a regular
minimal chart has a local maximum at `z₀`, it is constant near `z₀`. -/
theorem lemma110_rado_linear_contact {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ}
    (smooth : ContDiffAt ℝ 2 X z₀) (immersion : Function.Injective (fderiv ℝ X z₀))
    (minimal : ∀ᶠ z in 𝓝 z₀, coordinateMeanCurvature X z = 0)
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (maximum : ∀ᶠ z in 𝓝 z₀, ℓ (X z) ≤ ℓ (X z₀)) :
    ∀ᶠ z in 𝓝 z₀, ℓ (X z) = ℓ (X z₀) := by
  obtain ⟨k, hz, conformal, -⟩ := lemma110_rado_conformal_chart smooth immersion minimal
  have back : k.symm (k z₀) = z₀ := k.left_inv hz
  have tendsto : Tendsto k.symm (𝓝 (k z₀)) (𝓝 z₀) := by
    have := k.continuousAt_symm (k.map_source hz)
    rw [ContinuousAt, back] at this
    exact this
  let f : ℂ → ℝ := fun w => ℓ ((X ∘ k.symm) w) - ℓ (X z₀)
  have harmonic : HarmonicAt f (k z₀) :=
    (conformal.self_of_nhds.1.comp_CLM ℓ).sub (harmonicAt_const (ℓ (X z₀)))
  have analytic : AnalyticAt ℝ f (k z₀) := _root_.HarmonicAt.analyticAt harmonic
  have zero : f (k z₀) = 0 := by
    simp only [f, Function.comp_apply, back, sub_self]
  have side : ∀ᶠ w in 𝓝 (k z₀), f w ≤ 0 :=
    (tendsto.eventually maximum).mono fun w hw => by
      simp only [f, Function.comp_apply]
      exact sub_nonpos.mpr hw
  have equation : ∀ᶠ w in 𝓝 (k z₀),
      (Δ f) w = (fun _ => (0:ℝ)) w * planePartial 1 f w +
        (fun _ => (0:ℝ)) w * planePartial I f w :=
    harmonic.2.mono fun w hw => by
      rw [hw]
      simp
  have flat := planar_drift_one_sided_contact analytic continuousAt_const continuousAt_const zero
    (Or.inr side) equation
  filter_upwards [k.open_source.mem_nhds hz, (k.continuousAt hz).eventually flat] with z hz' hc
  simp only [f, Function.comp_apply, k.left_inv hz'] at hc
  exact sub_eq_zero.mp hc

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.lemma110_rado_conformal_chart
#print axioms TwoAxisHelicoid.lemma110_rado_graph_contact
#print axioms TwoAxisHelicoid.lemma110_rado_linear_contact
