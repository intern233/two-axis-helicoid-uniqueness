/- Local adaptation, 2026-11-27: copied under Apache-2.0 from
qinz1yang/differential-geometry at 13c41a632efb8fbf93101c8a20f2a9214ab33240.
Import paths are relocated and autoImplicit=false is made explicit,
matching the upstream lakefile; mathematical namespaces and theorem
statements are retained. See SOURCE_MAP.json and
MODIFICATIONS.md at TwoAxisHelicoid/Vendor/Plateau. -/
import TwoAxisHelicoid.Vendor.Plateau.Topology.MetricSpace.DistanceConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory
open scoped Topology

theorem DenseRange.exists_ae_tendsto_of_ae_tendsto_dist
    {A I X : Type*} [MeasurableSpace A] [Countable I]
    [PseudoMetricSpace X] [ProperSpace X]
    {a : I → X} (ha : DenseRange a) (μ : Measure A) (u : ℕ → A → X)
    (hu : ∀ i, ∀ᵐ z ∂μ, ∃ r : ℝ,
      Tendsto (fun n => dist (u n z) (a i)) atTop (𝓝 r)) :
    ∃ v : A → X, ∀ᵐ z ∂μ, Tendsto (fun n => u n z) atTop (𝓝 (v z)) := by
  classical
  let P : A → Prop := fun z => ∃ x : X,
    Tendsto (fun n => u n z) atTop (𝓝 x)
  have hP : ∀ᵐ z ∂μ, P z := by
    filter_upwards [ae_all_iff.mpr hu] with z hz
    exact ha.exists_tendsto_of_tendsto_dist hz
  let v : A → X := fun z => if h : P z then h.choose else u 0 z
  refine ⟨v, ?_⟩
  filter_upwards [hP] with z hz
  simpa only [v, dite_eq_left hz] using hz.choose_spec

theorem DenseRange.exists_aemeasurable_ae_tendsto_of_ae_tendsto_dist
    {A I X : Type*} [MeasurableSpace A] [Countable I]
    [PseudoMetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {a : I → X} (ha : DenseRange a) (μ : Measure A) (u : ℕ → A → X)
    (hum : ∀ n, AEMeasurable (u n) μ)
    (hu : ∀ i, ∀ᵐ z ∂μ, ∃ r : ℝ,
      Tendsto (fun n => dist (u n z) (a i)) atTop (𝓝 r)) :
    ∃ v : A → X, AEMeasurable v μ ∧
      ∀ᵐ z ∂μ, Tendsto (fun n => u n z) atTop (𝓝 (v z)) := by
  obtain ⟨v, hv⟩ := ha.exists_ae_tendsto_of_ae_tendsto_dist μ u hu
  exact ⟨v, aemeasurable_of_tendsto_metrizable_ae' hum hv, hv⟩

end

end
