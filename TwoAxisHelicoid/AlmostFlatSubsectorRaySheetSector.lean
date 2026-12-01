import TwoAxisHelicoid.AlmostFlatSubsectorRaySheetGraph

/-!
# The ray-sheet lemma A8 in the format of `AlmostFlatSectorStatement`

This module specializes `almost_flat_ray_sheet_multigraph` to the annulus
`Ω₁ r₁ / 2 < r < 2 ω₀ Ω₁ r₁` of CM I Cor II.1.23, step T9.

Choices (blueprint §1.6.3 and A9):
* the base level is `t₀ ≤ Ω₁ r₁ / 16`;
* the base curve lies in the disk of radius `c = Ω₁ r₁ / 8`, so the inner radius
  `4c = Ω₁ r₁ / 2` is exactly CM's;
* the top level `t₁ ≤ Ω₁² ω₀ r₁` satisfies `2 ω₀ Ω₁ r₁ ≤ (t₁ - t₀)(1 - η) - Ω₁ r₁ / 8`.
  For instance `t₁ = 3 ω₀ Ω₁ r₁` works when `ω₀ > 8`, `Ω₁ ≥ 3` and `η ≤ 1/10`.

The conclusion is exactly the existential conclusion of `AlmostFlatSectorStatement`
(with the given orthogonal map `T`): an `N`-valued `AlmostFlatMultigraph` whose
parameter points lie in the strip and satisfy `t ≤ 2 r + Ω₁ r₁ / 4`.
* `almost_flat_ray_sheet_sector_graph` takes a smooth minimal map on an open `W`;
* `almost_flat_ray_sheet_fermi_graph` takes an `AlmostFlatFermiSurface`, as in the
  core statement.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Topology Matrix
open scoped ContDiff Topology

/-- **CM I Cor II.1.23, step T9, on the annulus `(Ω₁ r₁ / 2, 2 ω₀ Ω₁ r₁)`.** -/
theorem almost_flat_ray_sheet_sector_graph {X : ℂ → Fin 3 → ℝ} {W : Set ℂ}
    {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {β : ℝ → ℝ}
    {ω₀ Ω₁ r₁ L t₀ t₁ s₀ s₁ η μ ε : ℝ} {N : ℕ}
    (orthogonal : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b) (openW : IsOpen W)
    (closed : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc s₀ s₁, polarParameterCLM (t, s) ∈ W)
    (smoothX : ContDiffOn ℝ ∞ X W) (minimal : ∀ z ∈ W, coordinateMeanCurvature X z = 0)
    (orientation : ∀ z ∈ almostFlatBox t₀ t₁ s₀ s₁,
      0 < (T (fderiv ℝ X z 1) ⨯₃ T (fderiv ℝ X z I)) 2)
    (continuousβ : ContinuousOn β (Icc s₀ s₁))
    (ray : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc s₀ s₁,
      ‖spatialGraphProjection 0 1 (T (fderiv ℝ X (polarParameterCLM (t, s)) 1)) -
        Complex.exp ((β s : ℂ) * I)‖ ≤ η)
    (base : ∀ s ∈ Icc s₀ s₁,
      ‖spatialGraphProjection 0 1 (T (X (polarParameterCLM (t₀, s))))‖ ≤ Ω₁ * r₁ / 8)
    (small : η ≤ 1 / 10) (ordered : s₀ < s₁)
    (tilt : ∀ z ∈ almostFlatBox t₀ t₁ s₀ s₁, ChartTilt (fun z => T (X z)) verticalUnit μ z)
    (slope : μ ^ 2 * (1 + ε ^ 2) ≤ ε ^ 2)
    (curvature : ∀ z ∈ almostFlatBox t₀ t₁ s₀ s₁,
      Real.sqrt 2 * chartCurvatureScale X z * ‖spatialGraphProjection 0 1 (T (X z))‖ ≤ ε)
    (turning : β s₀ + 2 * Real.pi * N + 2 ≤ β s₁) (scale : 0 < Ω₁ * r₁)
    (start : 0 ≤ t₀) (startSmall : t₀ ≤ Ω₁ * r₁ / 16) (stop : t₁ ≤ Ω₁ ^ 2 * ω₀ * r₁)
    (lateral₀ : 0 ≤ s₀) (lateral₁ : s₁ ≤ L)
    (outer : 2 * ω₀ * Ω₁ * r₁ ≤ (t₁ - t₀) * (1 - η) - Ω₁ * r₁ / 8)
    (wide : Ω₁ * r₁ / 2 < 2 * ω₀ * Ω₁ * r₁) :
    ∃ (Ψ : ℂ → ℂ) (u : ℂ → ℝ) (α : ℝ),
      AlmostFlatMultigraph X (chartCurvatureScale X) T Ψ u (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁)
        α N ε ∧
      ∀ w ∈ almostFlatLogRegion (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α N,
        Ψ w ∈ almostFlatStrip L (Ω₁ ^ 2 * ω₀ * r₁) ∧
          (Ψ w).re ≤ 2 * Real.exp w.re + Ω₁ * r₁ / 4 := by
  have data := almost_flat_ray_sheet_surface_data openW closed smoothX orientation continuousβ
    ray base small ordered
  obtain ⟨Ψ, graph, -, located⟩ := almost_flat_ray_sheet_multigraph orthogonal smoothX minimal data
    tilt slope curvature turning (by linarith) (by linarith) outer wide
  refine ⟨Ψ, fun w => T (X (Ψ w)) 2, β s₀ + 1, graph, fun w hw => ?_⟩
  obtain ⟨hbox, hupper, -⟩ := located w hw
  refine ⟨almostFlatBox_subset_strip start stop lateral₀ lateral₁ hbox, ?_⟩
  have positive : 0 < 1 - η := by linarith
  rw [le_div_iff₀ positive] at hupper
  have hd : 0 ≤ (Ψ w).re - t₀ := by linarith [hbox.1]
  have product : ((Ψ w).re - t₀) * (9 / 10) ≤ ((Ψ w).re - t₀) * (1 - η) :=
    mul_le_mul_of_nonneg_left (by linarith) hd
  have hexp := Real.exp_pos w.re
  linarith

/-- **CM I Cor II.1.23, step T9, for a Fermi-parametrized sector.** The surface data
come from `AlmostFlatFermiSurface X J W L (Ω₁² ω₀ r₁)`, as in the hypotheses of
`AlmostFlatSectorStatement`. -/
theorem almost_flat_ray_sheet_fermi_graph {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ}
    {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {β : ℝ → ℝ}
    {ω₀ Ω₁ r₁ L t₀ t₁ s₀ s₁ η μ ε : ℝ} {N : ℕ}
    (fermi : AlmostFlatFermiSurface X J W L (Ω₁ ^ 2 * ω₀ * r₁))
    (orthogonal : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b)
    (orientation : ∀ z ∈ almostFlatBox t₀ t₁ s₀ s₁,
      0 < (T (fderiv ℝ X z 1) ⨯₃ T (fderiv ℝ X z I)) 2)
    (continuousβ : ContinuousOn β (Icc s₀ s₁))
    (ray : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc s₀ s₁,
      ‖spatialGraphProjection 0 1 (T (fderiv ℝ X (polarParameterCLM (t, s)) 1)) -
        Complex.exp ((β s : ℂ) * I)‖ ≤ η)
    (base : ∀ s ∈ Icc s₀ s₁,
      ‖spatialGraphProjection 0 1 (T (X (polarParameterCLM (t₀, s))))‖ ≤ Ω₁ * r₁ / 8)
    (small : η ≤ 1 / 10) (ordered : s₀ < s₁)
    (tilt : ∀ z ∈ almostFlatBox t₀ t₁ s₀ s₁, ChartTilt (fun z => T (X z)) verticalUnit μ z)
    (slope : μ ^ 2 * (1 + ε ^ 2) ≤ ε ^ 2)
    (curvature : ∀ z ∈ almostFlatBox t₀ t₁ s₀ s₁,
      Real.sqrt 2 * chartCurvatureScale X z * ‖spatialGraphProjection 0 1 (T (X z))‖ ≤ ε)
    (turning : β s₀ + 2 * Real.pi * N + 2 ≤ β s₁) (scale : 0 < Ω₁ * r₁)
    (start : 0 ≤ t₀) (startSmall : t₀ ≤ Ω₁ * r₁ / 16) (stop : t₁ ≤ Ω₁ ^ 2 * ω₀ * r₁)
    (lateral₀ : 0 ≤ s₀) (lateral₁ : s₁ ≤ L)
    (outer : 2 * ω₀ * Ω₁ * r₁ ≤ (t₁ - t₀) * (1 - η) - Ω₁ * r₁ / 8)
    (wide : Ω₁ * r₁ / 2 < 2 * ω₀ * Ω₁ * r₁) :
    ∃ (Ψ : ℂ → ℂ) (u : ℂ → ℝ) (α : ℝ),
      AlmostFlatMultigraph X (chartCurvatureScale X) T Ψ u (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁)
        α N ε ∧
      ∀ w ∈ almostFlatLogRegion (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α N,
        Ψ w ∈ almostFlatStrip L (Ω₁ ^ 2 * ω₀ * r₁) ∧
          (Ψ w).re ≤ 2 * Real.exp w.re + Ω₁ * r₁ / 4 := by
  have closed : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc s₀ s₁, polarParameterCLM (t, s) ∈ W := by
    intro t ht s hs
    exact fermi.closed (polarParameterCLM_mem_closedStrip ⟨start.trans ht.1, ht.2.trans stop⟩
      ⟨lateral₀.trans hs.1, hs.2.trans lateral₁⟩)
  exact almost_flat_ray_sheet_sector_graph orthogonal fermi.openW closed fermi.smoothX
    fermi.minimal orientation continuousβ ray base small ordered tilt slope curvature turning
    scale start startSmall stop lateral₀ lateral₁ outer wide

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_ray_sheet_sector_graph
#print axioms TwoAxisHelicoid.almost_flat_ray_sheet_fermi_graph
