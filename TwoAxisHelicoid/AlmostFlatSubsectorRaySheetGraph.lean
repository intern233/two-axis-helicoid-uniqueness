import TwoAxisHelicoid.AlmostFlatSubsectorRaySheet
import TwoAxisHelicoid.AlmostFlatSubsectorSublinear
import TwoAxisHelicoid.TubeChartTilt
import TwoAxisHelicoid.LogarithmicGraphRegularity
import TwoAxisHelicoid.OrthogonalMeanCurvature

/-!
# The ray-sheet lemma A8 on a surface: the `N`-valued graph `Σ_d`

This module applies the planar ray-sheet lemma `almost_flat_ray_sheet_graph` to the
horizontal projection `F = Π ∘ T ∘ X` of a smooth minimal parameter surface
`X : ℂ → ℝ³` after an orthogonal map `T`. The result is an `AlmostFlatMultigraph`
in the `logarithmicGraph` format of `TwoAxisHelicoid/AlmostFlatSubsectorStrip.lean`, with
height `u w = (T (X (Ψ w)))₃`.

Hypotheses on the box `[t₀, t₁] × [s₀, s₁]` (CM I Cor II.1.23, (II.1.29)–(II.1.31)):
* `almost_flat_ray_sheet_surface_data` builds the planar data from surface-level
  inputs: the rays' projected directions, the base curve, and the orientation
  `(T X_t × T X_s)₃ > 0`.
* `tilt`: every tangent vector of `T ∘ X` has vertical part at most `μ` times its
  length. This is the repo's `ChartTilt` from `TwoAxisHelicoid/TubeChartTilt.lean`, read in the
  trivial chart of `ℂ`. A unit normal within `μ` of `e₃` gives it.
* `μ² (1 + ε²) ≤ ε²`, which turns the tilt into the slope bound `|∇U| ≤ ε`
  (`almost_flat_ray_sheet_gradient`).
* the curvature bound `√2 κ ‖F‖ ≤ ε`, with `κ = chartCurvatureScale X`.

Minimality of the graph follows from `minimal_surface_reparametrization` and
`coordinate_minimal_orthogonal_affine`. With `ε ≤ 1/2`, `AlmostFlatMultigraph.sublinearSep`
turns the output into a `SublinearSepMinimalGraph`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Topology Matrix
open scoped ContDiff Topology RealInnerProductSpace

/-- The horizontal projection `Π ∘ T ∘ X` of a parameter surface. -/
def almostFlatRaySheetProjection (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (X : ℂ → Fin 3 → ℝ)
    (z : ℂ) : ℂ :=
  spatialGraphProjection 0 1 (T (X z))

theorem almost_flat_ray_sheet_projection_re (P : Fin 3 → ℝ) :
    (spatialGraphProjection 0 1 P).re = P 0 := rfl

theorem almost_flat_ray_sheet_projection_im (P : Fin 3 → ℝ) :
    (spatialGraphProjection 0 1 P).im = P 1 := rfl

theorem almost_flat_ray_sheet_projection_fderiv {X : ℂ → Fin 3 → ℝ}
    (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) {z : ℂ} (differentiable : DifferentiableAt ℝ X z)
    (v : ℂ) :
    fderiv ℝ (almostFlatRaySheetProjection T X) z v =
      spatialGraphProjection 0 1 (T (fderiv ℝ X z v)) := by
  have h : HasFDerivAt (almostFlatRaySheetProjection T X)
      (((spatialGraphProjection 0 1).comp (T : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))).comp
        (fderiv ℝ X z)) z :=
    ((spatialGraphProjection 0 1).comp (T : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))).hasFDerivAt.comp z
      differentiable.hasFDerivAt
  rw [h.fderiv]
  rfl

/-- The orientation of the projection is the vertical component of the cross product. -/
theorem almost_flat_ray_sheet_projection_cross (A B : Fin 3 → ℝ) :
    (starRingEnd ℂ (spatialGraphProjection 0 1 A) * spatialGraphProjection 0 1 B).im =
      (A ⨯₃ B) 2 := by
  rw [Complex.mul_im, Complex.conj_re, Complex.conj_im, almost_flat_ray_sheet_projection_re,
    almost_flat_ray_sheet_projection_im, almost_flat_ray_sheet_projection_re,
    almost_flat_ray_sheet_projection_im, cross_apply]
  simp
  ring

theorem almost_flat_ray_sheet_euclidean_norm_sq (p q r : ℝ) :
    ‖coordinateToEuclidean (![p, q, r] : Fin 3 → ℝ)‖ ^ 2 = p ^ 2 + q ^ 2 + r ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
    star_trivial]
  simp [dotProduct, Fin.sum_univ_three]
  ring

/-- The real inequality behind the slope bound: from `S² ≤ μ² (S E + S²)` and
`μ² (1 + ε²) ≤ ε²` follows `S ≤ ε² E`. -/
theorem almost_flat_ray_sheet_slope_bound {S E μ ε : ℝ} (hS : 0 ≤ S) (hE : 0 ≤ E)
    (slope : μ ^ 2 * (1 + ε ^ 2) ≤ ε ^ 2) (h : S ^ 2 ≤ μ ^ 2 * (S * E + S ^ 2)) :
    S ≤ ε ^ 2 * E := by
  rcases hS.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (sq_nonneg ε) hE
  · have hμ1 : μ ^ 2 < 1 := by nlinarith [sq_nonneg ε]
    have step : S * (1 - μ ^ 2) ≤ μ ^ 2 * E := by
      have h' : S * (S * (1 - μ ^ 2)) ≤ S * (μ ^ 2 * E) := by nlinarith
      exact le_of_mul_le_mul_left h' hpos
    have step₂ : μ ^ 2 ≤ ε ^ 2 * (1 - μ ^ 2) := by nlinarith
    have step₃ : μ ^ 2 * E ≤ ε ^ 2 * (1 - μ ^ 2) * E := mul_le_mul_of_nonneg_right step₂ hE
    have step₄ : S * (1 - μ ^ 2) ≤ ε ^ 2 * E * (1 - μ ^ 2) := by nlinarith
    exact le_of_mul_le_mul_right step₄ (by linarith)

/-- **Slope from tilt.** If every tangent vector of the log-parametrized graph has
vertical part at most `μ` times its length, and `μ² (1 + ε²) ≤ ε²`, then the
Cartesian slope is at most `ε`: `|∇_w u|² ≤ ε² e^{2 re w}`. -/
theorem almost_flat_ray_sheet_gradient {u : ℂ → ℝ} {w : ℂ} {μ ε : ℝ}
    (differentiable : DifferentiableAt ℝ u w) (slope : μ ^ 2 * (1 + ε ^ 2) ≤ ε ^ 2)
    (tilt : ∀ v : ℂ, |fderiv ℝ (logarithmicGraph u) w v 2| ≤
      μ * ‖coordinateToEuclidean (fderiv ℝ (logarithmicGraph u) w v)‖) :
    fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2 ≤ ε ^ 2 * Real.exp (2 * w.re) := by
  have hvre : (((fderiv ℝ u w 1 : ℝ) : ℂ) + ((fderiv ℝ u w I : ℝ) : ℂ) * I).re =
      fderiv ℝ u w 1 := by simp
  have hvim : (((fderiv ℝ u w 1 : ℝ) : ℂ) + ((fderiv ℝ u w I : ℝ) : ℂ) * I).im =
      fderiv ℝ u w I := by simp
  have hv : fderiv ℝ u w (((fderiv ℝ u w 1 : ℝ) : ℂ) + ((fderiv ℝ u w I : ℝ) : ℂ) * I) =
      fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2 := by
    rw [real_linear_complex_expansion (fderiv ℝ u w)
      (((fderiv ℝ u w 1 : ℝ) : ℂ) + ((fderiv ℝ u w I : ℝ) : ℂ) * I), hvre, hvim, smul_eq_mul,
      smul_eq_mul]
    ring
  have normV : ‖((fderiv ℝ u w 1 : ℝ) : ℂ) + ((fderiv ℝ u w I : ℝ) : ℂ) * I‖ ^ 2 =
      fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have h := tilt (((fderiv ℝ u w 1 : ℝ) : ℂ) + ((fderiv ℝ u w I : ℝ) : ℂ) * I)
  rw [logarithmicGraph_fderiv differentiable] at h
  set V := ((fderiv ℝ u w 1 : ℝ) : ℂ) + ((fderiv ℝ u w I : ℝ) : ℂ) * I
  set S := fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2
  have third : (![(V * Complex.exp w).re, (V * Complex.exp w).im, fderiv ℝ u w V] :
      Fin 3 → ℝ) 2 = fderiv ℝ u w V := rfl
  rw [third, hv] at h
  have normSq := almost_flat_ray_sheet_euclidean_norm_sq (V * Complex.exp w).re
    (V * Complex.exp w).im S
  have horizontal : (V * Complex.exp w).re ^ 2 + (V * Complex.exp w).im ^ 2 =
      S * Real.exp (2 * w.re) := by
    have e₁ : (V * Complex.exp w).re ^ 2 + (V * Complex.exp w).im ^ 2 =
        ‖V * Complex.exp w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have e₂ : Real.exp (2 * w.re) = Real.exp w.re ^ 2 := by
      rw [sq, ← Real.exp_add]
      ring_nf
    rw [e₁, norm_mul, Complex.norm_exp, mul_pow, normV, e₂]
  have hS : 0 ≤ S := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have squared : S ^ 2 ≤ μ ^ 2 * (S * Real.exp (2 * w.re) + S ^ 2) := by
    have bound := pow_le_pow_left₀ (abs_nonneg S) h 2
    rw [sq_abs, mul_pow, normSq, horizontal] at bound
    exact bound
  exact almost_flat_ray_sheet_slope_bound hS (Real.exp_pos _).le slope squared

/-- `ChartTilt` in the trivial chart of `ℂ`, as a statement about `fderiv`. -/
theorem almost_flat_ray_sheet_chart_tilt_plane {Y : ℂ → Fin 3 → ℝ} {μ : ℝ} {z : ℂ}
    (tilt : ChartTilt Y verticalUnit μ z) (v : ℂ) :
    |fderiv ℝ Y z v 2| ≤ μ * ‖coordinateToEuclidean (fderiv ℝ Y z v)‖ := by
  have h := tilt v
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply,
    Function.comp_id, id_eq] at h
  rwa [cartesian_vertical_physical_inner] at h

/-- Surface-level input for the planar ray-sheet lemma: the horizontal projection of
`T ∘ X` satisfies `AlmostFlatRaySheetData`. -/
theorem almost_flat_ray_sheet_surface_data {X : ℂ → Fin 3 → ℝ} {W : Set ℂ}
    {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {β : ℝ → ℝ} {t₀ t₁ s₀ s₁ η c : ℝ}
    (openW : IsOpen W) (closed : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc s₀ s₁, polarParameterCLM (t, s) ∈ W)
    (smoothX : ContDiffOn ℝ ∞ X W)
    (orientation : ∀ z ∈ almostFlatBox t₀ t₁ s₀ s₁,
      0 < (T (fderiv ℝ X z 1) ⨯₃ T (fderiv ℝ X z I)) 2)
    (continuousβ : ContinuousOn β (Icc s₀ s₁))
    (ray : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc s₀ s₁,
      ‖spatialGraphProjection 0 1 (T (fderiv ℝ X (polarParameterCLM (t, s)) 1)) -
        Complex.exp ((β s : ℂ) * I)‖ ≤ η)
    (base : ∀ s ∈ Icc s₀ s₁, ‖spatialGraphProjection 0 1 (T (X (polarParameterCLM (t₀, s))))‖ ≤ c)
    (small : η ≤ 1 / 10) (ordered : s₀ < s₁) :
    AlmostFlatRaySheetData (almostFlatRaySheetProjection T X) W β t₀ t₁ s₀ s₁ η c := by
  have differentiable : ∀ z ∈ W, DifferentiableAt ℝ X z := fun z hz =>
    (smoothX.contDiffAt (openW.mem_nhds hz)).differentiableAt (by simp)
  have boxW : ∀ z ∈ almostFlatBox t₀ t₁ s₀ s₁, z ∈ W := by
    intro z hz
    have h := closed z.re ⟨hz.1.le, hz.2.1.le⟩ z.im ⟨hz.2.2.1.le, hz.2.2.2.le⟩
    rwa [almost_flat_ray_sheet_point] at h
  refine
    { openW := openW
      closed := closed
      smooth := ((spatialGraphProjection 0 1).comp
        (T : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))).contDiff.comp_contDiffOn smoothX
      orientation := ?_
      continuousβ := continuousβ
      ray := ?_
      base := base
      small := small
      ordered := ordered }
  · intro z hz
    rw [almost_flat_ray_sheet_projection_fderiv T (differentiable z (boxW z hz)),
      almost_flat_ray_sheet_projection_fderiv T (differentiable z (boxW z hz)),
      almost_flat_ray_sheet_projection_cross]
    exact orientation z hz
  · intro t ht s hs
    rw [almost_flat_ray_sheet_projection_fderiv T (differentiable _ (closed t ht s hs))]
    exact ray t ht s hs

/-- **CM I Cor II.1.23, step T9 on a surface.** The sector of a smooth minimal parameter
surface with almost straight, almost horizontal rays over a turning angular sector
contains an `N`-valued almost flat graph over `ρ₁ < r < ρ₂`. The parametrization `Ψ` is
injective, so the `N` sheets are distinct points of the parameter box; for an immersed
surface their images may still cross in space (no sheet order is asserted). -/
theorem almost_flat_ray_sheet_multigraph {X : ℂ → Fin 3 → ℝ} {W : Set ℂ}
    {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {β : ℝ → ℝ} {t₀ t₁ s₀ s₁ η c μ ε ρ₁ ρ₂ : ℝ} {N : ℕ}
    (orthogonal : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b) (smoothX : ContDiffOn ℝ ∞ X W)
    (minimal : ∀ z ∈ W, coordinateMeanCurvature X z = 0)
    (data : AlmostFlatRaySheetData (almostFlatRaySheetProjection T X) W β t₀ t₁ s₀ s₁ η c)
    (tilt : ∀ z ∈ almostFlatBox t₀ t₁ s₀ s₁, ChartTilt (fun z => T (X z)) verticalUnit μ z)
    (slope : μ ^ 2 * (1 + ε ^ 2) ≤ ε ^ 2)
    (curvature : ∀ z ∈ almostFlatBox t₀ t₁ s₀ s₁,
      Real.sqrt 2 * chartCurvatureScale X z * ‖almostFlatRaySheetProjection T X z‖ ≤ ε)
    (turning : β s₀ + 2 * Real.pi * N + 2 ≤ β s₁) (positive : 0 < ρ₁) (inner : 4 * c ≤ ρ₁)
    (outer : ρ₂ ≤ (t₁ - t₀) * (1 - η) - c) (hρ : ρ₁ < ρ₂) :
    ∃ Ψ : ℂ → ℂ,
      AlmostFlatMultigraph X (chartCurvatureScale X) T Ψ (fun w => T (X (Ψ w)) 2) ρ₁ ρ₂
        (β s₀ + 1) N ε ∧ InjOn Ψ (almostFlatLogRegion ρ₁ ρ₂ (β s₀ + 1) N) ∧
      ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ (β s₀ + 1) N,
        Ψ w ∈ almostFlatBox t₀ t₁ s₀ s₁ ∧ (Ψ w).re - t₀ ≤ (Real.exp w.re + c) / (1 - η) ∧
          Real.exp w.re ≤ (1 + η) * ((Ψ w).re - t₀) + c := by
  obtain ⟨Ψ, injective, hΨ⟩ := almost_flat_ray_sheet_graph data turning positive inner outer hρ
  have boxW : ∀ z ∈ almostFlatBox t₀ t₁ s₀ s₁, z ∈ W := by
    intro z hz
    have h := data.closed z.re ⟨hz.1.le, hz.2.1.le⟩ z.im ⟨hz.2.2.1.le, hz.2.2.2.le⟩
    rwa [almost_flat_ray_sheet_point] at h
  have smoothAt : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ (β s₀ + 1) N, ContDiffAt ℝ ∞ X (Ψ w) := fun w hw =>
    smoothX.contDiffAt (data.openW.mem_nhds (boxW _ (hΨ w hw).1))
  have graphEq : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ (β s₀ + 1) N,
      T (X (Ψ w)) = logarithmicGraph (fun w => T (X (Ψ w)) 2) w := by
    intro w hw
    have hF : almostFlatRaySheetProjection T X (Ψ w) = Complex.exp w := (hΨ w hw).2.1
    have hre : T (X (Ψ w)) 0 = (Complex.exp w).re := by rw [← hF]; rfl
    have him : T (X (Ψ w)) 1 = (Complex.exp w).im := by rw [← hF]; rfl
    funext i
    fin_cases i
    · simp [logarithmicGraph, hre]
    · simp [logarithmicGraph, him]
    · simp [logarithmicGraph]
  have smoothU : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ (β s₀ + 1) N,
      ContDiffAt ℝ ∞ (fun w => T (X (Ψ w)) 2) w := by
    intro w hw
    have outerSmooth : ContDiffAt ℝ ∞ (fun z => T (X z) 2) (Ψ w) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).comp
        (T : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))).contDiff.contDiffAt.comp (Ψ w) (smoothAt w hw)
    exact outerSmooth.comp w (hΨ w hw).2.2.1
  have germ : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ (β s₀ + 1) N,
      logarithmicGraph (fun w => T (X (Ψ w)) 2) =ᶠ[𝓝 w] (fun z => T (X z)) ∘ Ψ := by
    intro w hw
    filter_upwards [(isOpen_almostFlatLogRegion ρ₁ ρ₂ (β s₀ + 1) N).mem_nhds hw] with y hy
    exact (graphEq y hy).symm
  refine ⟨Ψ, ?_, injective, fun w hw => ⟨(hΨ w hw).1, (hΨ w hw).2.2.2.1, (hΨ w hw).2.2.2.2⟩⟩
  exact
    { orthogonal := orthogonal
      continuous := fun w hw => (hΨ w hw).2.2.1.continuousAt.continuousWithinAt
      graph := graphEq
      smooth := smoothU
      minimal := by
        intro w hw
        rw [coordinateMeanCurvature_congr (germ w hw)]
        have hm : coordinateMeanCurvature (fun z => T (X z)) (Ψ w) = 0 := by
          have h := coordinate_minimal_orthogonal_affine T orthogonal 0
            (minimal (Ψ w) (boxW _ (hΨ w hw).1))
          simpa only [zero_add] using h
        exact minimal_surface_reparametrization
          ((T.contDiff.contDiffAt.comp (Ψ w) (smoothAt w hw)).of_le (by norm_num))
          ((hΨ w hw).2.2.1.of_le (by norm_num)) hm
      gradient := by
        intro w hw
        have differentiableU := (smoothU w hw).differentiableAt (by simp)
        have differentiableΨ := (hΨ w hw).2.2.1.differentiableAt (by simp)
        have differentiableY : DifferentiableAt ℝ (fun z => T (X z)) (Ψ w) :=
          (T.contDiff.contDiffAt.comp (Ψ w) (smoothAt w hw)).differentiableAt (by simp)
        apply almost_flat_ray_sheet_gradient differentiableU slope
        intro v
        have chain : fderiv ℝ (logarithmicGraph (fun w => T (X (Ψ w)) 2)) w v =
            fderiv ℝ (fun z => T (X z)) (Ψ w) (fderiv ℝ Ψ w v) := by
          rw [(germ w hw).fderiv_eq (𝕜 := ℝ), fderiv_comp w differentiableY differentiableΨ]
          rfl
        rw [chain]
        exact almost_flat_ray_sheet_chart_tilt_plane (tilt (Ψ w) (hΨ w hw).1) _
      curvature := by
        intro w hw
        have bound := curvature (Ψ w) (hΨ w hw).1
        rwa [(hΨ w hw).2.1, Complex.norm_exp] at bound }

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_ray_sheet_projection_fderiv
#print axioms TwoAxisHelicoid.almost_flat_ray_sheet_projection_cross
#print axioms TwoAxisHelicoid.almost_flat_ray_sheet_euclidean_norm_sq
#print axioms TwoAxisHelicoid.almost_flat_ray_sheet_slope_bound
#print axioms TwoAxisHelicoid.almost_flat_ray_sheet_gradient
#print axioms TwoAxisHelicoid.almost_flat_ray_sheet_chart_tilt_plane
#print axioms TwoAxisHelicoid.almost_flat_ray_sheet_surface_data
#print axioms TwoAxisHelicoid.almost_flat_ray_sheet_multigraph
