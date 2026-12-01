import TwoAxisHelicoid.AlmostFlatSubsectorRaySheetSector
import TwoAxisHelicoid.OrientedSpatialPoleFrame
import TwoAxisHelicoid.EuclideanUnitChartNormal

/-!
# The ray-sheet lemma A8 from an orthonormal frame and normal oscillation

This module feeds the ray-sheet lemma from A7-style inputs. These are an orthonormal
pair `A, B` with `ν₀ = A × B`, the plane projection `x ↦ (x·A) + (x·B) i`, and a bound
`‖ν(z) - ν₀‖ ≤ μ` on the unit normal `ν = euclideanUnitChartNormal X` (CM I (II.1.30)).

* `almost_flat_ray_sheet_frame`: an orthogonal `T` whose rows are `A`, `B`, `A × B`, so
  `spatialGraphProjection 0 1 ∘ T` is the plane projection
  (`almost_flat_ray_sheet_frame_projection`). The repo's `oriented_frame_with_last_normal`
  exposes only the last row.
* `almost_flat_ray_sheet_frame_tilt`: `‖ν - ν₀‖ ≤ μ` gives `ChartTilt (T ∘ X) e₃ μ`.
  A tangent vector `V` is orthogonal to `ν`, so `|ν₀ · V| = |(ν₀ - ν) · V| ≤ μ |V|`.
* `almost_flat_ray_sheet_frame_orientation`: `‖ν - ν₀‖ < 1` gives
  `(T X_t × T X_s)₃ > 0` at a regular point.
* `almost_flat_ray_sheet_fermi_regular`: a Fermi surface is regular.
* `almost_flat_ray_sheet_frame_graph`: the ray-sheet graph in the exact conclusion format
  of `AlmostFlatSectorStatement`, including `∃ T`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Topology Matrix
open scoped ContDiff Topology RealInnerProductSpace

theorem almost_flat_ray_sheet_coordinate_inner (a b : Fin 3 → ℝ) :
    ⟪coordinateToEuclidean a, coordinateToEuclidean b⟫ = a ⬝ᵥ b := by
  rw [coordinateToEuclidean_apply, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
    star_trivial, dotProduct_comm]

theorem almost_flat_ray_sheet_coordinate_norm_sq (a : Fin 3 → ℝ) :
    ‖coordinateToEuclidean a‖ ^ 2 = a ⬝ᵥ a := by
  rw [← real_inner_self_eq_norm_sq, almost_flat_ray_sheet_coordinate_inner]

/-- An orthogonal map whose rows are the orthonormal frame `A`, `B`, `A × B`. -/
theorem almost_flat_ray_sheet_frame (A B : Fin 3 → ℝ) (aa : A ⬝ᵥ A = 1) (bb : B ⬝ᵥ B = 1)
    (ab : A ⬝ᵥ B = 0) :
    ∃ T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ), (∀ u v, T u ⬝ᵥ T v = u ⬝ᵥ v) ∧
      ∀ v, T v 0 = A ⬝ᵥ v ∧ T v 1 = B ⬝ᵥ v ∧ T v 2 = (A ⨯₃ B) ⬝ᵥ v := by
  let N := A ⨯₃ B
  have ba : B ⬝ᵥ A = 0 := (dotProduct_comm _ _).trans ab
  have an : A ⬝ᵥ N = 0 := dot_self_cross _ _
  have bn : B ⬝ᵥ N = 0 := dot_cross_self _ _
  have na : N ⬝ᵥ A = 0 := (dotProduct_comm _ _).trans an
  have nb : N ⬝ᵥ B = 0 := (dotProduct_comm _ _).trans bn
  have nn : N ⬝ᵥ N = 1 := by
    change (A ⨯₃ B) ⬝ᵥ (A ⨯₃ B) = 1
    rw [cross_dot_cross, aa, bb, ab]
    ring
  let U : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    (ContinuousLinearMap.proj (0 : Fin 3)).smulRight A +
      (ContinuousLinearMap.proj (1 : Fin 3)).smulRight B +
        (ContinuousLinearMap.proj (2 : Fin 3)).smulRight N
  have form (v : Fin 3 → ℝ) : U v = v 0 • A + v 1 • B + v 2 • N := rfl
  have iso (v w : Fin 3 → ℝ) : U v ⬝ᵥ U w = v ⬝ᵥ w := by
    rw [form, form]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      aa, bb, ab, ba, an, bn, na, nb, nn, mul_zero, mul_one, zero_add, add_zero]
    simp [dotProduct, Fin.sum_univ_succ]
    ring
  have inj : Function.Injective U := by
    intro v w eqn
    have zero := iso (v - w) (v - w)
    rw [map_sub, eqn, sub_self, zero_dotProduct] at zero
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp zero.symm)
  let e := (LinearEquiv.ofBijective U.toLinearMap
    ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv
  have inverse (v : Fin 3 → ℝ) : U (e.symm v) = v := e.apply_symm_apply _
  refine ⟨e.symm, fun v w => (iso (e.symm v) (e.symm w)).symm.trans (by rw [inverse, inverse]),
    fun v => ⟨?_, ?_, ?_⟩⟩
  · have h := iso ![1, 0, 0] (e.symm v)
    rw [inverse, form] at h
    simpa [dotProduct, Fin.sum_univ_succ] using h.symm
  · have h := iso ![0, 1, 0] (e.symm v)
    rw [inverse, form] at h
    simpa [dotProduct, Fin.sum_univ_succ] using h.symm
  · have h := iso ![0, 0, 1] (e.symm v)
    rw [inverse, form] at h
    simpa [dotProduct, Fin.sum_univ_succ] using h.symm

/-- With rows `A`, `B`, the horizontal projection of `T` is the plane projection. -/
theorem almost_flat_ray_sheet_frame_projection {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {A B : Fin 3 → ℝ} (row₀ : ∀ v, T v 0 = A ⬝ᵥ v) (row₁ : ∀ v, T v 1 = B ⬝ᵥ v)
    (v : Fin 3 → ℝ) :
    spatialGraphProjection 0 1 (T v) = ((v ⬝ᵥ A : ℝ) : ℂ) + ((v ⬝ᵥ B : ℝ) : ℂ) * I := by
  apply Complex.ext
  · rw [almost_flat_ray_sheet_projection_re, row₀, dotProduct_comm A v]
    simp
  · rw [almost_flat_ray_sheet_projection_im, row₁, dotProduct_comm B v]
    simp

/-- A tangent vector is orthogonal to the unit normal. -/
theorem almost_flat_ray_sheet_normal_tangent (X : ℂ → Fin 3 → ℝ) (z w : ℂ) :
    ⟪euclideanUnitChartNormal X z, coordinateToEuclidean (fderiv ℝ X z w)⟫ = 0 := by
  rw [euclideanUnitChartNormal, real_inner_smul_left, almost_flat_ray_sheet_coordinate_inner,
    real_linear_complex_expansion (fderiv ℝ X z) w]
  simp only [surfaceTangentCross, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm _ (fderiv ℝ X z 1), dotProduct_comm _ (fderiv ℝ X z I), dot_self_cross,
    dot_cross_self]
  ring

/-- `ChartTilt` in the trivial chart of `ℂ`, from a statement about `fderiv`. -/
theorem almost_flat_ray_sheet_chart_tilt_of_plane {Y : ℂ → Fin 3 → ℝ} {μ : ℝ} {z : ℂ}
    (bound : ∀ v : ℂ, |fderiv ℝ Y z v 2| ≤ μ * ‖coordinateToEuclidean (fderiv ℝ Y z v)‖) :
    ChartTilt Y verticalUnit μ z := by
  unfold ChartTilt
  intro v
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply,
    Function.comp_id, id_eq]
  rw [cartesian_vertical_physical_inner]
  exact bound v

/-- **Tilt from the normal.** If the unit normal is within `μ` of `A × B`, the surface
`T ∘ X` has vertical tilt at most `μ`. -/
theorem almost_flat_ray_sheet_frame_tilt {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {A B : Fin 3 → ℝ}
    (orthogonal : ∀ u v, T u ⬝ᵥ T v = u ⬝ᵥ v) (row₂ : ∀ v, T v 2 = (A ⨯₃ B) ⬝ᵥ v)
    {X : ℂ → Fin 3 → ℝ} {z : ℂ} (differentiable : DifferentiableAt ℝ X z) {μ : ℝ}
    (close : ‖euclideanUnitChartNormal X z - coordinateToEuclidean (A ⨯₃ B)‖ ≤ μ) :
    ChartTilt (fun z => T (X z)) verticalUnit μ z := by
  apply almost_flat_ray_sheet_chart_tilt_of_plane
  intro v
  have hderiv : fderiv ℝ (fun z => T (X z)) z v = T (fderiv ℝ X z v) := by
    have h : HasFDerivAt (fun z => T (X z))
        ((T : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)).comp (fderiv ℝ X z)) z :=
      (T : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)).hasFDerivAt.comp z differentiable.hasFDerivAt
    rw [h.fderiv]
    rfl
  rw [hderiv, row₂, euclidean_speed_of_orthogonal_frame orthogonal]
  have identity : (A ⨯₃ B) ⬝ᵥ fderiv ℝ X z v =
      ⟪coordinateToEuclidean (A ⨯₃ B) - euclideanUnitChartNormal X z,
        coordinateToEuclidean (fderiv ℝ X z v)⟫ := by
    rw [inner_sub_left, almost_flat_ray_sheet_normal_tangent, sub_zero,
      almost_flat_ray_sheet_coordinate_inner]
  rw [identity]
  calc |⟪coordinateToEuclidean (A ⨯₃ B) - euclideanUnitChartNormal X z,
        coordinateToEuclidean (fderiv ℝ X z v)⟫|
      ≤ ‖coordinateToEuclidean (A ⨯₃ B) - euclideanUnitChartNormal X z‖ *
          ‖coordinateToEuclidean (fderiv ℝ X z v)‖ := abs_real_inner_le_norm _ _
    _ ≤ μ * ‖coordinateToEuclidean (fderiv ℝ X z v)‖ := by
        rw [norm_sub_rev]
        exact mul_le_mul_of_nonneg_right close (norm_nonneg _)

/-- **Orientation from the normal.** At a regular point whose unit normal is within
distance `1` of `A × B`, the projection `Π ∘ T` preserves orientation. -/
theorem almost_flat_ray_sheet_frame_orientation {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {A B : Fin 3 → ℝ} (aa : A ⬝ᵥ A = 1) (bb : B ⬝ᵥ B = 1) (ab : A ⬝ᵥ B = 0)
    (row₀ : ∀ v, T v 0 = A ⬝ᵥ v) (row₁ : ∀ v, T v 1 = B ⬝ᵥ v) {X : ℂ → Fin 3 → ℝ} {z : ℂ}
    (regular : Function.Injective (fderiv ℝ X z))
    (close : ‖euclideanUnitChartNormal X z - coordinateToEuclidean (A ⨯₃ B)‖ < 1) :
    0 < (T (fderiv ℝ X z 1) ⨯₃ T (fderiv ℝ X z I)) 2 := by
  have cross₂ : (T (fderiv ℝ X z 1) ⨯₃ T (fderiv ℝ X z I)) 2 =
      (A ⨯₃ B) ⬝ᵥ (fderiv ℝ X z 1 ⨯₃ fderiv ℝ X z I) := by
    rw [cross_dot_cross, cross_apply]
    simp [row₀, row₁]
    ring
  rw [cross₂]
  have unitNormal : ‖euclideanUnitChartNormal X z‖ = 1 := euclideanUnitChartNormal_unit regular
  have unitFrame : ‖coordinateToEuclidean (A ⨯₃ B)‖ ^ 2 = 1 := by
    rw [almost_flat_ray_sheet_coordinate_norm_sq, cross_dot_cross, aa, bb, ab]
    ring
  have expansion := norm_sub_sq_real (euclideanUnitChartNormal X z)
    (coordinateToEuclidean (A ⨯₃ B))
  have closeSq : ‖euclideanUnitChartNormal X z - coordinateToEuclidean (A ⨯₃ B)‖ ^ 2 < 1 := by
    have := norm_nonneg (euclideanUnitChartNormal X z - coordinateToEuclidean (A ⨯₃ B))
    nlinarith
  rw [unitNormal, unitFrame] at expansion
  have innerPos : 0 < ⟪euclideanUnitChartNormal X z, coordinateToEuclidean (A ⨯₃ B)⟫ := by
    linarith
  rw [euclideanUnitChartNormal, real_inner_smul_left, almost_flat_ray_sheet_coordinate_inner]
    at innerPos
  have dotPos := pos_of_mul_pos_right innerPos (inv_nonneg.mpr (norm_nonneg _))
  rw [dotProduct_comm]
  exact dotPos

/-- A Fermi-parametrized surface is regular: its metric `dt² + J² ds²` is positive. -/
theorem almost_flat_ray_sheet_fermi_regular {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ}
    {L R : ℝ} (fermi : AlmostFlatFermiSurface X J W L R) {z : ℂ} (hz : z ∈ W) :
    Function.Injective (fderiv ℝ X z) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h := fermi.metric z hz v v
  rw [hv, map_zero, inner_zero_left, polarDiagonalBilinear_apply] at h
  have hJ : 0 < J z ^ 2 := pow_pos (fermi.positiveJ z) 2
  have split : J z ^ 2 * v.im * v.im = J z ^ 2 * (v.im * v.im) := by ring
  have t₁ : 0 ≤ v.re * v.re := mul_self_nonneg _
  have t₂ : 0 ≤ J z ^ 2 * (v.im * v.im) := mul_nonneg hJ.le (mul_self_nonneg _)
  have re₀ : v.re * v.re = 0 := by linarith
  have im₀ : J z ^ 2 * (v.im * v.im) = 0 := by linarith
  have im₁ : v.im * v.im = 0 := by
    rcases mul_eq_zero.mp im₀ with h0 | h0
    · exact absurd h0 hJ.ne'
    · exact h0
  exact Complex.ext (mul_self_eq_zero.mp re₀) (mul_self_eq_zero.mp im₁)

/-- **CM I Cor II.1.23, step T9, from a frame and the normal oscillation.** The conclusion
is the existential conclusion of `AlmostFlatSectorStatement`. -/
theorem almost_flat_ray_sheet_frame_graph {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ}
    {A B : Fin 3 → ℝ} {β : ℝ → ℝ} {ω₀ Ω₁ r₁ L t₀ t₁ s₀ s₁ η μ ε : ℝ} {N : ℕ}
    (fermi : AlmostFlatFermiSurface X J W L (Ω₁ ^ 2 * ω₀ * r₁))
    (aa : A ⬝ᵥ A = 1) (bb : B ⬝ᵥ B = 1) (ab : A ⬝ᵥ B = 0)
    (normal : ∀ z ∈ almostFlatBox t₀ t₁ s₀ s₁,
      ‖euclideanUnitChartNormal X z - coordinateToEuclidean (A ⨯₃ B)‖ ≤ μ)
    (normalSmall : μ < 1) (slope : μ ^ 2 * (1 + ε ^ 2) ≤ ε ^ 2)
    (continuousβ : ContinuousOn β (Icc s₀ s₁))
    (ray : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc s₀ s₁,
      ‖((fderiv ℝ X (polarParameterCLM (t, s)) 1 ⬝ᵥ A : ℝ) : ℂ) +
          ((fderiv ℝ X (polarParameterCLM (t, s)) 1 ⬝ᵥ B : ℝ) : ℂ) * I -
        Complex.exp ((β s : ℂ) * I)‖ ≤ η)
    (base : ∀ s ∈ Icc s₀ s₁,
      ‖((X (polarParameterCLM (t₀, s)) ⬝ᵥ A : ℝ) : ℂ) +
        ((X (polarParameterCLM (t₀, s)) ⬝ᵥ B : ℝ) : ℂ) * I‖ ≤ Ω₁ * r₁ / 8)
    (small : η ≤ 1 / 10) (ordered : s₀ < s₁)
    (curvature : ∀ z ∈ almostFlatBox t₀ t₁ s₀ s₁,
      Real.sqrt 2 * chartCurvatureScale X z *
        ‖((X z ⬝ᵥ A : ℝ) : ℂ) + ((X z ⬝ᵥ B : ℝ) : ℂ) * I‖ ≤ ε)
    (turning : β s₀ + 2 * Real.pi * N + 2 ≤ β s₁) (scale : 0 < Ω₁ * r₁)
    (start : 0 ≤ t₀) (startSmall : t₀ ≤ Ω₁ * r₁ / 16) (stop : t₁ ≤ Ω₁ ^ 2 * ω₀ * r₁)
    (lateral₀ : 0 ≤ s₀) (lateral₁ : s₁ ≤ L)
    (outer : 2 * ω₀ * Ω₁ * r₁ ≤ (t₁ - t₀) * (1 - η) - Ω₁ * r₁ / 8)
    (wide : Ω₁ * r₁ / 2 < 2 * ω₀ * Ω₁ * r₁) :
    ∃ (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (Ψ : ℂ → ℂ) (u : ℂ → ℝ) (α : ℝ),
      AlmostFlatMultigraph X (chartCurvatureScale X) T Ψ u (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁)
        α N ε ∧
      ∀ w ∈ almostFlatLogRegion (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α N,
        Ψ w ∈ almostFlatStrip L (Ω₁ ^ 2 * ω₀ * r₁) ∧
          (Ψ w).re ≤ 2 * Real.exp w.re + Ω₁ * r₁ / 4 := by
  obtain ⟨T, orthogonal, rows⟩ := almost_flat_ray_sheet_frame A B aa bb ab
  have row₀ : ∀ v, T v 0 = A ⬝ᵥ v := fun v => (rows v).1
  have row₁ : ∀ v, T v 1 = B ⬝ᵥ v := fun v => (rows v).2.1
  have row₂ : ∀ v, T v 2 = (A ⨯₃ B) ⬝ᵥ v := fun v => (rows v).2.2
  have boxW : ∀ z ∈ almostFlatBox t₀ t₁ s₀ s₁, z ∈ W := by
    intro z hz
    apply fermi.closed
    exact ⟨start.trans hz.1.le, hz.2.1.le.trans stop, lateral₀.trans hz.2.2.1.le,
      hz.2.2.2.le.trans lateral₁⟩
  have differentiable : ∀ z ∈ W, DifferentiableAt ℝ X z := fun z hz =>
    (fermi.smoothX.contDiffAt (fermi.openW.mem_nhds hz)).differentiableAt (by simp)
  have projection := almost_flat_ray_sheet_frame_projection row₀ row₁
  obtain ⟨Ψ, u, α, graph, located⟩ := almost_flat_ray_sheet_fermi_graph fermi orthogonal
    (fun z hz => almost_flat_ray_sheet_frame_orientation aa bb ab row₀ row₁
      (almost_flat_ray_sheet_fermi_regular fermi (boxW z hz))
      ((normal z hz).trans_lt normalSmall))
    continuousβ
    (fun t ht s hs => by rw [projection]; exact ray t ht s hs)
    (fun s hs => by rw [projection]; exact base s hs) small ordered
    (fun z hz => almost_flat_ray_sheet_frame_tilt orthogonal row₂ (differentiable z (boxW z hz))
      (normal z hz))
    slope (fun z hz => by rw [projection]; exact curvature z hz) turning scale start startSmall
    stop lateral₀ lateral₁ outer wide
  exact ⟨T, Ψ, u, α, graph, located⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_ray_sheet_frame
#print axioms TwoAxisHelicoid.almost_flat_ray_sheet_frame_projection
#print axioms TwoAxisHelicoid.almost_flat_ray_sheet_normal_tangent
#print axioms TwoAxisHelicoid.almost_flat_ray_sheet_chart_tilt_of_plane
#print axioms TwoAxisHelicoid.almost_flat_ray_sheet_frame_tilt
#print axioms TwoAxisHelicoid.almost_flat_ray_sheet_frame_orientation
#print axioms TwoAxisHelicoid.almost_flat_ray_sheet_fermi_regular
#print axioms TwoAxisHelicoid.almost_flat_ray_sheet_frame_graph
