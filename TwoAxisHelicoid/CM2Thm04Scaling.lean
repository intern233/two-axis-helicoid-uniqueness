import TwoAxisHelicoid.SurfacePositiveDilation
import TwoAxisHelicoid.AlmostFlatSubsectorStrip
import TwoAxisHelicoid.IntrinsicSurfaceMetric
import TwoAxisHelicoid.CM2Lemma215Disk

/-!
# CM II Theorem 0.4, Steps 1–4: rescaling, `(4.3)` length lower bound, and `(4.4)` doubling

Implements Steps 1–4 of CM II Theorem 0.4 (pp. 10–11):

* **Step 1 (Rescaling)**:
  - `cm2_coordinateMeanCurvature_comp_add_right`: translation invariance of `coordinateMeanCurvature`.
  - `cm2_conformalAtlas_positive_dilation`: positive spatial dilation preserves conformal atlases.
  - `cm2_edistOf_scale_sq`, `cm2_compact_ball_scale`, `cm2_proper_ball_scale`: exact scaling of
    intrinsic distances, compact intrinsic balls, and proper ambient balls.
  - `cm2_almostFlatMultigraph_rescale`: rescaling an `AlmostFlatMultigraph` back from `a • Y` to
    `Y`, preserving `InjOn Ψ` and scaling the intrinsic distance witness by `a⁻¹`.
* **Step 3 (CM II `(4.3)`)**: `cm2_thm04_step3_length_lower` combines
  `minimal_nonpos_curv_disk_corollary_one_eighteen_global_plane` and
  `exponential_polar_length_formula` to prove
  `a₀ * R₃ ≤ (R₃ / 4) * P(R₃ / 2) ≤ Length(∂B_{R₃})` for `R₃ ≥ R₀(a₀)` when `|A|²(p) = 1`.
* **Step 4 (CM II `(4.4)`)**: `cm2_exponential_area_le_half_radius_length` proves
  `Area(D_R) ≤ R * L(R) / 2` via `polar_iterated_potential_le_length`, and
  `cm2_thm04_step4_doubling` combines it with `cm2_corollary_3_5_disk_unconditional` to obtain
  `P(3 R₃) + (4^q)⁻¹⁰ P(2 · 4^q R₃) ≤ (20 · 4¹⁰) / (2 R₃) * L(R₃)`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
section CM2Thm04Scaling

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Analysis DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private local instance cm2Thm04ScalingMeasurableSpace {M : Type*} [TopologicalSpace M] :
    MeasurableSpace M := borel M

private local instance cm2Thm04ScalingBorelSpace {M : Type*} [TopologicalSpace M] :
    BorelSpace M := ⟨rfl⟩

/-! ### Step 1: Scaling lemmas for minimal surfaces, distances, and multigraphs -/

/-- Translation of the domain leaves `coordinateMeanCurvature` invariant. -/
theorem cm2_coordinateMeanCurvature_comp_add_right (X : ℂ → Fin 3 → ℝ) (c z : ℂ) :
    coordinateMeanCurvature (fun w => X (w + c)) z = coordinateMeanCurvature X (z + c) := by
  have h1fun : fderiv ℝ (fun w => X (w + c)) = fun y => fderiv ℝ X (y + c) := by
    funext y; exact fderiv_comp_add_right c
  have h1 : fderiv ℝ (fun w => X (w + c)) z = fderiv ℝ X (z + c) := congrFun h1fun z
  have h2 : iteratedFDeriv ℝ 2 (fun w => X (w + c)) z = iteratedFDeriv ℝ 2 X (z + c) := by
    ext m
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, h1fun, fderiv_comp_add_right c]
  unfold coordinateMeanCurvature
  rw [h1, h2]

/-- Positive spatial dilation preserves conformality of chart derivatives. -/
theorem cm2_conformalAtlas_positive_dilation {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (conformalAtlas : ∀ x : M, ∀ y ∈ (chartAt ℂ x).target,
      ConformalCoordinateDerivatives (Y ∘ (chartAt ℂ x).symm) y)
    {a : ℝ} (c : Fin 3 → ℝ) :
    ∀ x : M, ∀ y ∈ (chartAt ℂ x).target,
      ConformalCoordinateDerivatives ((fun q => a • (Y q - c)) ∘ (chartAt ℂ x).symm) y := by
  intro x y hy
  have hsm := (regular x y hy).1
  have hdiff : DifferentiableAt ℝ (Y ∘ (chartAt ℂ x).symm) y := hsm.differentiableAt (by simp)
  have hfd : fderiv ℝ ((fun q => a • (Y q - c)) ∘ (chartAt ℂ x).symm) y =
      a • fderiv ℝ (Y ∘ (chartAt ℂ x).symm) y :=
    ((hdiff.hasFDerivAt.sub_const c).const_smul a).fderiv
  have hdiffZ : DifferentiableAt ℝ ((fun q => a • (Y q - c)) ∘ (chartAt ℂ x).symm) y :=
    (hdiff.sub_const c).const_smul a
  rw [conformalCoordinateDerivatives_iff_dot hdiffZ]
  obtain ⟨heq, horth⟩ := (conformalCoordinateDerivatives_iff_dot hdiff).mp (conformalAtlas x y hy)
  rw [hfd]
  simp only [smul_apply, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  exact ⟨by rw [heq], by rw [horth, mul_zero, mul_zero]⟩

/-- Exact scaling of `riemannianEDistOf` under `scaleMetric (a^2)`. -/
theorem cm2_edistOf_scale_sq {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {a : ℝ} (ha : 0 < a) (x y : M) :
    riemannianEDistOf (scaleMetric (a ^ 2) (sq_pos_of_pos ha) g) x y =
      ENNReal.ofReal a * riemannianEDistOf g x y := by
  rw [edistOf_scale, Real.sqrt_sq ha.le]

/-- Compactness of closed intrinsic balls scales by `a` under `scaleMetric (a^2)`. -/
theorem cm2_compact_ball_scale {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M) {a R : ℝ} (ha : 0 < a)
    (compact : IsCompact {q | riemannianEDistOf g p q ≤ ENNReal.ofReal R}) :
    IsCompact {q | riemannianEDistOf (scaleMetric (a ^ 2) (sq_pos_of_pos ha) g) p q ≤
      ENNReal.ofReal (a * R)} := by
  have heq : {q | riemannianEDistOf (scaleMetric (a ^ 2) (sq_pos_of_pos ha) g) p q ≤
        ENNReal.ofReal (a * R)} =
      {q | riemannianEDistOf g p q ≤ ENNReal.ofReal R} := by
    ext q
    simp only [mem_ofPred_eq, cm2_edistOf_scale_sq g ha, ENNReal.ofReal_mul ha.le]
    exact ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top
  rw [heq]
  exact compact

/-- Properness in an ambient ball scales by `a` under `Y ↦ a • Y`. -/
theorem cm2_proper_ball_scale {M : Type*} {Y : M → Fin 3 → ℝ} {a R : ℝ} (ha : 0 < a)
    (proper : IsClosed (range Y ∩ closedBall (0 : Fin 3 → ℝ) R)) :
    IsClosed (range (fun q => a • Y q) ∩ closedBall (0 : Fin 3 → ℝ) (a * R)) := by
  let h : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) := Homeomorph.smulOfNeZero a ha.ne'
  have himg : range (fun q => a • Y q) ∩ closedBall (0 : Fin 3 → ℝ) (a * R) =
      h '' (range Y ∩ closedBall (0 : Fin 3 → ℝ) R) := by
    ext y
    constructor
    · rintro ⟨⟨q, rfl⟩, hyb⟩
      refine ⟨Y q, ⟨⟨q, rfl⟩, ?_⟩, rfl⟩
      rw [mem_closedBall_zero_iff] at hyb ⊢
      rw [norm_smul, Real.norm_of_nonneg ha.le] at hyb
      exact le_of_mul_le_mul_left hyb ha
    · rintro ⟨x, ⟨⟨q, rfl⟩, hxb⟩, rfl⟩
      refine ⟨⟨q, rfl⟩, ?_⟩
      change a • Y q ∈ closedBall (0 : Fin 3 → ℝ) (a * R)
      rw [mem_closedBall_zero_iff] at hxb ⊢
      rw [norm_smul, Real.norm_of_nonneg ha.le]
      exact mul_le_mul_of_nonneg_left hxb ha.le
  rw [himg]
  exact h.isClosed_image.mpr proper

/-- **Rescaling an `AlmostFlatMultigraph` back from `a • Y` to `Y`**: shifts the log-polar domain
by `log a` and divides heights and radii by `a`, preserving injectivity and scaling distances. -/
theorem cm2_almostFlatMultigraph_rescale
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {a : ℝ} (ha : 0 < a)
    {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ : ℂ → M} {u : ℂ → ℝ}
    {ρ₁ ρ₂ α : ℝ} {N : ℕ} {ε : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (graph : AlmostFlatMultigraph (fun q => a • Y q)
      (surfaceCurvatureScale (fun q => a • Y q)) T Ψ u ρ₁ ρ₂ α N ε) :
    let shift : ℂ := (Real.log a : ℂ)
    let Ψ' : ℂ → M := fun w => Ψ (w + shift)
    let u' : ℂ → ℝ := fun w => a⁻¹ * u (w + shift)
    AlmostFlatMultigraph Y (surfaceCurvatureScale Y) T Ψ' u' (ρ₁ / a) (ρ₂ / a) α N ε ∧
      (InjOn Ψ (almostFlatLogRegion ρ₁ ρ₂ α N) →
        InjOn Ψ' (almostFlatLogRegion (ρ₁ / a) (ρ₂ / a) α N)) ∧
      (∀ (p : M) (D : ℝ) (w₀ : ℂ), w₀ ∈ almostFlatLogRegion ρ₁ ρ₂ α N →
        riemannianEDistOf (scaleMetric (a ^ 2) (sq_pos_of_pos ha) g) p (Ψ w₀) ≤
          ENNReal.ofReal D →
        w₀ - shift ∈ almostFlatLogRegion (ρ₁ / a) (ρ₂ / a) α N ∧
          riemannianEDistOf g p (Ψ' (w₀ - shift)) ≤ ENNReal.ofReal (D / a)) := by
  intro shift Ψ' u'
  have hshiftRe : shift.re = Real.log a := Complex.ofReal_re (Real.log a)
  have hshiftIm : shift.im = 0 := Complex.ofReal_im (Real.log a)
  have hmap : MapsTo (fun w => w + shift)
      (almostFlatLogRegion (ρ₁ / a) (ρ₂ / a) α N) (almostFlatLogRegion ρ₁ ρ₂ α N) := by
    intro w hw
    obtain ⟨h1, h2, h3, h4⟩ := hw
    rw [Real.log_div hρ₁.ne' ha.ne'] at h1
    rw [Real.log_div hρ₂.ne' ha.ne'] at h2
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Complex.add_re, hshiftRe]; linarith
    · simp only [Complex.add_re, hshiftRe]; linarith
    · simp only [Complex.add_im, hshiftIm, add_zero]; exact h3
    · simp only [Complex.add_im, hshiftIm, add_zero]; exact h4
  have hlogEq : ∀ w : ℂ, a⁻¹ • logarithmicGraph u (w + shift) = logarithmicGraph u' w := by
    intro w
    have hexp : Complex.exp (w + shift) = (a : ℂ) * Complex.exp w := by
      rw [Complex.exp_add, show shift = (Real.log a : ℂ) from rfl, ← Complex.ofReal_exp,
        Real.exp_log ha, mul_comm]
    ext i
    fin_cases i
    · change a⁻¹ * (Complex.exp (w + shift)).re = (Complex.exp w).re
      rw [hexp]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact inv_mul_cancel_left₀ ha.ne' _
    · change a⁻¹ * (Complex.exp (w + shift)).im = (Complex.exp w).im
      rw [hexp]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact inv_mul_cancel_left₀ ha.ne' _
    · rfl
  have hcurvEq : ∀ q : M, surfaceCurvatureScale (fun x => a • Y x) q =
      surfaceCurvatureScale Y q / a := by
    intro q
    have hZ : (fun x => a • Y x) = fun x => a • (Y x - 0) := by funext x; simp
    rw [hZ]
    exact positive_surface_dilation_curvature regular minimal ha 0 q
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨graph.orthogonal, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact graph.continuous.comp (continuous_id.add continuous_const).continuousOn hmap
    · intro w hw
      have hg := graph.graph (w + shift) (hmap hw)
      have hscale : a⁻¹ • T (a • Y (Ψ' w)) = T (Y (Ψ' w)) := by
        rw [map_smul, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
      rw [← hscale, ← hlogEq w]
      exact congrArg (fun v => a⁻¹ • v) hg
    · intro w hw
      exact contDiffAt_const.mul ((graph.smooth (w + shift) (hmap hw)).comp w
        (contDiffAt_id.add contDiffAt_const))
    · intro w hw
      have hmin0 := graph.minimal (w + shift) (hmap hw)
      have hminShift : coordinateMeanCurvature (fun z => logarithmicGraph u (z + shift)) w = 0 := by
        rw [cm2_coordinateMeanCurvature_comp_add_right]
        exact hmin0
      have hminDil := coordinate_minimal_dilation_translation (a := a⁻¹) (inv_ne_zero ha.ne') 0 hminShift
      have hfun : (fun z => a⁻¹ • (logarithmicGraph u (z + shift) - 0)) = logarithmicGraph u' := by
        funext z
        rw [sub_zero, hlogEq z]
      rwa [hfun] at hminDil
    · intro w hw
      have hdiff : DifferentiableAt ℝ u (w + shift) :=
        (graph.smooth (w + shift) (hmap hw)).differentiableAt (by simp)
      have hdiff' : DifferentiableAt ℝ (fun z => u (z + shift)) w :=
        hdiff.comp w (differentiableAt_id.add (differentiableAt_const shift))
      have hfd : fderiv ℝ u' w = a⁻¹ • fderiv ℝ u (w + shift) := by
        change fderiv ℝ (a⁻¹ • fun z => u (z + shift)) w = a⁻¹ • fderiv ℝ u (w + shift)
        rw [fderiv_const_smul hdiff', fderiv_comp_add_right shift]
      have hgrad := graph.gradient (w + shift) (hmap hw)
      have hexp2 : Real.exp (2 * (w + shift).re) = a ^ 2 * Real.exp (2 * w.re) := by
        simp only [Complex.add_re, hshiftRe]
        rw [mul_add, Real.exp_add, show 2 * Real.log a = Real.log (a ^ 2) by rw [Real.log_pow]; ring,
          Real.exp_log (sq_pos_of_pos ha), mul_comm]
      rw [hfd]
      simp only [smul_apply, smul_eq_mul]
      rw [hexp2] at hgrad
      have hmul : (a⁻¹ * fderiv ℝ u (w + shift) 1) ^ 2 + (a⁻¹ * fderiv ℝ u (w + shift) I) ^ 2 =
          (a ^ 2)⁻¹ * (fderiv ℝ u (w + shift) 1 ^ 2 + fderiv ℝ u (w + shift) I ^ 2) := by
        field_simp [ha.ne']
      rw [hmul]
      calc (a ^ 2)⁻¹ * (fderiv ℝ u (w + shift) 1 ^ 2 + fderiv ℝ u (w + shift) I ^ 2)
          ≤ (a ^ 2)⁻¹ * (ε ^ 2 * (a ^ 2 * Real.exp (2 * w.re))) :=
            mul_le_mul_of_nonneg_left hgrad (by positivity)
        _ = ε ^ 2 * Real.exp (2 * w.re) := by field_simp [ha.ne']
    · intro w hw
      have hcurv := graph.curvature (w + shift) (hmap hw)
      rw [hcurvEq] at hcurv
      have hexp : Real.exp (w + shift).re = a * Real.exp w.re := by
        simp only [Complex.add_re, hshiftRe, Real.exp_add, Real.exp_log ha, mul_comm]
      rw [hexp] at hcurv
      have hsimp : Real.sqrt 2 * (surfaceCurvatureScale Y (Ψ (w + shift)) / a) * (a * Real.exp w.re) =
          Real.sqrt 2 * surfaceCurvatureScale Y (Ψ' w) * Real.exp w.re := by
        dsimp only [Ψ']
        field_simp [ha.ne']
      rwa [hsimp] at hcurv
  · intro hinj w₁ hw₁ w₂ hw₂ heq
    have hsum := hinj (hmap hw₁) (hmap hw₂) heq
    exact add_right_cancel hsum
  · intro p D w₀ hw₀ hdist
    have hw₀' : w₀ - shift ∈ almostFlatLogRegion (ρ₁ / a) (ρ₂ / a) α N := by
      obtain ⟨h1, h2, h3, h4⟩ := hw₀
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Real.log_div hρ₁.ne' ha.ne']; simp only [Complex.sub_re, hshiftRe]; linarith
      · rw [Real.log_div hρ₂.ne' ha.ne']; simp only [Complex.sub_re, hshiftRe]; linarith
      · simp only [Complex.sub_im, hshiftIm, sub_zero]; exact h3
      · simp only [Complex.sub_im, hshiftIm, sub_zero]; exact h4
    refine ⟨hw₀', ?_⟩
    have hΨeq : Ψ' (w₀ - shift) = Ψ w₀ := by simp only [Ψ', sub_add_cancel]
    rw [hΨeq]
    rw [cm2_edistOf_scale_sq g ha] at hdist
    have hD : ENNReal.ofReal D = ENNReal.ofReal a * ENNReal.ofReal (D / a) := by
      rw [← ENNReal.ofReal_mul ha.le, mul_div_cancel₀ D ha.ne']
    rw [hD] at hdist
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top).mp hdist

/-! ### Step 3 (CM II (4.3)): Boundary length lower bound from Corollary 1.18 -/

/-- Radius threshold `R₀(a₀) ≥ 1` for CM II `(4.3)`. -/
def cm2Thm04Step3Radius (a₀ : ℝ) : ℝ :=
  max 1 (4 * Real.sqrt (2 * lemma110AssemblyCorollaryConstant 3072 (4 * max a₀ 0)) + 1)

theorem cm2Thm04Step3Radius_ge_one (a₀ : ℝ) : 1 ≤ cm2Thm04Step3Radius a₀ :=
  le_max_left _ _

/-- **Step 3 (CM II `(4.3)`)**: if `|A|²(p) = 1` (i.e. `surfaceCurvatureScale Y p ^ 2 = 1 / 2`)
on an embedded minimal disk `M ≃ₜ ℂ`, then for every `R₃ ≥ cm2Thm04Step3Radius a₀` with compact
`B̄_{3 R₃}(p)`:
`a₀ * R₃ ≤ (R₃ / 4) * exponentialDiskPotential g p (R₃ / 2) ≤ Length(∂B_{R₃})`. -/
theorem cm2_thm04_step3_length_lower
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (embedded : Function.Injective Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (hM : M ≃ₜ ℂ)
    (p : M) (hcurv0 : surfaceCurvatureScale Y p ^ 2 = 1 / 2)
    {a₀ R₃ : ℝ} (hR₃ : cm2Thm04Step3Radius a₀ ≤ R₃)
    (compactP : IsCompact {q | riemannianEDistOf g p q ≤ ENNReal.ofReal (4 * R₃)}) :
    a₀ * R₃ ≤ (R₃ / 4) * exponentialDiskPotential g p (R₃ / 2) ∧
      (R₃ / 4) * exponentialDiskPotential g p (R₃ / 2) ≤
        polarLength (signedPolarDensity (hadamardMetricCoefficients g p)) R₃ := by
  have hR₃1 : 1 ≤ R₃ := (cm2Thm04Step3Radius_ge_one a₀).trans hR₃
  have hR₃pos : 0 < R₃ := by linarith
  have nonpos := minimal_nonpos_curv_sectional g smoothY isometric regular minimal
  have domain4 : ∀ z ∈ ball (0 : ℂ) (4 * R₃), normalFrame g p z ∈ expDomain g p :=
    fun z hz => framed_exp_domain_of_compact_distance_ball g p compactP hz
  have hnormal : IsNormalIntrinsicBall g p (4 * R₃) :=
    minimal_nonpos_curv_disk_normal_ball_of_plane g smoothY isometric regular minimal p le_rfl
      compactP isOpen_univ ((Homeomorph.Set.univ M).trans hM) (subset_univ _)
  -- Step 3a: `4 * max a₀ 0 ≤ exponentialDiskPotential g p (R₃ / 2)` by Corollary 1.18
  have hPlower : 4 * max a₀ 0 ≤ exponentialDiskPotential g p (R₃ / 2) := by
    by_contra hlt
    have hlt' : exponentialDiskPotential g p (R₃ / 2) < 4 * max a₀ 0 := not_le.mp hlt
    have hPotEq := exponential_disk_potential_eq_mass g p (r := R₃ / 2) (by positivity)
      (fun z hz => domain4 z (ball_subset_ball (by linarith) hz)) nonpos
      (hnormal.injective.mono (ball_subset_ball (by linarith)))
    have hImgEq : framedExpMap g p '' ball (0 : ℂ) (R₃ / 2) =
        {q | riemannianEDistOf g p q < ENNReal.ofReal (R₃ / 2)} := by
      ext q
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hz4 : z ∈ ball (0 : ℂ) (4 * R₃) := ball_subset_ball (by linarith) hz
        rw [mem_ofPred_eq, hnormal.distance z hz4]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (mem_ball_zero_iff.mp hz)
      · intro hq
        have hq' : riemannianEDistOf g p q < ENNReal.ofReal (R₃ / 2) := hq
        have hq4 : riemannianEDistOf g p q < ENNReal.ofReal (4 * R₃) :=
          lt_of_lt_of_le hq' (ENNReal.ofReal_le_ofReal (by linarith))
        obtain ⟨z, hz4, rfl⟩ := hnormal.surjective q hq4
        refine ⟨z, ?_, rfl⟩
        rw [hnormal.distance z hz4] at hq'
        exact mem_ball_zero_iff.mpr ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hq')
    rw [hImgEq] at hPotEq
    have hmass : (∫ x in {x | riemannianEDistOf g p x < ENNReal.ofReal (2 * (R₃ / 4))},
        -2 * surfaceGaussianCurvature g x ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) ≤
        4 * max a₀ 0 := by
      rw [show 2 * (R₃ / 4) = R₃ / 2 by ring, ← hPotEq]
      exact hlt'.le
    have hcomp4 : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (4 * (R₃ / 4))} :=
      compactP.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g p (by positivity))
        fun x hx => hx.trans (ENNReal.ofReal_le_ofReal (by linarith))
    have hcor := minimal_nonpos_curv_disk_corollary_one_eighteen_global_plane g smoothY isometric
      embedded regular minimal hM (C_I := 4 * max a₀ 0) (by positivity) p (s := R₃ / 4)
      (by positivity) hcomp4 hmass p (by rw [riemannianEDistOf_self]; exact ENNReal.ofReal_pos.mpr (by positivity))
    rw [hcurv0] at hcor
    have hRbound : 4 * Real.sqrt (2 * lemma110AssemblyCorollaryConstant 3072 (4 * max a₀ 0)) + 1 ≤ R₃ :=
      (le_max_right _ _).trans hR₃
    have hsq : 2 * lemma110AssemblyCorollaryConstant 3072 (4 * max a₀ 0) < (R₃ / 4) ^ 2 := by
      have hlt_s : Real.sqrt (2 * lemma110AssemblyCorollaryConstant 3072 (4 * max a₀ 0)) < R₃ / 4 := by
        linarith
      have hsq_lt := pow_lt_pow_left₀ hlt_s (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
      rcases le_or_gt 0 (2 * lemma110AssemblyCorollaryConstant 3072 (4 * max a₀ 0)) with hnn | hneg
      · rwa [Real.sq_sqrt hnn] at hsq_lt
      · exact hneg.trans (sq_pos_of_pos (by positivity))
    have hdiv : lemma110AssemblyCorollaryConstant 3072 (4 * max a₀ 0) / (R₃ / 4) ^ 2 < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    linarith
  -- Step 3b: `(R₃ / 4) * P(R₃ / 2) ≤ Length(∂B_{R₃})` from `exponential_polar_length_formula`
  have hlen : (R₃ / 4) * exponentialDiskPotential g p (R₃ / 2) ≤
      polarLength (signedPolarDensity (hadamardMetricCoefficients g p)) R₃ := by
    have hdom : ∀ z ∈ ball (0 : ℂ) (3 * (4 / 3 * R₃)), normalFrame g p z ∈ expDomain g p :=
      fun z hz => domain4 z (by rwa [show 3 * (4 / 3 * R₃) = 4 * R₃ by ring] at hz)
    have hform := exponential_polar_length_formula g p (R := 4 / 3 * R₃) (r := R₃)
      (by positivity) hR₃pos.le (by linarith) hdom nonpos
    have hmono := exponentialDiskPotential_monotoneOn g p (R := 4 / 3 * R₃) (by positivity) hdom nonpos
    have hPnn : ∀ t ∈ Icc (0 : ℝ) R₃, 0 ≤ exponentialDiskPotential g p t := by
      intro t ht
      have h0 : exponentialDiskPotential g p 0 = 0 := by
        simp [exponentialDiskPotential, polarDiskPotential]
      rw [← h0]
      exact hmono ⟨le_rfl, by positivity⟩ ⟨ht.1, by linarith [ht.2]⟩ ht.1
    have hInt1 : IntervalIntegrable (exponentialDiskPotential g p) volume 0 (R₃ / 2) :=
      (hmono.mono (by rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ R₃ / 2)]; intro t ht; exact ⟨ht.1, by linarith [ht.2]⟩)).intervalIntegrable
    have hInt2 : IntervalIntegrable (exponentialDiskPotential g p) volume (R₃ / 2) R₃ :=
      (hmono.mono (by rw [uIcc_of_le (by linarith : R₃ / 2 ≤ R₃)]; intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)).intervalIntegrable
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2
    have hfirst : 0 ≤ ∫ t in (0 : ℝ)..(R₃ / 2), exponentialDiskPotential g p t :=
      intervalIntegral.integral_nonneg (by positivity) fun t ht => hPnn t ⟨ht.1, by linarith [ht.2]⟩
    have hsecond : (R₃ / 2) * exponentialDiskPotential g p (R₃ / 2) ≤
        ∫ t in (R₃ / 2)..R₃, exponentialDiskPotential g p t := by
      have hle := intervalIntegral.integral_mono_on (by linarith : R₃ / 2 ≤ R₃)
        intervalIntegrable_const hInt2 fun t ht =>
          hmono ⟨by positivity, by linarith⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩ ht.1
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      linarith
    have hpi : 0 ≤ 2 * Real.pi * R₃ := by positivity
    rw [hform]
    linarith
  exact ⟨by have hle : a₀ ≤ max a₀ 0 := le_max_left _ _; nlinarith, hlen⟩

/-! ### Step 4 (CM II (4.4)): Area-by-length bound and Corollary 3.5 doubling -/

/-- From convexity of `L(r)` (`polar_iterated_potential_le_length`) and the area identity
(`exponential_polar_area_formula`), `Area(D_R) ≤ R * Length(∂D_R) / 2`. -/
theorem cm2_exponential_area_le_half_radius_length
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (p : M)
    {R_ext R : ℝ} (hRext : 0 < R_ext) (hR0 : 0 ≤ R) (hRlt : R < R_ext)
    (domain : ∀ z ∈ ball (0 : ℂ) (3 * R_ext), normalFrame g p z ∈ expDomain g p)
    (nonpositive : ∀ (x : M) (v Y : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Y Y) v ≤ 0) :
    (∫ z in ball (0 : ℂ) R, metricCartesianAreaDensity (hadamardMetricCoefficients g p) z) ≤
      R * polarLength (signedPolarDensity (hadamardMetricCoefficients g p)) R / 2 := by
  let b := radialMetricExtension (hadamardMetricCoefficients g p) R_ext
  obtain ⟨smoothB, symmB, posB, gaussB, originB⟩ :=
    exponential_radial_extension_data g p hRext domain nonpositive
  let V : ℂ → ℝ := fun w => max (-2 * coefficientSectional b w 1 I) 0
  have hcontV : Continuous V :=
    ((planar_coefficientSectional_continuous smoothB symmB posB).const_mul (-2)).max continuous_const
  have hVnn : ∀ w, 0 ≤ V w := fun w => le_max_right _ _
  have hVeq : ∀ w ∈ ball (0 : ℂ) R_ext,
      V w = -2 * coefficientSectional (hadamardMetricCoefficients g p) w 1 I := by
    intro w hw
    have germ := exponential_radial_extension_germ g p hRext hw
    dsimp only [V]
    rw [coefficientSectional_germ germ 1 I]
    exact max_eq_left (mul_nonneg_of_nonpos_of_nonpos (by norm_num)
      (finite_exponential_gaussian_nonpositive g p isOpen_ball domain nonpositive
        (ball_subset_ball (by linarith) hw)))
  -- Use `polar_length_convexOn` on `[0, R]` directly via the radial extension
  have hjac : ∀ z : ℂ, 0 < z.re →
      (-2 * coefficientSectional b (polarCartesian z) 1 I) * signedPolarDensity b z =
        2 * radialPartial (radialPartial (signedPolarDensity b)) z :=
    gauss_metric_jacobi smoothB symmB posB gaussB originB
  have hSameLen : ∀ r ∈ Icc (0 : ℝ) R,
      polarLength (signedPolarDensity b) r =
        polarLength (signedPolarDensity (hadamardMetricCoefficients g p)) r := by
    intro r hr
    apply intervalIntegral.integral_congr
    intro θ _
    have hre : |(polarParameterCLM (r, θ)).re| < R_ext := by
      simp [abs_of_nonneg hr.1]; linarith [hr.2]
    exact (radialMetricExtension_density_germ _ hRext hre).eq_of_nhds
  have hSameArea : (∫ z in ball (0 : ℂ) R, metricCartesianAreaDensity b z) =
      ∫ z in ball (0 : ℂ) R, metricCartesianAreaDensity (hadamardMetricCoefficients g p) z := by
    apply setIntegral_congr_fun measurableSet_ball
    intro w hw
    unfold metricCartesianAreaDensity
    dsimp only [b]
    rw [(exponential_radial_extension_germ g p hRext (ball_subset_ball hRlt.le hw)).eq_of_nhds]
  rw [← hSameArea, metric_disk_area_eq_integral_polar_length smoothB.continuous symmB gaussB originB hR0,
    ← hSameLen R ⟨hR0, le_rfl⟩]
  rcases hR0.eq_or_lt with rfl | hRpos
  · simp
  -- Show `r ↦ polarLength (signedPolarDensity b) r` is convex on `[0, R]`
  have hcontK : Continuous (fun w => -2 * coefficientSectional b w 1 I) :=
    (planar_coefficientSectional_continuous smoothB symmB posB).const_mul (-2)
  obtain ⟨hfirst, _, _, _, _⟩ := polarLength_second_derivative_data
    (signedPolarDensity_smooth smoothB posB) (signedPolarDensity_axis b)
    (signedPolarDensity_radial_derivative_at_origin smoothB posB originB)
  have hPmono : MonotoneOn (polarDiskPotential b (fun w => -2 * coefficientSectional b w 1 I))
      (Icc 0 R) := by
    intro r hr s hs hrs
    have heq : ∀ t ∈ Icc (0 : ℝ) R,
        polarDiskPotential b (fun w => -2 * coefficientSectional b w 1 I) t =
          exponentialDiskPotential g p t := by
      intro t ht
      exact exponential_radial_extension_potential g p hRext (ht.2.trans hRlt.le) (W := fun _ k => -2 * k)
    rw [heq r hr, heq s hs]
    exact exponentialDiskPotential_monotoneOn g p hRext domain nonpositive
      ⟨hr.1, hr.2.trans_lt hRlt⟩ ⟨hs.1, hs.2.trans_lt hRlt⟩ hrs
  have hconv : ConvexOn ℝ (Icc 0 R) (polarLength (signedPolarDensity b)) := by
    apply MonotoneOn.convexOn_of_deriv (convex_Icc 0 R)
    · exact (polarLength_smooth (signedPolarDensity_smooth smoothB posB)).continuous.continuousOn
    · exact fun r _ => (hfirst r).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro r hr s hs order
      rw [(hfirst r).deriv, (hfirst s).deriv,
        polar_length_radial_derivative_gauss_bonnet smoothB symmB posB gaussB originB hcontK hjac hr.1.le,
        polar_length_radial_derivative_gauss_bonnet smoothB symmB posB gaussB originB hcontK hjac hs.1.le]
      have := hPmono (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self hs) order
      linarith
  have hchord : ∀ τ ∈ Icc (0 : ℝ) R,
      polarLength (signedPolarDensity b) τ ≤ τ / R * polarLength (signedPolarDensity b) R := by
    intro τ hτ
    have w1 : (0 : ℝ) ≤ 1 - τ / R := by rw [sub_nonneg, div_le_one hRpos]; exact hτ.2
    have w2 : (0 : ℝ) ≤ τ / R := div_nonneg hτ.1 hR0
    have hw := hconv.2 ⟨le_rfl, hR0⟩ ⟨hR0, le_rfl⟩ w1 w2 (by ring)
    have hpt : (1 - τ / R) • (0 : ℝ) + (τ / R) • R = τ := by
      rw [smul_eq_mul, smul_eq_mul]; field_simp [hRpos.ne']; ring
    rw [hpt, smul_eq_mul, smul_eq_mul, polarLength_initial (signedPolarDensity_axis b)] at hw
    linarith
  have hleft : IntervalIntegrable (polarLength (signedPolarDensity b)) volume 0 R :=
    (polarLength_smooth (signedPolarDensity_smooth smoothB posB)).continuous.intervalIntegrable 0 R
  have hright : IntervalIntegrable (fun τ : ℝ => τ / R * polarLength (signedPolarDensity b) R) volume 0 R :=
    ((continuous_id.div_const R).mul continuous_const).intervalIntegrable 0 R
  have hint := intervalIntegral.integral_mono_on hR0 hleft hright hchord
  have heval : (∫ τ in (0 : ℝ)..R, τ / R * polarLength (signedPolarDensity b) R) =
      R * polarLength (signedPolarDensity b) R / 2 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div, integral_id]
    field_simp [hRpos.ne']
    ring
  linarith

/-- **Step 4 (CM II `(4.4)`)**: given `R₀ ≥ 1` and `q : ℕ`, there exists `R₂ ≥ R₀` (depending
only on `R₀` and `q`) such that every embedded minimal disk `M ≃ₜ ℂ` with `|A|² ≤ 4` on
`B̄_{R₂ + 1/2}(Y p)` admits `R₃ ∈ [R₀, R₂ / (2 · 4^q)]` satisfying
`P(3 R₃) + (4^q)⁻¹⁰ P(2 · 4^q R₃) ≤ (20 · 4¹⁰) / (2 R₃) * Length(∂B_{R₃})`. -/
theorem cm2_thm04_step4_doubling {R₀ : ℝ} (hR₀ : 1 ≤ R₀) (q : ℕ) :
    ∃ R₂ : ℝ, R₀ ≤ R₂ ∧
      ∀ (M : Type*) [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
        [IsManifold 𝓘(ℂ,ℂ) ω M] [T2Space M] [SigmaCompactSpace M]
        [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]
        (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (Y : M → Fin 3 → ℝ)
        (N : M → SurfaceEuclideanSpace) (p : M),
        IsEmbedding Y →
        ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y →
        (∀ (x : M) (v w : TangentSpace 𝓘(ℝ,ℂ) x),
          ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x v,
            mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x w⟫ =
            g.inner x v w) →
        (∀ x, RegularImmersionChart Y (chartAt ℂ x)) →
        (∀ x, coordinateMeanCurvature (Y ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x) = 0) →
        (∀ x : M, ∀ y ∈ (chartAt ℂ x).target,
          ConformalCoordinateDerivatives (Y ∘ (chartAt ℂ x).symm) y) →
        (M ≃ₜ ℂ) →
        Continuous N → (∀ x, ‖N x‖ = 1) →
        (∀ x v, ⟪coordinateToEuclidean
          (fderiv ℝ (Y ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x) v), N x⟫ = 0) →
        IsClosed (range Y ∩ closedBall (Y p) (R₂ + 1 / 2)) →
        (∀ x, dist (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y p)) ≤ R₂ + 1 / 2 →
          -2 * surfaceGaussianCurvature g x ≤ 4) →
        IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (3 * R₂)} →
        ∃ R₃ ∈ Icc R₀ (R₂ / (2 * 4 ^ q)),
          exponentialDiskPotential g p (3 * R₃) +
            ((4 : ℝ) ^ q)⁻¹ ^ 10 * exponentialDiskPotential g p (2 * 4 ^ q * R₃) ≤
          (20 * 4 ^ 10) / (2 * R₃) *
            polarLength (signedPolarDensity (hadamardMetricCoefficients g p)) R₃ := by
  obtain ⟨R₂, hR₂, hcor⟩ := cm2_corollary_3_5_disk_unconditional hR₀ q
  refine ⟨R₂, hR₂, ?_⟩
  intro M _ _ _ _ _ _ _ _ g Y N p embedded smoothY isometric regular minimal conformalAtlas T
    continuousN unit perpendicular proper curvatureG compactP
  obtain ⟨R₃, hR₃mem, hdoub⟩ := hcor M g Y N p embedded smoothY isometric regular minimal
    conformalAtlas T continuousN unit perpendicular proper curvatureG compactP
  refine ⟨R₃, hR₃mem, ?_⟩
  have hR₃pos : 0 < R₃ := by linarith [hR₀, hR₃mem.1]
  have hpow : (1 : ℝ) ≤ 4 ^ q := one_le_pow₀ (by norm_num)
  have hR₃lt : R₃ < R₂ := by
    have h2 : R₃ ≤ R₂ / (2 * 4 ^ q) := hR₃mem.2
    have hmul : R₃ * (2 * 4 ^ q) ≤ R₂ := (le_div_iff₀ (by positivity)).mp h2
    nlinarith
  have nonpos := minimal_nonpos_curv_sectional g smoothY isometric regular minimal
  have domainR₂ : ∀ z ∈ ball (0 : ℂ) (3 * R₂), normalFrame g p z ∈ expDomain g p :=
    fun z hz => framed_exp_domain_of_compact_distance_ball g p compactP hz
  have harea := cm2_exponential_area_le_half_radius_length g p (R_ext := R₂) (R := R₃)
    (by linarith) hR₃pos.le hR₃lt domainR₂ nonpos
  have hcoeff : 0 ≤ (20 * 4 ^ 10 : ℝ) / R₃ ^ 2 := by positivity
  calc exponentialDiskPotential g p (3 * R₃) +
        ((4 : ℝ) ^ q)⁻¹ ^ 10 * exponentialDiskPotential g p (2 * 4 ^ q * R₃)
      ≤ 20 * 4 ^ 10 / R₃ ^ 2 *
          ∫ z in ball (0 : ℂ) R₃, metricCartesianAreaDensity (hadamardMetricCoefficients g p) z := hdoub
    _ ≤ 20 * 4 ^ 10 / R₃ ^ 2 *
          (R₃ * polarLength (signedPolarDensity (hadamardMetricCoefficients g p)) R₃ / 2) :=
        mul_le_mul_of_nonneg_left harea hcoeff
    _ = (20 * 4 ^ 10) / (2 * R₃) *
          polarLength (signedPolarDensity (hadamardMetricCoefficients g p)) R₃ := by
        field_simp [hR₃pos.ne']

end CM2Thm04Scaling
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm2_coordinateMeanCurvature_comp_add_right
#print axioms TwoAxisHelicoid.cm2_conformalAtlas_positive_dilation
#print axioms TwoAxisHelicoid.cm2_edistOf_scale_sq
#print axioms TwoAxisHelicoid.cm2_compact_ball_scale
#print axioms TwoAxisHelicoid.cm2_proper_ball_scale
#print axioms TwoAxisHelicoid.cm2_almostFlatMultigraph_rescale
#print axioms TwoAxisHelicoid.cm2_thm04_step3_length_lower
#print axioms TwoAxisHelicoid.cm2_exponential_area_le_half_radius_length
#print axioms TwoAxisHelicoid.cm2_thm04_step4_doubling

