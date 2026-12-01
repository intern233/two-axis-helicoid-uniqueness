import TwoAxisHelicoid.CM2Thm04Scaling
import TwoAxisHelicoid.CM2Thm04Step9
import TwoAxisHelicoid.CM2Thm04SectorGraph

/-!
# CM II Theorem 0.4: existence of an `N`-valued minimal graph near a point of large curvature

Assembles all 10 steps of Colding–Minicozzi II, Theorem 0.4 (Annals 2004, pp. 10–12):

* `cm2_theorem_0_4_normalized`: normalized scale `|A|²(p) = 1` (`-2 K(p) = 1`), `|A|² ≤ 4` on
  `B̄_C(0)`, returning explicit bounds `R_lo ≤ Rbar ≤ R_hi < C / ω` together with an injective
  `N`-valued `AlmostFlatMultigraph` over `D_{ω Rbar} \ D_{Rbar}` with gradient `≤ ε`, `|A| ≤ ε / r`,
  and `∃ w₀, dist_Σ(p, Ψ w₀) ≤ 4 Rbar`.
* `cm2_theorem_0_4`: full scale-invariant CM II Theorem 0.4 for arbitrary `r₀ > 0` with
  `|A|²(p) = C² r₀⁻²` and `|A|² ≤ 4 C² r₀⁻²` on `B̄_{r₀}(0)`, producing `Rbar ∈ (0, r₀ / ω₁)`
  (and `R_lo / C * r₀ ≤ Rbar ≤ R_hi / C * r₀`) and the rescaled injective `AlmostFlatMultigraph`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
section CM2Thm04Assembly

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal NNReal TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ### Elementary helper lemmas -/

private theorem cm2_nat_le_four_pow (k : ℕ) : (k : ℝ) ≤ (4 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast
    rw [pow_succ]
    have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    linarith

private theorem cm2_almostFlatMultigraph_mono {P : Type*} [TopologicalSpace P]
    {X : P → Fin 3 → ℝ} {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ : ℂ → P} {u : ℂ → ℝ} {ρ₁ ρ₂ ρ₁' ρ₂' α : ℝ} {N : ℕ} {ε ε' : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₁' : ρ₁ ≤ ρ₁') (hρ₂' : 0 < ρ₂') (hρ₂ : ρ₂' ≤ ρ₂)
    (hε : 0 ≤ ε) (hε' : ε ≤ ε')
    (graph : AlmostFlatMultigraph X κ T Ψ u ρ₁ ρ₂ α N ε) :
    AlmostFlatMultigraph X κ T Ψ u ρ₁' ρ₂' α N ε' ∧
      almostFlatLogRegion ρ₁' ρ₂' α N ⊆ almostFlatLogRegion ρ₁ ρ₂ α N := by
  have hsub : almostFlatLogRegion ρ₁' ρ₂' α N ⊆ almostFlatLogRegion ρ₁ ρ₂ α N := by
    intro w hw
    exact ⟨lt_of_le_of_lt (Real.log_le_log hρ₁ hρ₁') hw.1,
      lt_of_lt_of_le hw.2.1 (Real.log_le_log hρ₂' hρ₂), hw.2.2.1, hw.2.2.2⟩
  refine ⟨⟨graph.orthogonal, graph.continuous.mono hsub,
    fun w hw => graph.graph w (hsub hw), fun w hw => graph.smooth w (hsub hw),
    fun w hw => graph.minimal w (hsub hw), fun w hw => ?_, fun w hw => ?_⟩, hsub⟩
  · have hg := graph.gradient w (hsub hw)
    have hsq : ε ^ 2 ≤ ε' ^ 2 := pow_le_pow_left₀ hε hε' 2
    exact hg.trans (mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le)
  · exact (graph.curvature w (hsub hw)).trans hε'

/-- Shrink an `AlmostFlatMultigraph` over `(Rbar₁, ω₀ Rbar₁)` (`ω₀ ≥ 4 ω`) with a center-distance
witness `dist_g(p, Ψ w₀) < 4 Rbar₁` (`Y p = 0`) to `(Rbar, ω Rbar)` for any `ω > 1`, keeping
`w₀ ∈ almostFlatLogRegion Rbar (ω Rbar) α N`, `Rbar₁ ≤ Rbar ≤ 4 Rbar₁`, and `dist_g(p, Ψ w₀) ≤ 4 Rbar`. -/
private theorem cm2_thm04_adjust_omega
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (p : M) (hYp : Y p = 0)
    {R_ext Rbar₁ ω₁ ω₀ ε₀ ε α : ℝ} {N : ℕ}
    (hRbar₁ : 0 < Rbar₁) (h4R : 4 * Rbar₁ < 3 * R_ext)
    (hω : 1 < ω₁) (hω₀ : 4 * ω₁ ≤ ω₀) (hε₀ : 0 ≤ ε₀) (hε : ε₀ ≤ ε)
    (domain3 : ∀ z ∈ ball (0 : ℂ) (3 * R_ext), normalFrame g p z ∈ expDomain g p)
    (normal : IsNormalIntrinsicBall g p (3 * R_ext))
    {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ : ℂ → M} {u : ℂ → ℝ}
    (graph : AlmostFlatMultigraph Y (surfaceCurvatureScale Y) T Ψ u Rbar₁ (ω₀ * Rbar₁) α N ε₀)
    (hinj : InjOn Ψ (almostFlatLogRegion Rbar₁ (ω₀ * Rbar₁) α N))
    {w₀ : ℂ} (hw₀ : w₀ ∈ almostFlatLogRegion Rbar₁ (ω₀ * Rbar₁) α N)
    (hdist : riemannianEDistOf g p (Ψ w₀) < ENNReal.ofReal (4 * Rbar₁)) :
    ∃ Rbar ∈ Icc Rbar₁ (4 * Rbar₁),
      AlmostFlatMultigraph Y (surfaceCurvatureScale Y) T Ψ u Rbar (ω₁ * Rbar) α N ε ∧
      InjOn Ψ (almostFlatLogRegion Rbar (ω₁ * Rbar) α N) ∧
      w₀ ∈ almostFlatLogRegion Rbar (ω₁ * Rbar) α N ∧
      riemannianEDistOf g p (Ψ w₀) ≤ ENNReal.ofReal (4 * Rbar) := by
  have hexp_gt : Rbar₁ < Real.exp w₀.re := by
    have := Real.exp_lt_exp.mpr hw₀.1
    rwa [Real.exp_log hRbar₁] at this
  have hexp_lt : Real.exp w₀.re < 4 * Rbar₁ := by
    have hlt3 : riemannianEDistOf g p (Ψ w₀) < ENNReal.ofReal (3 * R_ext) :=
      lt_of_lt_of_le hdist (ENNReal.ofReal_le_ofReal h4R.le)
    obtain ⟨z, hz3, hzeq⟩ := normal.surjective (Ψ w₀) hlt3
    have hznorm : ‖z‖ < 4 * Rbar₁ := by
      have hd := hdist
      rw [← hzeq, normal.distance z hz3] at hd
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hd
    have hextr := cm2_exponential_extrinsic_dist_le g smoothY isometric p domain3 hz3
    rw [hzeq, hYp, map_zero, dist_zero_right] at hextr
    have hnormY : ‖coordinateToEuclidean (Y (Ψ w₀))‖ < 4 * Rbar₁ := lt_of_le_of_lt hextr hznorm
    have hdotEq : T (Y (Ψ w₀)) ⬝ᵥ T (Y (Ψ w₀)) = Y (Ψ w₀) ⬝ᵥ Y (Ψ w₀) := graph.orthogonal _ _
    have hnormSq : ‖coordinateToEuclidean (Y (Ψ w₀))‖ ^ 2 = Y (Ψ w₀) ⬝ᵥ Y (Ψ w₀) := by
      have h1 : ⟪coordinateToEuclidean (Y (Ψ w₀)), coordinateToEuclidean (Y (Ψ w₀))⟫ =
          ‖coordinateToEuclidean (Y (Ψ w₀))‖ ^ 2 := real_inner_self_eq_norm_sq _
      rw [← h1, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, star_trivial]
    have hlogDot : logarithmicGraph u w₀ ⬝ᵥ logarithmicGraph u w₀ =
        (Real.exp w₀.re) ^ 2 + u w₀ ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_three, logarithmicGraph, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      have hre : (Complex.exp w₀).re = Real.exp w₀.re * Real.cos w₀.im := Complex.exp_re w₀
      have him : (Complex.exp w₀).im = Real.exp w₀.re * Real.sin w₀.im := Complex.exp_im w₀
      rw [hre, him]
      have hcs := Real.cos_sq_add_sin_sq w₀.im
      nlinarith
    have hsq_le : (Real.exp w₀.re) ^ 2 ≤ ‖coordinateToEuclidean (Y (Ψ w₀))‖ ^ 2 := by
      rw [hnormSq, ← hdotEq, graph.graph w₀ hw₀, hlogDot]
      linarith [sq_nonneg (u w₀)]
    have hle : Real.exp w₀.re ≤ ‖coordinateToEuclidean (Y (Ψ w₀))‖ :=
      (sq_le_sq₀ (Real.exp_pos _).le (norm_nonneg _)).mp hsq_le
    linarith
  by_cases hcase : Real.exp w₀.re < ω₁ * Rbar₁
  · obtain ⟨hG, hsub⟩ := cm2_almostFlatMultigraph_mono hRbar₁ le_rfl (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith : ω₁ ≤ ω₀) hRbar₁.le) hε₀ hε graph
    refine ⟨Rbar₁, ⟨le_rfl, by linarith⟩, hG, hinj.mono hsub, ?_, le_of_lt hdist⟩
    refine ⟨hw₀.1, ?_, hw₀.2.2.1, hw₀.2.2.2⟩
    have := Real.log_lt_log (Real.exp_pos _) hcase
    rwa [Real.log_exp] at this
  · push Not at hcase
    have hsqPos : 0 < Real.sqrt ω₁ := Real.sqrt_pos.mpr (by linarith)
    have hsqGt1 : 1 < Real.sqrt ω₁ := by
      rw [Real.lt_sqrt zero_le_one]; linarith
    have hsqSq : Real.sqrt ω₁ ^ 2 = ω₁ := Real.sq_sqrt (by linarith)
    set Rbar : ℝ := Real.exp w₀.re / Real.sqrt ω₁ with hRbardef
    have hRbar_ge : Rbar₁ ≤ Rbar := by
      rw [hRbardef, le_div_iff₀ hsqPos]
      have h1 : Rbar₁ * Real.sqrt ω₁ ≤ Rbar₁ * ω₁ := by
        have : Real.sqrt ω₁ ≤ ω₁ := by nlinarith
        exact mul_le_mul_of_nonneg_left this hRbar₁.le
      linarith
    have hRbar_le : Rbar ≤ 4 * Rbar₁ := by
      rw [hRbardef, div_le_iff₀ hsqPos]
      have h1 : 4 * Rbar₁ ≤ 4 * Rbar₁ * Real.sqrt ω₁ := by nlinarith
      linarith
    have hRbarpos : 0 < Rbar := lt_of_lt_of_le hRbar₁ hRbar_ge
    have hωRbar_eq : ω₁ * Rbar = Real.sqrt ω₁ * Real.exp w₀.re := by
      rw [hRbardef, mul_div_assoc', div_eq_iff hsqPos.ne']
      calc ω₁ * Real.exp w₀.re = Real.sqrt ω₁ ^ 2 * Real.exp w₀.re := by rw [hsqSq]
        _ = Real.sqrt ω₁ * Real.exp w₀.re * Real.sqrt ω₁ := by ring
    have hωRbar_le : ω₁ * Rbar ≤ ω₀ * Rbar₁ := by
      rw [hωRbar_eq]
      have h1 : Real.sqrt ω₁ * Real.exp w₀.re ≤ ω₁ * (4 * Rbar₁) := by
        have hsqLe : Real.sqrt ω₁ ≤ ω₁ := by nlinarith
        exact mul_le_mul hsqLe hexp_lt.le (Real.exp_pos _).le (by linarith)
      nlinarith
    obtain ⟨hG, hsub⟩ := cm2_almostFlatMultigraph_mono hRbar₁ hRbar_ge (by positivity) hωRbar_le hε₀ hε graph
    refine ⟨Rbar, ⟨hRbar_ge, hRbar_le⟩, hG, hinj.mono hsub, ?_, ?_⟩
    · refine ⟨?_, ?_, hw₀.2.2.1, hw₀.2.2.2⟩
      · have hlt : Rbar < Real.exp w₀.re := by
          rw [hRbardef, div_lt_iff₀ hsqPos]; nlinarith [Real.exp_pos w₀.re]
        have := Real.log_lt_log hRbarpos hlt
        rwa [Real.log_exp] at this
      · have hlt : Real.exp w₀.re < ω₁ * Rbar := by
          rw [hωRbar_eq]; nlinarith [Real.exp_pos w₀.re]
        have := Real.log_lt_log (Real.exp_pos _) hlt
        rwa [Real.log_exp] at this
    · exact (le_of_lt hdist).trans (ENNReal.ofReal_le_ofReal (by linarith))

/-! ### Normalized CM II Theorem 0.4 (`|A|²(p) = 1`, `|A|² ≤ 4` on `B̄_C(0)`) -/

/-- **CM II Theorem 0.4 (normalized scale `|A|²(p) = 1`)**: for every `ω > 1`, `ε > 0`, `N ≥ 1`,
there exist `C ≥ 1` and `0 < R_lo ≤ R_hi < C / ω` such that every embedded minimal topological
plane `M ≃ₜ ℂ` with `Y p = 0`, `|A|²(p) = 1`, `|A|² ≤ 4` on `B̄_C(0)`, properness on `B̄_C(0)`,
and compact `B̄_{3 C}(p)` contains an injective `N`-valued `AlmostFlatMultigraph` over
`D_{ω Rbar} \ D_{Rbar}` with `Rbar ∈ [R_lo, R_hi]`, gradient `≤ ε`, `|A| ≤ ε / r`, and
`∃ w₀ ∈ region, dist_Σ(p, Ψ w₀) ≤ 4 Rbar`. -/
theorem cm2_theorem_0_4_normalized.{v} {ω₁ ε : ℝ} {N : ℕ}
    (hω : 1 < ω₁) (hε : 0 < ε) (hN : 0 < N) :
    ∃ (C R_lo R_hi : ℝ), 1 ≤ C ∧ 0 < R_lo ∧ R_lo ≤ R_hi ∧ ω₁ * R_hi < C ∧
      ∀ (M : Type v) [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
        [IsManifold 𝓘(ℂ,ℂ) ω M] [T2Space M] [SigmaCompactSpace M]
        [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]
        (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (Y : M → Fin 3 → ℝ)
        (N_vec : M → SurfaceEuclideanSpace) (p : M),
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
        Continuous N_vec → (∀ x, ‖N_vec x‖ = 1) →
        (∀ x v, ⟪coordinateToEuclidean
          (fderiv ℝ (Y ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x) v), N_vec x⟫ = 0) →
        Y p = 0 →
        -2 * surfaceGaussianCurvature g p = 1 →
        IsClosed (range Y ∩ closedBall (Y p) C) →
        (∀ x, dist (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y p)) ≤ C →
          -2 * surfaceGaussianCurvature g x ≤ 4) →
        IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (3 * C)} →
        ∃ (Rbar : ℝ) (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (Ψ : ℂ → M) (u : ℂ → ℝ) (α : ℝ),
          Rbar ∈ Icc R_lo R_hi ∧
          AlmostFlatMultigraph Y (surfaceCurvatureScale Y) T Ψ u Rbar (ω₁ * Rbar) α N ε ∧
          InjOn Ψ (almostFlatLogRegion Rbar (ω₁ * Rbar) α N) ∧
          ∃ w₀ ∈ almostFlatLogRegion Rbar (ω₁ * Rbar) α N,
            riemannianEDistOf g p (Ψ w₀) ≤ ENNReal.ofReal (4 * Rbar) := by
  -- Step 2: Assemble all constants cleanly with zero circularity
  set C₂ : ℝ := 20 * (4 : ℝ) ^ 10 with hC₂def
  set C₀ : ℝ := 14 * C₂ + 7 with hC₀def
  set ω₀ : ℝ := max (4 * ω₁) 9 with hω₀def
  set ε₀ : ℝ := min ε (1 / 10) with hε₀def
  have hC₂pos : 0 < C₂ := by rw [hC₂def]; positivity
  have hω₀_gt8 : 8 < ω₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have h4ω_le : 4 * ω₁ ≤ ω₀ := le_max_left _ _
  have hε₀pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀le : ε₀ ≤ ε := min_le_left _ _
  obtain ⟨m₁, Ω₁, hm₁, hΩ₁, hStep10⟩ :=
    cm2_half_stable_sector_multigraph_injective.{v} (C₀ := C₀) hω₀_gt8 hε₀pos hN
  set B_hi : ℝ := 2 + 2 * Ω₁ ^ 2 * ω₀ + 1 with hBhidef
  have hBhi3 : 3 ≤ B_hi := by rw [hBhidef]; nlinarith [hΩ₁, hω₀_gt8]
  set q : ℕ := Nat.ceil (B_hi + 1) with hqdef
  set β' : ℝ := (4 : ℝ) ^ q with hβ'def
  have hβ'pos : 0 < β' := by rw [hβ'def]; positivity
  have hβ'ge : B_hi + 1 ≤ 2 * β' := by
    have h1 : B_hi + 1 ≤ (q : ℝ) := Nat.le_ceil (B_hi + 1)
    have h2 : (q : ℝ) ≤ β' := cm2_nat_le_four_pow q
    linarith
  set a₀ : ℝ := cm2Step9LengthLowerConst C₂ m₁ B_hi β' with ha₀def
  set R₀ : ℝ := cm2Thm04Step3Radius a₀ with hR₀def
  have hR₀ge1 : 1 ≤ R₀ := cm2Thm04Step3Radius_ge_one a₀
  obtain ⟨R₂, hR₂ge, hStep4⟩ := cm2_thm04_step4_doubling.{v} hR₀ge1 q
  set R_ext : ℝ := R₂ + 1 with hRextdef
  set R_lo : ℝ := 2 * Ω₁ * R₀ with hRlodef
  set R_hi : ℝ := max R_lo (4 * (Ω₁ * R₂ / β')) with hRhidef
  set C : ℝ := max (3 * R_ext) (ω₁ * R_hi + 1) with hCdef
  have hRext_pos : 0 < R_ext := by linarith
  have hRlo_pos : 0 < R_lo := by rw [hRlodef]; nlinarith [hΩ₁, hR₀ge1]
  have hRlo_le : R_lo ≤ R_hi := le_max_left _ _
  have hCge1 : 1 ≤ C := le_trans (by linarith) (le_max_left _ _)
  have hωRhi_lt : ω₁ * R_hi < C := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  refine ⟨C, R_lo, R_hi, hCge1, hRlo_pos, hRlo_le, hωRhi_lt, ?_⟩
  intro M _ _ _ _ _ _ _ _ g Y N_vec p embedded smoothY isometric regular minimal conformalAtlas
    hM continuousN unit perpendicular hYp hK0 properC curvC compactC
  have hR₂half_le : R₂ + 1 / 2 ≤ C := le_trans (by linarith) (le_max_left _ _)
  have h3Rext_le : 3 * R_ext ≤ C := le_max_left _ _
  -- Step 4: Doubling radius `R₃ ∈ [R₀, R₂ / (2 * 4^q)]`
  have hproper4 : IsClosed (range Y ∩ closedBall (Y p) (R₂ + 1 / 2)) := by
    have heq : range Y ∩ closedBall (Y p) (R₂ + 1 / 2) =
        (range Y ∩ closedBall (Y p) C) ∩ closedBall (Y p) (R₂ + 1 / 2) := by
      ext y; constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, closedBall_subset_closedBall hR₂half_le h2⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    rw [heq]; exact properC.inter isClosed_closedBall
  have hcompR₂ : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (3 * R₂)} :=
    compactC.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g p (by linarith))
      fun x hx => hx.trans (ENNReal.ofReal_le_ofReal (by linarith))
  obtain ⟨R₃, hR₃mem, hDoub⟩ := hStep4 M g Y N_vec p embedded smoothY isometric regular minimal
    conformalAtlas hM continuousN unit perpendicular hproper4
    (fun x hx => curvC x (hx.trans hR₂half_le)) hcompR₂
  have hR₃geR₀ : R₀ ≤ R₃ := hR₃mem.1
  have hR₃pos : 0 < R₃ := lt_of_lt_of_le (by linarith) hR₃geR₀
  have h2βR_le : 2 * β' * R₃ ≤ R₂ := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * β')).mp hR₃mem.2
    linarith
  have h2βR_lt : 2 * β' * R₃ < R_ext := by linarith
  -- Step 3: Boundary length lower bound `a₀ * R₃ ≤ L(R₃)`
  have hcurv0 : surfaceCurvatureScale Y p ^ 2 = 1 / 2 := by
    have hsq := minimal_nonpos_curv_scale_sq g smoothY isometric regular minimal p
    linarith
  have hcomp4R₃ : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (4 * R₃)} :=
    compactC.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g p (by positivity))
      fun x hx => hx.trans (ENNReal.ofReal_le_ofReal (by nlinarith [h2βR_le, hβ'ge, hBhi3]))
  obtain ⟨hLen1, hLen2⟩ := cm2_thm04_step3_length_lower g embedded.injective smoothY isometric
    regular minimal hM p hcurv0 hR₃geR₀ hcomp4R₃
  have hLen : a₀ * R₃ ≤ polarLength (signedPolarDensity (hadamardMetricCoefficients g p)) R₃ :=
    hLen1.trans hLen2
  -- Normal intrinsic ball on `3 * R_ext`
  have hcomp3Ext : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (3 * R_ext)} :=
    compactC.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g p (by positivity))
      fun x hx => hx.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hproper3Ext : IsClosed (range Y ∩ closedBall (Y p) (3 * R_ext)) := by
    have heq : range Y ∩ closedBall (Y p) (3 * R_ext) =
        (range Y ∩ closedBall (Y p) C) ∩ closedBall (Y p) (3 * R_ext) := by
      ext y; constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, closedBall_subset_closedBall h3Rext_le h2⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    rw [heq]; exact properC.inter isClosed_closedBall
  have hnormal3Ext : IsNormalIntrinsicBall g p (3 * R_ext) :=
    minimal_nonpos_curv_disk_normal_ball_of_plane g smoothY isometric regular minimal p le_rfl
      hcomp3Ext isOpen_univ ((Homeomorph.Set.univ M).trans hM) (subset_univ _)
  -- Steps 5–9: `½`-stable open set `U` and subsector `[θ₁, θ₂]`
  obtain ⟨U, θ₁, θ₂, hθ₁ltθ₂, hwidth, hUhalf, hArcEq, hTurn, hTube⟩ :=
    cm2_thm04_step5_to_step9 g embedded smoothY isometric regular minimal conformalAtlas hM
      continuousN unit perpendicular p hRext_pos hR₃pos hC₂pos hBhi3 hβ'ge h2βR_lt hm₁
      hcomp3Ext hproper3Ext hnormal3Ext hLen hDoub
  -- Step 10: Injective CM I Corollary II.1.34 (= CM II Corollary 4.2) at `r₁ = 2 * R₃`
  set r₁ : ℝ := 2 * R₃ with hr₁def
  have hr₁pos : 0 < r₁ := by positivity
  have hrad_le : 2 * r₁ + Ω₁ ^ 2 * ω₀ * r₁ ≤ 3 * R_ext := by
    have h1 : 2 * r₁ + Ω₁ ^ 2 * ω₀ * r₁ = (B_hi + 1) * R₃ := by rw [hr₁def, hBhidef]; ring
    rw [h1]
    have h2 : (B_hi + 1) * R₃ ≤ 2 * β' * R₃ := mul_le_mul_of_nonneg_right hβ'ge hR₃pos.le
    linarith
  have hcomp10 : IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (2 * r₁ + Ω₁ ^ 2 * ω₀ * r₁)} :=
    hcomp3Ext.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g p (by positivity))
      fun x hx => hx.trans (ENNReal.ofReal_le_ofReal hrad_le)
  have hnormal10 : IsNormalIntrinsicBall g p (2 * r₁ + Ω₁ ^ 2 * ω₀ * r₁) :=
    hnormal3Ext.mono hrad_le
  have nonpos := minimal_nonpos_curv_sectional g smoothY isometric regular minimal
  have hTube10 : ∀ r ∈ Icc r₁ (r₁ + Ω₁ ^ 2 * ω₀ * r₁), ∀ θ ∈ Icc θ₁ θ₂,
      {x | riemannianEDistOf g (almostFlatScalePolarPoint g p r θ) x ≤
        ENNReal.ofReal (r₁ / 8)} ⊆ U := by
    intro r hr θ hθ
    have hhi : r₁ + Ω₁ ^ 2 * ω₀ * r₁ = (B_hi - 1) * R₃ := by rw [hr₁def, hBhidef]; ring
    have hr8 : r₁ / 8 = R₃ / 4 := by rw [hr₁def]; ring
    rw [hr8]
    exact hTube r ⟨hr.1, by linarith [hr.2, hhi]⟩ θ hθ
  obtain ⟨T, Ψ, u, α, hGraph0, hinj0, _, w₀, hw₀, hdist0⟩ :=
    hStep10 g smoothY isometric regular minimal nonpos hUhalf p hYp hr₁pos hθ₁ltθ₂ hwidth
      hcomp10 hnormal10 hArcEq hTurn hTube10
  -- Adjust `(Ω₁ * r₁, ω₀ * Ω₁ * r₁)` to `(Rbar, ω₁ * Rbar)` while keeping `w₀` in the region
  have h4Rbar₁_lt : 4 * (Ω₁ * r₁) < 3 * R_ext := by
    have hcoeff : 8 * Ω₁ ≤ B_hi + 1 := by rw [hBhidef]; nlinarith [hΩ₁, hω₀_gt8]
    have h1 : 4 * (Ω₁ * r₁) ≤ (B_hi + 1) * R₃ := by
      rw [hr₁def]
      have hmul := mul_le_mul_of_nonneg_right hcoeff hR₃pos.le
      linarith
    have h2 : (B_hi + 1) * R₃ ≤ 2 * β' * R₃ := mul_le_mul_of_nonneg_right hβ'ge hR₃pos.le
    linarith
  have domain3 : ∀ z ∈ ball (0 : ℂ) (3 * R_ext), normalFrame g p z ∈ expDomain g p :=
    fun z hz => framed_exp_domain_of_compact_distance_ball g p hcomp3Ext hz
  obtain ⟨Rbar, hRbarmem, hGraph, hinj, hw₀', hdist⟩ :=
    cm2_thm04_adjust_omega g smoothY isometric p hYp (by positivity) h4Rbar₁_lt hω h4ω_le hε₀pos.le
      hε₀le domain3 hnormal3Ext (by simpa only [mul_assoc] using hGraph0)
      (by simpa only [mul_assoc] using hinj0) (by simpa only [mul_assoc] using hw₀)
      (by simpa only [mul_assoc] using hdist0)
  have hRbar_ge_lo : R_lo ≤ Rbar := by
    have h1 : R_lo ≤ Ω₁ * r₁ := by
      rw [hRlodef, hr₁def]
      have hm := mul_le_mul_of_nonneg_left hR₃geR₀ (by linarith only [hΩ₁] : (0 : ℝ) ≤ 2 * Ω₁)
      linarith only [hm]
    linarith only [h1, hRbarmem.1]
  have hRbar_le_hi : Rbar ≤ R_hi := by
    have h1 : Ω₁ * r₁ ≤ Ω₁ * R₂ / β' := by
      rw [hr₁def, le_div_iff₀ hβ'pos]
      have hmul := mul_le_mul_of_nonneg_left h2βR_le (by linarith only [hΩ₁] : 0 ≤ Ω₁)
      linarith only [hmul]
    have h2 : 4 * (Ω₁ * r₁) ≤ 4 * (Ω₁ * R₂ / β') := by linarith only [h1]
    exact hRbarmem.2.trans (h2.trans (le_max_right _ _))
  exact ⟨Rbar, T, Ψ, u, α, ⟨hRbar_ge_lo, hRbar_le_hi⟩, hGraph, hinj, w₀, hw₀', hdist⟩

/-! ### Full scale-invariant CM II Theorem 0.4 (arbitrary `r₀ > 0`) -/

/-- **CM II Theorem 0.4 (full Annals 2004 statement)**: for every `ω > 1`, `ε > 0`, `N ≥ 1`, there
exists `C ≥ 1` (and explicit relative-scale bounds `0 < c_lo ≤ c_hi < 1 / ω`) such that for every
`r₀ > 0` and every embedded minimal topological plane `M ≃ₜ ℂ` with `Y p = 0`,
`|A|²(p) = C² r₀⁻²`, `|A|² ≤ 4 C² r₀⁻²` on `B̄_{r₀}(0)`, properness on `B̄_{r₀}(0)`, and compact
`B̄_{3 r₀}(p)`, there exists `Rbar ∈ (0, r₀ / ω₁)` (with `c_lo * r₀ ≤ Rbar ≤ c_hi * r₀`) and an injective
`N`-valued `AlmostFlatMultigraph` over `D_{ω Rbar} \ D_{Rbar}` with gradient `≤ ε`, `|A| ≤ ε / r`, and
`∃ w₀ ∈ region, dist_Σ(p, Ψ w₀) ≤ 4 Rbar`. -/
theorem cm2_theorem_0_4.{v} {ω₁ ε : ℝ} {N : ℕ}
    (hω : 1 < ω₁) (hε : 0 < ε) (hN : 0 < N) :
    ∃ (C c_lo c_hi : ℝ), 1 ≤ C ∧ 0 < c_lo ∧ c_lo ≤ c_hi ∧ ω₁ * c_hi < 1 ∧
      ∀ (M : Type v) [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
        [IsManifold 𝓘(ℂ,ℂ) ω M] [T2Space M] [SigmaCompactSpace M]
        [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]
        (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (Y : M → Fin 3 → ℝ)
        (N_vec : M → SurfaceEuclideanSpace) (p : M) {r₀ : ℝ}, 0 < r₀ →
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
        Continuous N_vec → (∀ x, ‖N_vec x‖ = 1) →
        (∀ x v, ⟪coordinateToEuclidean
          (fderiv ℝ (Y ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x) v), N_vec x⟫ = 0) →
        Y p = 0 →
        -2 * surfaceGaussianCurvature g p = C ^ 2 / r₀ ^ 2 →
        IsClosed (range Y ∩ closedBall (Y p) r₀) →
        (∀ x, dist (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y p)) ≤ r₀ →
          -2 * surfaceGaussianCurvature g x ≤ 4 * C ^ 2 / r₀ ^ 2) →
        IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (3 * r₀)} →
        ∃ (Rbar : ℝ) (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (Ψ : ℂ → M) (u : ℂ → ℝ) (α : ℝ),
          0 < Rbar ∧ Rbar < r₀ / ω₁ ∧ Rbar ∈ Icc (c_lo * r₀) (c_hi * r₀) ∧
          AlmostFlatMultigraph Y (surfaceCurvatureScale Y) T Ψ u Rbar (ω₁ * Rbar) α N ε ∧
          InjOn Ψ (almostFlatLogRegion Rbar (ω₁ * Rbar) α N) ∧
          ∃ w₀ ∈ almostFlatLogRegion Rbar (ω₁ * Rbar) α N,
            riemannianEDistOf g p (Ψ w₀) ≤ ENNReal.ofReal (4 * Rbar) := by
  obtain ⟨C, R_lo, R_hi, hCge1, hRlo_pos, hRlo_le, hωRhi_lt, hNorm⟩ :=
    cm2_theorem_0_4_normalized.{v} hω hε hN
  have hCpos : 0 < C := by linarith
  refine ⟨C, R_lo / C, R_hi / C, hCge1, div_pos hRlo_pos hCpos,
    div_le_div_of_nonneg_right hRlo_le hCpos.le, ?_, ?_⟩
  · rw [← mul_div_assoc, div_lt_one hCpos]; exact hωRhi_lt
  intro M _ _ _ _ _ _ _ _ g Y N_vec p r₀ hr₀ embedded smoothY isometric regular minimal
    conformalAtlas hM continuousN unit perpendicular hYp hK0 properR₀ curvR₀ compactR₀
  -- Step 1: Rescale by `a = C / r₀` to normalize `|A|²(p) = 1`
  set a : ℝ := C / r₀ with hadef
  have ha : 0 < a := div_pos hCpos hr₀
  let Y' : M → Fin 3 → ℝ := fun q => a • Y q
  let g' : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M := scaleMetric (a ^ 2) (sq_pos_of_pos ha) g
  have hY'eq : Y' = fun q => a • (Y q - 0) := by funext q; simp [Y']
  have hembedded' : IsEmbedding Y' := (Homeomorph.smulOfNeZero a ha.ne').isEmbedding.comp embedded
  have hsmoothY' : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y' :=
    (a • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contDiff.contMDiff.comp smoothY
  have hisometric' : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ,ℂ) x),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y') x v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y') x w⟫ =
        g'.inner x v w := fun x v w => by
    rw [hY'eq]; exact positive_surface_dilation_metric g smoothY isometric ha 0 x v w
  have hregular' : ∀ x, RegularImmersionChart Y' (chartAt ℂ x) := fun x => by
    rw [hY'eq]; exact regular_chart_positive_dilation (regular x) ha 0
  have hminimal' : ∀ x, coordinateMeanCurvature (Y' ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x) = 0 :=
    fun x => by
      have hfun : Y' ∘ (chartAt ℂ x).symm = fun w => a • ((Y ∘ (chartAt ℂ x).symm) w - 0) := by
        funext w; simp [Y']
      rw [hfun]; exact coordinate_minimal_dilation_translation ha.ne' 0 (minimal x)
  have hconf' : ∀ x : M, ∀ y ∈ (chartAt ℂ x).target,
      ConformalCoordinateDerivatives (Y' ∘ (chartAt ℂ x).symm) y := fun x y hy => by
    rw [hY'eq]; exact cm2_conformalAtlas_positive_dilation regular conformalAtlas 0 x y hy
  have hperp' : ∀ x v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y' ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x) v), N_vec x⟫ = 0 := fun x v => by
    rw [hY'eq]; exact positive_surface_dilation_normal regular perpendicular a 0 x v
  have hY'p : Y' p = 0 := by simp [Y', hYp]
  have hK0' : -2 * surfaceGaussianCurvature g' p = 1 := by
    dsimp only [g']
    rw [surface_gaussian_curvature_scale g (sq_pos_of_pos ha) p]
    have hmul : -2 * ((a ^ 2)⁻¹ * surfaceGaussianCurvature g p) =
        (a ^ 2)⁻¹ * (-2 * surfaceGaussianCurvature g p) := by ring
    rw [hmul, hK0, hadef]
    field_simp [hCpos.ne', hr₀.ne']
  have hproper' : IsClosed (range Y' ∩ closedBall (Y' p) C) := by
    rw [hY'p]
    have har₀ : a * r₀ = C := div_mul_cancel₀ C hr₀.ne'
    rw [← har₀]
    have hpr0 : IsClosed (range Y ∩ closedBall (0 : Fin 3 → ℝ) r₀) := by rwa [hYp] at properR₀
    exact cm2_proper_ball_scale ha hpr0
  have hcurv' : ∀ x, dist (coordinateToEuclidean (Y' x)) (coordinateToEuclidean (Y' p)) ≤ C →
      -2 * surfaceGaussianCurvature g' x ≤ 4 := by
    intro x hx
    have hx0 : dist (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y p)) ≤ r₀ := by
      rw [hY'p, map_zero, dist_zero_right] at hx
      rw [hYp, map_zero, dist_zero_right]
      have h1 : ‖coordinateToEuclidean (Y' x)‖ = a * ‖coordinateToEuclidean (Y x)‖ := by
        dsimp only [Y']; rw [map_smul, norm_smul, Real.norm_of_nonneg ha.le]
      rw [h1, hadef, div_mul_eq_mul_div, div_le_iff₀ hr₀] at hx
      nlinarith only [hx, hCpos]
    have hKx := curvR₀ x hx0
    dsimp only [g']
    rw [surface_gaussian_curvature_scale g (sq_pos_of_pos ha) x]
    have hmul : -2 * ((a ^ 2)⁻¹ * surfaceGaussianCurvature g x) =
        (a ^ 2)⁻¹ * (-2 * surfaceGaussianCurvature g x) := by ring
    rw [hmul]
    calc (a ^ 2)⁻¹ * (-2 * surfaceGaussianCurvature g x)
        ≤ (a ^ 2)⁻¹ * (4 * C ^ 2 / r₀ ^ 2) := mul_le_mul_of_nonneg_left hKx (by positivity)
      _ = 4 := by rw [hadef]; field_simp [hCpos.ne', hr₀.ne']
  have hcompact' : IsCompact {x | riemannianEDistOf g' p x ≤ ENNReal.ofReal (3 * C)} := by
    have heq : a * (3 * r₀) = 3 * C := by rw [hadef]; field_simp [hr₀.ne']
    rw [← heq]
    exact cm2_compact_ball_scale g p ha compactR₀
  obtain ⟨Rbar_norm, T, Ψ, u, α, hRbarmem, hGraph, hinj, w₀, hw₀, hdist⟩ :=
    hNorm M g' Y' N_vec p hembedded' hsmoothY' hisometric' hregular' hminimal' hconf' hM
      continuousN unit hperp' hY'p hK0' hproper' hcurv' hcompact'
  -- Rescale `AlmostFlatMultigraph` back from `Y' = a • Y` to `Y`
  have hRbar_norm_pos : 0 < Rbar_norm := lt_of_lt_of_le hRlo_pos hRbarmem.1
  obtain ⟨hGraphBack, hinjBack, hdistBack⟩ :=
    cm2_almostFlatMultigraph_rescale g regular minimal ha hRbar_norm_pos (by positivity) hGraph
  set Rbar : ℝ := Rbar_norm / a with hRbardef
  have hRbarpos : 0 < Rbar := div_pos hRbar_norm_pos ha
  have hωRbar : ω₁ * Rbar_norm / a = ω₁ * Rbar := by rw [hRbardef]; ring
  rw [hωRbar] at hGraphBack hinjBack hdistBack
  obtain ⟨hw₀', hdist'⟩ := hdistBack p (4 * Rbar_norm) w₀ hw₀ hdist
  have h4Rbar : 4 * Rbar_norm / a = 4 * Rbar := by rw [hRbardef]; ring
  rw [h4Rbar] at hdist'
  refine ⟨Rbar, T, fun w => Ψ (w + (Real.log a : ℂ)), fun w => a⁻¹ * u (w + (Real.log a : ℂ)), α,
    hRbarpos, ?_, ?_, hGraphBack, hinjBack hinj, w₀ - (Real.log a : ℂ), hw₀', hdist'⟩
  · rw [hRbardef, hadef, div_div_eq_mul_div, div_lt_div_iff₀ hCpos (by linarith : 0 < ω₁)]
    have h1 : Rbar_norm * ω₁ < C := by linarith [mul_le_mul_of_nonneg_left hRbarmem.2 (by linarith : 0 ≤ ω₁)]
    nlinarith
  · rw [hRbardef, hadef, div_div_eq_mul_div]
    constructor
    · rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hRbarmem.1 hr₀.le) hCpos.le
    · rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hRbarmem.2 hr₀.le) hCpos.le

end CM2Thm04Assembly
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm2_theorem_0_4_normalized
#print axioms TwoAxisHelicoid.cm2_theorem_0_4
