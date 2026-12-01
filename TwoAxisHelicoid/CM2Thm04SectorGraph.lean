import TwoAxisHelicoid.AlmostFlatSubsectorCore
import TwoAxisHelicoid.AlmostFlatSubsectorScaleCorollary
import TwoAxisHelicoid.NormalIntrinsicBallInjective

/-!
# CM II Theorem 0.4, Step 10 helper: injective `½`-stable polar sector multigraph

Refines `almost_flat_unconditional_half_stable_graph` (`AlmostFlatSubsectorUnconditional`) in two
ways needed by CM II Theorem 0.4 and Proposition 4.15:

1. Retains `InjOn Ψ (almostFlatLogRegion (Ω₁ * r₁) (ω₀ * Ω₁ * r₁) α N)` from
   `almost_flat_ray_sheet_multigraph` (together with injectivity of the polar chart on a sector of
   angular width `≤ 2π` inside a normal intrinsic ball). This injectivity is essential in
   Proposition 4.15 to know that consecutive sheets `Ψ w` and `Ψ (w + 2πi)` are distinct.
2. Uses `chart.distance` directly to bound the intrinsic distance from the **center** `y` (not only
   from the base arc `γ`) by `riemannianEDistOf g y (Ψ w₀) < ENNReal.ofReal (4 * Ω₁ * r₁)`, matching
   CM II Theorem 0.4's `dist_Σ(0, Σ_g) ≤ 4 R̄`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
section CM2Thm04SectorGraph

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology Matrix
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology ENNReal TwoAxisHelicoid.PlateauOperators Interval RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- `polarCartesian ∘ polarParameterCLM` is injective on `(0, ∞) × (θ₁, θ₁ + 2π)`. -/
private theorem cm2_polarCartesian_injOn_strip {θ₁ : ℝ} {r₁ r₂ s₁ s₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hs₁ : s₁ ∈ Ioo θ₁ (θ₁ + 2 * Real.pi)) (hs₂ : s₂ ∈ Ioo θ₁ (θ₁ + 2 * Real.pi))
    (heq : polarCartesian (polarParameterCLM (r₁, s₁)) =
      polarCartesian (polarParameterCLM (r₂, s₂))) :
    r₁ = r₂ ∧ s₁ = s₂ := by
  have hnorm : r₁ = r₂ := by
    have h1 := congrArg norm heq
    rw [polarCartesian_parameter_norm hr₁.le, polarCartesian_parameter_norm hr₂.le] at h1
    exact h1
  refine ⟨hnorm, ?_⟩
  subst hnorm
  have hdef : ∀ (r s : ℝ), polarCartesian (polarParameterCLM (r, s)) =
      (r : ℂ) * Complex.exp ((s : ℂ) * I) := fun r s => by
    simp [polarCartesian, polarUnitDirection, polarParameterCLM_apply]
  rw [hdef, hdef] at heq
  have hrne : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
  have hexp : Complex.exp ((s₁ : ℂ) * I) = Complex.exp ((s₂ : ℂ) * I) := mul_left_cancel₀ hrne heq
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him := congrArg Complex.im hk
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat,
    Complex.im_ofNat, mul_one, mul_zero, zero_mul, add_zero, sub_zero] at him
  have hdiff : |(s₁ - s₂)| < 2 * Real.pi := by
    rw [abs_lt]
    constructor <;> linarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2]
  have hk0 : k = 0 := by
    by_contra hkne
    have hkabs : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
      exact_mod_cast this
    have h1 : 2 * Real.pi ≤ |(k : ℝ) * (2 * Real.pi)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      nlinarith [Real.pi_pos]
    have h2 : s₁ - s₂ = (k : ℝ) * (2 * Real.pi) := by linarith
    rw [h2] at hdiff
    linarith
  rw [hk0] at him
  simp only [Int.cast_zero, zero_mul, add_zero] at him
  exact him

/-- Variant of `almost_flat_ray_sheet_frame_graph` that retains `InjOn Ψ` from
`almost_flat_ray_sheet_multigraph`. -/
private theorem cm2_ray_sheet_frame_graph_injective {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ}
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
      InjOn Ψ (almostFlatLogRegion (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α N) ∧
      ∀ w ∈ almostFlatLogRegion (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α N,
        Ψ w ∈ almostFlatStrip L (Ω₁ ^ 2 * ω₀ * r₁) ∧
          (Ψ w).re ≤ 2 * Real.exp w.re + Ω₁ * r₁ / 4 := by
  obtain ⟨T, orthogonal, rows⟩ := almost_flat_ray_sheet_frame A B aa bb ab
  have row₀ : ∀ v, T v 0 = A ⬝ᵥ v := fun v => (rows v).1
  have row₁ : ∀ v, T v 1 = B ⬝ᵥ v := fun v => (rows v).2.1
  have row₂ : ∀ v, T v 2 = (A ⨯₃ B) ⬝ᵥ v := fun v => (rows v).2.2
  have closed : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc s₀ s₁, polarParameterCLM (t, s) ∈ W := by
    intro t ht s hs
    exact fermi.closed (polarParameterCLM_mem_closedStrip ⟨start.trans ht.1, ht.2.trans stop⟩
      ⟨lateral₀.trans hs.1, hs.2.trans lateral₁⟩)
  have boxW : ∀ z ∈ almostFlatBox t₀ t₁ s₀ s₁, z ∈ W := by
    intro z hz
    apply fermi.closed
    exact ⟨start.trans hz.1.le, hz.2.1.le.trans stop, lateral₀.trans hz.2.2.1.le,
      hz.2.2.2.le.trans lateral₁⟩
  have differentiable : ∀ z ∈ W, DifferentiableAt ℝ X z := fun z hz =>
    (fermi.smoothX.contDiffAt (fermi.openW.mem_nhds hz)).differentiableAt (by simp)
  have projection := almost_flat_ray_sheet_frame_projection row₀ row₁
  have data := almost_flat_ray_sheet_surface_data fermi.openW closed fermi.smoothX
    (fun z hz => almost_flat_ray_sheet_frame_orientation aa bb ab row₀ row₁
      (almost_flat_ray_sheet_fermi_regular fermi (boxW z hz))
      ((normal z hz).trans_lt normalSmall))
    continuousβ
    (fun t ht s hs => by rw [projection]; exact ray t ht s hs)
    (fun s hs => by rw [projection]; exact base s hs)
    small ordered
  obtain ⟨Ψ, graph, hinj, located⟩ := almost_flat_ray_sheet_multigraph orthogonal fermi.smoothX
    fermi.minimal data
    (fun z hz => almost_flat_ray_sheet_frame_tilt orthogonal row₂ (differentiable z (boxW z hz))
      (normal z hz))
    slope (fun z hz => by
      change Real.sqrt 2 * chartCurvatureScale X z * ‖spatialGraphProjection 0 1 (T (X z))‖ ≤ ε
      rw [projection]; exact curvature z hz)
    turning (by linarith) (by linarith) outer wide
  refine ⟨T, Ψ, fun w => T (X (Ψ w)) 2, β s₀ + 1, graph, hinj, fun w hw => ?_⟩
  obtain ⟨hbox, hupper, -⟩ := located w hw
  refine ⟨almostFlatBox_subset_strip start stop lateral₀ lateral₁ hbox, ?_⟩
  have positive : 0 < 1 - η := by linarith
  rw [le_div_iff₀ positive] at hupper
  have hd : 0 ≤ (Ψ w).re - t₀ := by linarith [hbox.1]
  have product : ((Ψ w).re - t₀) * (9 / 10) ≤ ((Ψ w).re - t₀) * (1 - η) :=
    mul_le_mul_of_nonneg_left (by linarith) hd
  have hexp := Real.exp_pos w.re
  linarith

/-- Bounding the horizontal projection of `X z` along a ray from `{t = 0}`. -/
private theorem cm2_core_projection_bound {X : ℂ → Fin 3 → ℝ} {J : ℂ → ℝ} {W : Set ℂ}
    {L R r₁ : ℝ} (fermi : AlmostFlatFermiSurface X J W L R)
    {u₁ u₂ : Fin 3 → ℝ} (hu₁ : u₁ ⬝ᵥ u₁ = 1) (hu₂ : u₂ ⬝ᵥ u₂ = 1) (hu₁₂ : u₁ ⬝ᵥ u₂ = 0)
    (base : ∀ s ∈ Icc 0 L, ‖coordinateToEuclidean (X (polarParameterCLM (0, s)))‖ ≤ 2 * r₁)
    {z : ℂ} (hz : z ∈ almostFlatClosedStrip L R) :
    ‖((X z ⬝ᵥ u₁ : ℝ) : ℂ) + ((X z ⬝ᵥ u₂ : ℝ) : ℂ) * I‖ ≤ z.re + 2 * r₁ := by
  have hproj : ‖((X z ⬝ᵥ u₁ : ℝ) : ℂ) + ((X z ⬝ᵥ u₂ : ℝ) : ℂ) * I‖ ≤
      ‖coordinateToEuclidean (X z)‖ := by
    rw [← almost_flat_normal_projection_apply u₁ u₂ (X z)]
    exact almost_flat_normal_projection_norm_le hu₁ hu₂ hu₁₂ (X z)
  have hzEq : polarParameterCLM (z.re, z.im) = z :=
    Complex.ext (polarParameterCLM_re z.re z.im) (polarParameterCLM_im z.re z.im)
  have hray := almost_flat_fermi_ray_displacement fermi (s := z.im) (t₁ := 0) (t₂ := z.re) hz.1
    (fun τ hτ => fermi.closed (polarParameterCLM_mem_closedStrip
      ⟨hτ.1, hτ.2.trans hz.2.1⟩ ⟨hz.2.2.1, hz.2.2.2⟩))
  rw [hzEq, sub_zero] at hray
  have hbase := base z.im ⟨hz.2.2.1, hz.2.2.2⟩
  have htri : ‖coordinateToEuclidean (X z)‖ ≤
      ‖coordinateToEuclidean (X z - X (polarParameterCLM (0, z.im)))‖ +
        ‖coordinateToEuclidean (X (polarParameterCLM (0, z.im)))‖ := by
    have hsum : coordinateToEuclidean (X z) =
        coordinateToEuclidean (X z - X (polarParameterCLM (0, z.im))) +
          coordinateToEuclidean (X (polarParameterCLM (0, z.im))) := by
      rw [← map_add, sub_add_cancel]
    rw [hsum]
    exact norm_add_le _ _
  linarith only [hproj, hray, hbase, htri]

/-- Injective variant of `almost_flat_sector_statement_explicit` with the exact same explicit
constants `m₁ = almostFlatCoreMultiplicity ω₀ ε N Λ K₀ Cs` and
`Ω₁ = almostFlatCoreOmega ω₀ ε N Λ K₀ Cs`. -/
private theorem cm2_almost_flat_sector_statement_injective {ω₀ ε : ℝ} (hω : 8 < ω₀) (hε : 0 < ε)
    (N : ℕ) {c Λ K₀ Cs : ℝ} (hc : 1 / 2 ≤ c) (hΛ : 0 < Λ) :
    let m₁ := almostFlatCoreMultiplicity ω₀ ε N Λ K₀ Cs
    let Ω₁ := almostFlatCoreOmega ω₀ ε N Λ K₀ Cs
    ∀ (X : ℂ → Fin 3 → ℝ) (J : ℂ → ℝ) (W : Set ℂ) (r₁ L : ℝ),
      0 < r₁ → 0 < L →
      AlmostFlatFermiSurface X J W L (Ω₁ ^ 2 * ω₀ * r₁) →
      almostFlatLevelLength J 0 L 0 = Λ * m₁ * r₁ →
      (∀ s ∈ Icc 0 L, J (polarParameterCLM (0, s)) ≤ 2 * r₁ * radialPartial J (polarParameterCLM (0, s))) →
      almostFlatLevelCurvature J 0 L 0 ≤ K₀ * m₁ →
      (∀ s ∈ Icc 0 L, ‖coordinateToEuclidean (X (polarParameterCLM (0, s)))‖ ≤ 2 * r₁) →
      (∀ z ∈ almostFlatStrip L (Ω₁ ^ 2 * ω₀ * r₁),
        0 ≤ almostFlatPotential J z ∧ almostFlatPotential J z ≤ Cs / r₁ ^ 2) →
      (∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        tsupport f ⊆ almostFlatStrip L (Ω₁ ^ 2 * ω₀ * r₁) →
        0 ≤ planarMetricJacobiEnergy (polarDiagonalBilinear J)
          (fun z => c * almostFlatPotential J z) f) →
      ∃ (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (Ψ : ℂ → ℂ) (u : ℂ → ℝ) (α : ℝ),
        AlmostFlatMultigraph X (chartCurvatureScale X) T Ψ u (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α N ε ∧
        InjOn Ψ (almostFlatLogRegion (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α N) ∧
        ∀ w ∈ almostFlatLogRegion (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α N,
          Ψ w ∈ almostFlatStrip L (Ω₁ ^ 2 * ω₀ * r₁) ∧
            (Ψ w).re ≤ 2 * Real.exp w.re + Ω₁ * r₁ / 4 := by
  intro m₁ Ω₁ X J W r₁ L hr hL fermi lengthEq kg turning base potential stable
  set M := almostFlatCoreLogScale ω₀ ε N Λ K₀ Cs with hMdef
  set Csel := almostFlatCoreSelectConstant N Λ K₀ Cs with hCseldef
  set Kosc := almostFlatCoreOscFactor ω₀ N with hKoscdef
  have hΩ₁ : 128 ≤ Ω₁ := almost_flat_core_omega_ge ω₀ ε N Λ K₀ Cs
  have hΩpos : 0 < Ω₁ := by linarith only [hΩ₁]
  have hωpos : 0 < ω₀ := by linarith only [hω]
  have hM2 : 2 ≤ M := almost_flat_core_log_scale_ge_two ω₀ ε N Λ K₀ Cs
  have hMpos : 0 < M := by linarith only [hM2]
  have hCsel0 : 0 ≤ Csel := almost_flat_core_select_constant_nonneg N hΛ K₀ Cs
  have hth : 0 < smallMassThreshold := smallMassThreshold_pos
  have hKosc24 : 24 < Kosc := almost_flat_core_osc_factor_gt_24 hω N
  have hKoscPos : 0 < Kosc := by linarith only [hKosc24]
  have hpi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  obtain ⟨a₀, s₀, s₁, b₀, h0a, has₀, hs₀s₁, hs₁b, hbL, hleft, hright, hcurv, hlen_t₀, hTC⟩ :=
    almost_flat_core_subsector_select (ε := ε) hω N hc hΛ fermi.smoothJ fermi.positiveJ hr hL
      lengthEq kg turning potential stable
  set t₀ := Ω₁ * r₁ / 16 with ht₀
  set t₁ := 3 * ω₀ * Ω₁ * r₁ with ht₁
  set aBox := Ω₁ * r₁ / 32 with haBox
  set bBox := 32 / 3 * ω₀ * Ω₁ * r₁ with hbBox
  set R := Ω₁ ^ 2 * ω₀ * r₁ with hR
  have hΩr : 0 < Ω₁ * r₁ := mul_pos hΩpos hr
  have hωΩr : 0 < ω₀ * Ω₁ * r₁ := mul_pos (mul_pos hωpos hΩpos) hr
  have ht₀pos : 0 < t₀ := by rw [ht₀]; positivity
  have ht₀t₁ : t₀ ≤ t₁ := by
    rw [ht₀, ht₁]
    have h1 : (1 / 16 : ℝ) ≤ 3 * ω₀ := by linarith only [hω]
    calc Ω₁ * r₁ / 16 = (1 / 16 : ℝ) * (Ω₁ * r₁) := by ring
      _ ≤ (3 * ω₀) * (Ω₁ * r₁) := mul_le_mul_of_nonneg_right h1 hΩr.le
      _ = 3 * ω₀ * Ω₁ * r₁ := by ring
  have ht₁R : t₁ ≤ R := by
    rw [ht₁, hR]
    have h1 : (3 : ℝ) ≤ Ω₁ := by linarith only [hΩ₁]
    calc 3 * ω₀ * Ω₁ * r₁ = 3 * (ω₀ * Ω₁ * r₁) := by ring
      _ ≤ Ω₁ * (ω₀ * Ω₁ * r₁) := mul_le_mul_of_nonneg_right h1 hωΩr.le
      _ = Ω₁ ^ 2 * ω₀ * r₁ := by ring
  have hbBoxR : bBox < R := by
    rw [hbBox, hR]
    have h1 : (32 / 3 : ℝ) < Ω₁ := by linarith only [hΩ₁]
    calc 32 / 3 * ω₀ * Ω₁ * r₁ = (32 / 3 : ℝ) * (ω₀ * Ω₁ * r₁) := by ring
      _ < Ω₁ * (ω₀ * Ω₁ * r₁) := mul_lt_mul_of_pos_right h1 hωΩr
      _ = Ω₁ ^ 2 * ω₀ * r₁ := by ring
  have h2r_t₀ : 2 * r₁ ≤ t₀ := by rw [ht₀]; nlinarith only [hΩ₁, hr]
  have hboxClosed : Icc t₀ t₁ ×ℂ Icc s₀ s₁ ⊆ almostFlatClosedStrip L R := by
    intro z hz
    rw [Complex.mem_reProdIm] at hz
    exact ⟨ht₀pos.le.trans hz.1.1, hz.1.2.trans ht₁R, (h0a.trans has₀).le.trans hz.2.1,
      hz.2.2.trans (hs₁b.trans hbL).le⟩
  have hinW : Icc t₀ t₁ ×ℂ Icc s₀ s₁ ⊆ W := hboxClosed.trans fermi.closed
  set A := 8 * Real.sqrt (Csel / (M * smallMassThreshold)) with hAdef
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  have hTCsmall : almostFlatTotalCurvature J aBox bBox a₀ b₀ < smallMassThreshold :=
    hTC.trans_lt (almost_flat_core_mass_small ω₀ ε N hΛ K₀ Cs)
  have hslice := almost_flat_slice_continuous fermi.smoothJ.continuous 0
  have hdecay : ∀ z ∈ Icc t₀ t₁ ×ℂ Icc s₀ s₁, z.re * chartCurvatureScale X z ≤ A := by
    intro z hz
    rw [Complex.mem_reProdIm] at hz
    have htz : 0 < z.re := ht₀pos.trans_le hz.1.1
    have hleftZ : r₁ ≤ almostFlatLevelLength J a₀ z.im 0 := by
      have hsplit : almostFlatLevelLength J a₀ z.im 0 =
          almostFlatLevelLength J a₀ s₀ 0 + almostFlatLevelLength J s₀ z.im 0 := by
        unfold almostFlatLevelLength
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hslice.intervalIntegrable a₀ s₀) (hslice.intervalIntegrable s₀ z.im)).symm
      have hnn := almost_flat_level_length_nonneg fermi.positiveJ hz.2.1 0
      linarith only [hsplit, hleft, hnn]
    have hrightZ : r₁ ≤ almostFlatLevelLength J z.im b₀ 0 := by
      have hsplit : almostFlatLevelLength J z.im b₀ 0 =
          almostFlatLevelLength J z.im s₁ 0 + almostFlatLevelLength J s₁ b₀ 0 := by
        unfold almostFlatLevelLength
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hslice.intervalIntegrable z.im s₁) (hslice.intervalIntegrable s₁ b₀)).symm
      have hnn := almost_flat_level_length_nonneg fermi.positiveJ hz.2.2 0
      linarith only [hsplit, hright, hnn]
    have hlin := almost_flat_normal_decay_linear fermi hr kg htz (by rw [haBox]; positivity)
      (by rw [haBox]; linarith only [ht₀, hz.1.1, hΩr])
      (by rw [hbBox]; linarith only [ht₁, hz.1.2, hωΩr]) hbBoxR h0a hbL
      hleftZ hrightZ hTCsmall
    have hdiv : almostFlatTotalCurvature J aBox bBox a₀ b₀ / smallMassThreshold ≤
        Csel / (M * smallMassThreshold) := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right hTC hth.le
    exact hlin.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv) (by norm_num))
  set δ := A * Kosc with hδdef
  have hδ0 : 0 ≤ δ := mul_nonneg hA0 hKoscPos.le
  have hδ_le : δ ≤ almostFlatCoreTarget ε N := almost_flat_core_oscillation_le hω hε N hΛ K₀ Cs
  have hδ_20 : δ ≤ 1 / 20 := hδ_le.trans (almost_flat_core_target_le_one_twenty ε N)
  have hδ_half : δ ≤ 1 / 2 := by linarith only [hδ_20]
  have hδ_lt1 : δ < 1 := by linarith only [hδ_20]
  have hδ_turn : δ ≤ 1 / (4 * Real.pi * ((N : ℝ) + 2)) :=
    hδ_le.trans (almost_flat_core_target_le_turn ε N)
  have hδ_slope : δ ≤ ε / (1 + ε) := hδ_le.trans (almost_flat_core_target_le_slope ε N)
  have hratio : t₁ / t₀ = 48 * ω₀ := by
    rw [ht₁, ht₀]; field_simp [hΩpos.ne', hr.ne']; ring
  have hosc := almost_flat_fermi_normal_oscillation fermi ht₀pos hinW hdecay hlen_t₀
  set z₀ := polarParameterCLM (t₀, s₀) with hz₀def
  have hz₀box : z₀ ∈ Icc t₀ t₁ ×ℂ Icc s₀ s₁ := by
    rw [Complex.mem_reProdIm, hz₀def, polarParameterCLM_re, polarParameterCLM_im]
    exact ⟨⟨le_rfl, ht₀t₁⟩, ⟨le_rfl, hs₀s₁.le⟩⟩
  obtain ⟨hu₁, hu₂, hu₁₂, hcross⟩ := almost_flat_normal_base_frame fermi (hinW hz₀box)
  set u₁ := fderiv ℝ X z₀ 1
  set u₂ := (J z₀)⁻¹ • fderiv ℝ X z₀ I
  have hnormalBox : ∀ z ∈ Icc t₀ t₁ ×ℂ Icc s₀ s₁,
      ‖euclideanUnitChartNormal X z - coordinateToEuclidean (u₁ ⨯₃ u₂)‖ ≤ δ := by
    intro z hz
    rw [hcross]
    have h := hosc z hz z₀ hz₀box
    rw [hratio] at h
    exact h
  have hconvex_t₀ : ∀ s ∈ Icc s₀ s₁, 0 ≤ radialPartial J (polarParameterCLM (t₀, s)) := by
    intro s hs
    have hsL : s ∈ Icc 0 L := ⟨(h0a.trans has₀).le.trans hs.1, hs.2.trans (hs₁b.trans hbL).le⟩
    have hnonnegRay : ∀ τ ∈ Ioo 0 R, 0 ≤ almostFlatPotential J (polarParameterCLM (τ, s)) := by
      intro τ hτ
      exact (potential (polarParameterCLM (τ, s)) (by
        simp only [almostFlatStrip, mem_ofPred_eq, polarParameterCLM_re, polarParameterCLM_im]
        exact ⟨hτ.1, hτ.2, (h0a.trans has₀).trans_le hs.1, hs.2.trans_lt (hs₁b.trans hbL)⟩)).1
    have hray := (almost_flat_ray_lower fermi.smoothJ fermi.positiveJ hnonnegRay t₀
      ⟨ht₀pos.le, ht₀t₁.trans ht₁R⟩).2
    have hkg0 := kg s hsL
    have hJ0 := fermi.positiveJ (polarParameterCLM (0, s))
    nlinarith only [hray, hkg0, hJ0, hr]
  obtain ⟨β, hβcont, hβray, hβturn⟩ := almost_flat_fermi_level_turning fermi hu₁ hu₂ hu₁₂
    ht₀pos ht₀t₁ hs₀s₁.le hδ0 hδ_half hinW
    (fun s hs => hnormalBox (polarParameterCLM (t₀, s)) (by
      rw [Complex.mem_reProdIm, polarParameterCLM_re, polarParameterCLM_im]
      exact ⟨⟨le_rfl, ht₀t₁⟩, hs⟩))
    hconvex_t₀ hdecay
  set η := A * Real.log (48 * ω₀) + δ ^ 2 with hηdef
  have hlogPos : 0 < Real.log (48 * ω₀) := Real.log_pos (by linarith only [hω])
  have hlogLe : Real.log (48 * ω₀) ≤ Kosc := by
    rw [hKoscdef, almostFlatCoreOscFactor]
    have hpos : (0 : ℝ) < 4 * Real.pi * ((N : ℝ) + 2) := by positivity
    linarith only [hpos, hlogPos]
  have hηSmall : η ≤ 1 / 10 := by
    have hAlog : A * Real.log (48 * ω₀) ≤ δ := by
      rw [hδdef]; exact mul_le_mul_of_nonneg_left hlogLe hA0
    rw [hηdef]
    nlinarith only [hAlog, hδ0, hδ_20]
  have hrayGraph : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc s₀ s₁,
      ‖((fderiv ℝ X (polarParameterCLM (t, s)) 1 ⬝ᵥ u₁ : ℝ) : ℂ) +
          ((fderiv ℝ X (polarParameterCLM (t, s)) 1 ⬝ᵥ u₂ : ℝ) : ℂ) * I -
        Complex.exp ((β s : ℂ) * I)‖ ≤ η := by
    intro t ht s hs
    have h := hβray t ht s hs
    rw [almost_flat_normal_projection_apply] at h
    have hlogMono : Real.log (t / t₀) ≤ Real.log (48 * ω₀) := by
      rw [← hratio]
      exact Real.log_le_log (div_pos (ht₀pos.trans_le ht.1) ht₀pos)
        (div_le_div_of_nonneg_right ht.2 ht₀pos.le)
    have hstep := mul_le_mul_of_nonneg_left hlogMono hA0
    linarith only [h, hstep, hηdef]
  have hslope : δ ^ 2 * (1 + ε ^ 2) ≤ ε ^ 2 := by
    have h1 : δ ^ 2 ≤ (ε / (1 + ε)) ^ 2 := pow_le_pow_left₀ hδ0 hδ_slope 2
    have h2 : (ε / (1 + ε)) ^ 2 * (1 + ε ^ 2) ≤ ε ^ 2 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (1 + ε) ^ 2)]
      nlinarith only [hε, sq_nonneg ε]
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans h2
  have hturnGraph : β s₀ + 2 * Real.pi * (N : ℝ) + 2 ≤ β s₁ := by
    have hlenRatio : (A / t₀) * almostFlatLevelLength J s₀ s₁ t₀ ≤ δ := by
      have h1 : (A / t₀) * almostFlatLevelLength J s₀ s₁ t₀ ≤
          (A / t₀) * (4 * Real.pi * ((N : ℝ) + 2) * t₀) :=
        mul_le_mul_of_nonneg_left hlen_t₀ (div_nonneg hA0 ht₀pos.le)
      have h2 : (A / t₀) * (4 * Real.pi * ((N : ℝ) + 2) * t₀) =
          A * (4 * Real.pi * ((N : ℝ) + 2)) := by field_simp [ht₀pos.ne']
      have h3 : A * (4 * Real.pi * ((N : ℝ) + 2)) ≤ A * Kosc :=
        mul_le_mul_of_nonneg_left (almost_flat_core_osc_factor_gt hω N).le hA0
      linarith only [h1, h2, h3, hδdef]
    have hδN : 4 * Real.pi * ((N : ℝ) + 2) * δ ≤ 1 := by
      have hpos : (0 : ℝ) < 4 * Real.pi * ((N : ℝ) + 2) := by positivity
      have hmul := (le_div_iff₀ hpos).mp hδ_turn
      linarith only [hmul]
    have h2δlen : 2 * δ * (A / t₀) * almostFlatLevelLength J s₀ s₁ t₀ ≤ 2 * δ ^ 2 := by
      have e : 2 * δ * (A / t₀) * almostFlatLevelLength J s₀ s₁ t₀ =
          2 * δ * ((A / t₀) * almostFlatLevelLength J s₀ s₁ t₀) := by ring
      rw [e]; nlinarith only [hlenRatio, hδ0]
    rw [hcurv] at hβturn
    have hexp : (1 - 2 * δ) * (2 * Real.pi * ((N : ℝ) + 2)) =
        2 * Real.pi * (N : ℝ) + 4 * Real.pi - 4 * Real.pi * ((N : ℝ) + 2) * δ := by ring
    rw [hexp] at hβturn
    nlinarith only [hβturn, hδN, h2δlen, hδ0, hδ_20, hpi3]
  have hbaseGraph : ∀ s ∈ Icc s₀ s₁,
      ‖((X (polarParameterCLM (t₀, s)) ⬝ᵥ u₁ : ℝ) : ℂ) +
        ((X (polarParameterCLM (t₀, s)) ⬝ᵥ u₂ : ℝ) : ℂ) * I‖ ≤ Ω₁ * r₁ / 8 := by
    intro s hs
    have hmem : polarParameterCLM (t₀, s) ∈ almostFlatClosedStrip L R :=
      hboxClosed (by
        rw [Complex.mem_reProdIm, polarParameterCLM_re, polarParameterCLM_im]
        exact ⟨⟨le_rfl, ht₀t₁⟩, hs⟩)
    have hb := cm2_core_projection_bound fermi hu₁ hu₂ hu₁₂ base hmem
    rw [polarParameterCLM_re] at hb
    linarith only [hb, h2r_t₀, ht₀]
  have hcurvGraph : ∀ z ∈ almostFlatBox t₀ t₁ s₀ s₁,
      Real.sqrt 2 * chartCurvatureScale X z *
        ‖((X z ⬝ᵥ u₁ : ℝ) : ℂ) + ((X z ⬝ᵥ u₂ : ℝ) : ℂ) * I‖ ≤ ε := by
    intro z hz
    have hzBox : z ∈ Icc t₀ t₁ ×ℂ Icc s₀ s₁ := by
      rw [Complex.mem_reProdIm]
      exact ⟨⟨hz.1.le, hz.2.1.le⟩, ⟨hz.2.2.1.le, hz.2.2.2.le⟩⟩
    have hproj := cm2_core_projection_bound fermi hu₁ hu₂ hu₁₂ base (hboxClosed hzBox)
    have h2z : z.re + 2 * r₁ ≤ 2 * z.re := by linarith only [hz.1, h2r_t₀]
    have hκ0 := almost_flat_normal_scale_nonneg X z
    have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have hstep1 : Real.sqrt 2 * chartCurvatureScale X z *
        ‖((X z ⬝ᵥ u₁ : ℝ) : ℂ) + ((X z ⬝ᵥ u₂ : ℝ) : ℂ) * I‖ ≤
        2 * Real.sqrt 2 * (z.re * chartCurvatureScale X z) :=
      (mul_le_mul_of_nonneg_left (hproj.trans h2z) (by positivity)).trans_eq (by ring)
    have hstep2 : 2 * Real.sqrt 2 * (z.re * chartCurvatureScale X z) ≤ 2 * Real.sqrt 2 * A :=
      mul_le_mul_of_nonneg_left (hdecay z hzBox) (by positivity)
    have hstep3 : 2 * Real.sqrt 2 * A ≤ δ := by rw [hδdef]; nlinarith only [hsq2, hKosc24, hA0]
    have hδε : δ ≤ ε := hδ_slope.trans (div_le_self hε.le (by linarith only [hε]))
    linarith only [hstep1, hstep2, hstep3, hδε]
  have houter : 2 * ω₀ * Ω₁ * r₁ ≤ (t₁ - t₀) * (1 - η) - Ω₁ * r₁ / 8 := by
    have hdt : 0 ≤ t₁ - t₀ := by linarith only [ht₀t₁]
    have hprod : (t₁ - t₀) * (9 / 10) ≤ (t₁ - t₀) * (1 - η) :=
      mul_le_mul_of_nonneg_left (by linarith only [hηSmall]) hdt
    have hexcess : 0 ≤ (7 / 10 * ω₀ - 29 / 160) * (Ω₁ * r₁) :=
      mul_nonneg (by linarith only [hω]) hΩr.le
    have hid : (t₁ - t₀) * (9 / 10) - Ω₁ * r₁ / 8 - 2 * ω₀ * Ω₁ * r₁ =
        (7 / 10 * ω₀ - 29 / 160) * (Ω₁ * r₁) := by rw [ht₁, ht₀]; ring
    linarith only [hprod, hexcess, hid]
  have hwide : Ω₁ * r₁ / 2 < 2 * ω₀ * Ω₁ * r₁ := by nlinarith only [hω, hΩr]
  exact cm2_ray_sheet_frame_graph_injective fermi hu₁ hu₂ hu₁₂
    (fun z hz => hnormalBox z (by
      rw [Complex.mem_reProdIm]
      exact ⟨⟨hz.1.le, hz.2.1.le⟩, ⟨hz.2.2.1.le, hz.2.2.2.le⟩⟩))
    hδ_lt1 hslope hβcont hrayGraph hbaseGraph hηSmall hs₀s₁ hcurvGraph hturnGraph
    hΩr ht₀pos.le le_rfl ht₁R (h0a.trans has₀).le (hs₁b.trans hbL).le houter hwide

/-- **Injective CM I Corollary II.1.34 (= CM II Corollary 4.2)** with exact center-distance bound
`riemannianEDistOf g y (Ψ w₀) < ENNReal.ofReal (4 * Ω₁ * r₁)`. -/
theorem cm2_half_stable_sector_multigraph_injective.{u} {ω₀ ε C₀ : ℝ} {N : ℕ}
    (hω : 8 < ω₀) (hε : 0 < ε) (hN : 0 < N) :
    ∃ m₁ : ℕ, ∃ Ω₁ : ℝ, 0 < m₁ ∧ 12 < Ω₁ ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
        [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
        [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]
        (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ},
        ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y →
        (∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
          inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
            (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w) =
              g.inner p v w) →
        (∀ q, RegularImmersionChart Y (chartAt ℂ q)) →
        (∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0) →
        (∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
          g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0) →
        ∀ {U : Set M},
        (∀ f : M → ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f → tsupport f ⊆ U →
          0 ≤ intrinsicJacobiEnergy g (fun x => -2 * (1 / 2) * surfaceGaussianCurvature g x) f) →
        ∀ (y : M), Y y = 0 → ∀ {r₁ θ₁ θ₂ : ℝ}, 0 < r₁ → θ₁ < θ₂ → θ₂ - θ₁ ≤ 2 * Real.pi →
        IsCompact {x | riemannianEDistOf g y x ≤ ENNReal.ofReal (2 * r₁ + Ω₁ ^ 2 * ω₀ * r₁)} →
        IsNormalIntrinsicBall g y (2 * r₁ + Ω₁ ^ 2 * ω₀ * r₁) →
        (∫ θ in θ₁..θ₂, almostFlatScalePolarDensity g y (polarParameterCLM (r₁, θ)) =
          (m₁ : ℝ) * r₁) →
        (∫ θ in θ₁..θ₂,
          radialPartial (almostFlatScalePolarDensity g y) (polarParameterCLM (r₁, θ)) ≤
            C₀ * (m₁ : ℝ)) →
        (∀ r ∈ Icc r₁ (r₁ + Ω₁ ^ 2 * ω₀ * r₁), ∀ θ ∈ Icc θ₁ θ₂,
          {x | riemannianEDistOf g (almostFlatScalePolarPoint g y r θ) x ≤
            ENNReal.ofReal (r₁ / 8)} ⊆ U) →
        ∃ (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (Ψ : ℂ → M) (u : ℂ → ℝ) (α : ℝ),
          AlmostFlatMultigraph Y (surfaceCurvatureScale Y) T Ψ u
            (Ω₁ * r₁) (ω₀ * Ω₁ * r₁) α N ε ∧
          InjOn Ψ (almostFlatLogRegion (Ω₁ * r₁) (ω₀ * Ω₁ * r₁) α N) ∧
          (∀ w ∈ almostFlatLogRegion (Ω₁ * r₁) (ω₀ * Ω₁ * r₁) α N,
            ∃ r ∈ Icc r₁ (r₁ + Ω₁ ^ 2 * ω₀ * r₁), ∃ θ ∈ Icc θ₁ θ₂,
              Ψ w = almostFlatScalePolarPoint g y r θ) ∧
          ∃ w ∈ almostFlatLogRegion (Ω₁ * r₁) (ω₀ * Ω₁ * r₁) α N,
            riemannianEDistOf g y (Ψ w) < ENNReal.ofReal (4 * Ω₁ * r₁) := by
  set m₁ := almostFlatCoreMultiplicity ω₀ (ε / 2) N 1 C₀ almostFlatScaleHalfStableBound
  set Ω₁ := almostFlatCoreOmega ω₀ (ε / 2) N 1 C₀ almostFlatScaleHalfStableBound
  have hm : 0 < m₁ := almost_flat_core_multiplicity_pos ω₀ (ε / 2) N 1 C₀ almostFlatScaleHalfStableBound
  have hΩ128 : 128 ≤ Ω₁ := almost_flat_core_omega_ge ω₀ (ε / 2) N 1 C₀ almostFlatScaleHalfStableBound
  have hΩ12 : 12 < Ω₁ := by linarith only [hΩ128]
  have positiveΩ : 0 < Ω₁ := by linarith only [hΩ12]
  refine ⟨m₁, Ω₁, hm, hΩ12, ?_⟩
  intro M _ _ _ _ _ _ _ g Y smooth isometric regular minimal nonpositive U halfStable y origin
    r₁ θ₁ θ₂ positiveR₁ ordered hwidth compact normal length turning tube
  have positiveω₀ : 0 < ω₀ := by linarith only [hω]
  set R : ℝ := Ω₁ ^ 2 * ω₀ * r₁ with hR
  have positiveR : 0 < R := by rw [hR]; positivity
  set L : ℝ := θ₂ - θ₁ with hL
  have positiveL : 0 < L := by rw [hL]; linarith
  obtain ⟨W, J, chart⟩ := almost_flat_scale_polar_chart g nonpositive y positiveR₁ positiveR.le θ₁
    compact
  let Φ := almostFlatScalePolarChart g y r₁ θ₁
  have pointΦ (z : ℂ) : Φ z = almostFlatScalePolarPoint g y (r₁ + z.re) (θ₁ + z.im) := rfl
  have closedW : almostFlatClosedStrip L R ⊆ W := fun z hz => chart.band z hz.1 hz.2.1
  have stripW : almostFlatStrip L R ⊆ W :=
    (almostFlatStrip_subset_closedStrip L R).trans closedW
  obtain ⟨fermi, -, scaleEq, -, -⟩ :=
    almost_flat_chart_fermi_surface g smooth isometric regular minimal chart.openW chart.diffeo
      chart.smoothJ chart.positiveJ chart.metric closedW
  have domain (z : ℂ) (hz : z ∈ ball (0 : ℂ) (2 * r₁ + R)) : normalFrame g y z ∈ expDomain g y :=
    framed_exp_domain_of_compact_distance_ball g y compact hz
  have tubeBall (z : ℂ) (hz : z ∈ almostFlatClosedStrip L R) :
      IsCompact {x | riemannianEDistOf g (Φ z) x ≤ ENNReal.ofReal (r₁ / 8)} ∧
        {x | riemannianEDistOf g (Φ z) x ≤ ENNReal.ofReal (r₁ / 8)} ⊆ U := by
    have hzW := closedW hz
    have subset := intrinsic_surface_ball_subset_of_radius_sum g y (Φ z) (d := r₁ + z.re)
      (r := r₁ / 8) (R := 2 * r₁ + R) (by linarith [hz.1]) (by positivity) (chart.distance z hzW)
      (by linarith [hz.2.1])
    refine ⟨compact.of_isClosed_subset
      (intrinsic_surface_closed_ball_isClosed g (Φ z) (by positivity)) subset, ?_⟩
    exact tube (r₁ + z.re) ⟨by linarith [hz.1], by linarith [hz.2.1]⟩ (θ₁ + z.im)
      ⟨by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩
  have potentialBound (z : ℂ) (hz : z ∈ almostFlatStrip L R) :
      0 ≤ almostFlatPotential J z ∧ almostFlatPotential J z ≤ almostFlatScaleHalfStableBound / r₁ ^ 2 :=
    almost_flat_scale_half_stable_potential g smooth isometric regular minimal nonpositive
      (c := 1 / 2) le_rfl halfStable chart.openW chart.diffeo chart.smoothJ chart.positiveJ
      chart.metric positiveR₁ closedW (fun z hz => (tubeBall z hz).1) (fun z hz => (tubeBall z hz).2)
      z (almostFlatStrip_subset_closedStrip L R hz)
  have into : Φ '' almostFlatStrip L R ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    apply (tubeBall z (almostFlatStrip_subset_closedStrip L R hz)).2
    show riemannianEDistOf g (Φ z) (Φ z) ≤ _
    rw [riemannianEDistOf_self]
    exact zero_le
  have stability := almost_flat_chart_stability g halfStable chart.openW chart.diffeo chart.smoothJ
    chart.positiveJ chart.metric (isOpen_almostFlatStrip L R) stripW into
  have levelPoint (s : ℝ) : polarParameterCLM (0, s) ∈ W :=
    chart.band _ (by rw [polarParameterCLM_re]) (by rw [polarParameterCLM_re]; exact positiveR.le)
  have densityLine (s : ℝ) : J (polarParameterCLM (0, s)) =
      almostFlatScalePolarDensity g y (polarParameterCLM (r₁, θ₁ + s)) := by
    rw [chart.density _ (levelPoint s), polarParameterCLM_re, polarParameterCLM_im, add_zero]
  have radialLine (s : ℝ) : radialPartial J (polarParameterCLM (0, s)) =
      radialPartial (almostFlatScalePolarDensity g y) (polarParameterCLM (r₁, θ₁ + s)) := by
    rw [chart.radial _ (levelPoint s), polarParameterCLM_re, polarParameterCLM_im, add_zero]
  have endpoint : θ₁ + L = θ₂ := by rw [hL]; ring
  have lengthEq : almostFlatLevelLength J 0 L 0 = 1 * m₁ * r₁ := by
    unfold almostFlatLevelLength
    simp_rw [densityLine]
    rw [intervalIntegral.integral_comp_add_left
      (fun θ => almostFlatScalePolarDensity g y (polarParameterCLM (r₁, θ))) θ₁, add_zero, endpoint,
      length, one_mul]
  have turningEq : almostFlatLevelCurvature J 0 L 0 ≤ C₀ * m₁ := by
    unfold almostFlatLevelCurvature
    simp_rw [radialLine]
    rw [intervalIntegral.integral_comp_add_left
      (fun θ => radialPartial (almostFlatScalePolarDensity g y) (polarParameterCLM (r₁, θ))) θ₁,
      add_zero, endpoint]
    exact turning
  have geodesic (s : ℝ) (_ : s ∈ Icc 0 L) :
      J (polarParameterCLM (0, s)) ≤ 2 * r₁ * radialPartial J (polarParameterCLM (0, s)) := by
    have bound := chart.geodesic _ (levelPoint s)
    rw [polarParameterCLM_re, add_zero] at bound
    have positive := chart.positiveJ (polarParameterCLM (0, s))
    have slope : 0 < radialPartial J (polarParameterCLM (0, s)) := by
      by_contra nonpositiveSlope
      push Not at nonpositiveSlope
      nlinarith
    nlinarith
  have base (s : ℝ) (_ : s ∈ Icc 0 L) :
      ‖coordinateToEuclidean ((Y ∘ Φ) (polarParameterCLM (0, s)))‖ ≤ 2 * r₁ := by
    have bound := almost_flat_scale_polar_extrinsic g smooth isometric y domain positiveR₁.le
      (by linarith : r₁ < 2 * r₁ + R) (θ₁ + s)
    rw [origin, map_zero, sub_zero] at bound
    have value : (Y ∘ Φ) (polarParameterCLM (0, s)) = Y (almostFlatScalePolarPoint g y r₁ (θ₁ + s)) := by
      simp only [Function.comp_apply, pointΦ, polarParameterCLM_re, polarParameterCLM_im, add_zero]
    rw [value]
    linarith
  obtain ⟨T, Ψc, u, α, graph, hinjΨc, location⟩ :=
    cm2_almost_flat_sector_statement_injective hω (half_pos hε) N (c := 1 / 2) (Λ := 1) (K₀ := C₀)
      (Cs := almostFlatScaleHalfStableBound) le_rfl one_pos (Y ∘ Φ) J W r₁ L positiveR₁ positiveL
      fermi lengthEq geodesic turningEq base potentialBound stability
  have positiveInner : 0 < Ω₁ * r₁ := mul_pos positiveΩ positiveR₁
  have subRegion : almostFlatLogRegion (Ω₁ * r₁) (ω₀ * Ω₁ * r₁) α N ⊆
      almostFlatLogRegion (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α N := by
    intro w hw
    have positiveOuter : 0 < ω₀ * Ω₁ * r₁ := by positivity
    have l1 : Real.log (Ω₁ * r₁ / 2) < Real.log (Ω₁ * r₁) :=
      Real.log_lt_log (by positivity) (by linarith)
    have l2 : Real.log (ω₀ * Ω₁ * r₁) < Real.log (2 * ω₀ * Ω₁ * r₁) :=
      Real.log_lt_log positiveOuter (by linarith)
    exact ⟨l1.trans hw.1, hw.2.1.trans l2, hw.2.2.1, hw.2.2.2⟩
  have inW (w : ℂ) (hw : w ∈ almostFlatLogRegion (Ω₁ * r₁) (ω₀ * Ω₁ * r₁) α N) : Ψc w ∈ W :=
    stripW (location w (subRegion hw)).1
  -- Injectivity of `Φ` on `almostFlatStrip L R`
  have hΦinj : InjOn Φ (almostFlatStrip L R) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hball₁ : polarCartesian (polarParameterCLM (r₁ + z₁.re, θ₁ + z₁.im)) ∈
        ball (0 : ℂ) (2 * r₁ + R) := by
      rw [mem_ball_zero_iff, polarCartesian_parameter_norm (by linarith [hz₁.1])]
      linarith [hz₁.2.1]
    have hball₂ : polarCartesian (polarParameterCLM (r₁ + z₂.re, θ₁ + z₂.im)) ∈
        ball (0 : ℂ) (2 * r₁ + R) := by
      rw [mem_ball_zero_iff, polarCartesian_parameter_norm (by linarith [hz₂.1])]
      linarith [hz₂.2.1]
    have hpolarEq := normal.injective hball₁ hball₂ heq
    have hpair := cm2_polarCartesian_injOn_strip (θ₁ := θ₁) (by linarith [hz₁.1])
      (by linarith [hz₂.1]) ⟨by linarith [hz₁.2.2.1], by linarith [hz₁.2.2.2, hL, hwidth]⟩
      ⟨by linarith [hz₂.2.2.1], by linarith [hz₂.2.2.2, hL, hwidth]⟩ hpolarEq
    exact Complex.ext (by linarith [hpair.1]) (by linarith [hpair.2])
  refine ⟨T, Φ ∘ Ψc, u, α, ⟨graph.orthogonal, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · apply ContinuousOn.comp (t := W) ?_ (graph.continuous.mono subRegion) inW
    intro z hz
    exact (chart.diffeo ⟨z, hz⟩).contMDiffAt.continuousAt.continuousWithinAt
  · intro w hw; exact graph.graph w (subRegion hw)
  · intro w hw; exact graph.smooth w (subRegion hw)
  · intro w hw; exact graph.minimal w (subRegion hw)
  · intro w hw
    have h := graph.gradient w (subRegion hw)
    nlinarith [mul_nonneg (sq_nonneg ε) (Real.exp_pos (2 * w.re)).le]
  · intro w hw
    have h := graph.curvature w (subRegion hw)
    rw [scaleEq _ (inW w hw)] at h
    show Real.sqrt 2 * surfaceCurvatureScale Y (Φ (Ψc w)) * Real.exp w.re ≤ ε
    linarith
  · intro w₁ hw₁ w₂ hw₂ heq
    have hzEq := hΦinj (location w₁ (subRegion hw₁)).1 (location w₂ (subRegion hw₂)).1 heq
    exact hinjΨc (subRegion hw₁) (subRegion hw₂) hzEq
  · intro w hw
    have inside := (location w (subRegion hw)).1
    exact ⟨r₁ + (Ψc w).re, ⟨by linarith [inside.1], by linarith [inside.2.1]⟩, θ₁ + (Ψc w).im,
      ⟨by linarith [inside.2.2.1], by linarith [inside.2.2.2, hL]⟩, rfl⟩
  · -- Distance witness from the center `y` using `chart.distance`: `r₁ + (Ψc w₀).re < 4 Ω₁ r₁`
    let w₀ : ℂ := ⟨Real.log (3 * (Ω₁ * r₁) / 2), α + Real.pi⟩
    have castN : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    have member : w₀ ∈ almostFlatLogRegion (Ω₁ * r₁) (ω₀ * Ω₁ * r₁) α N := by
      refine ⟨Real.log_lt_log positiveInner (by linarith), Real.log_lt_log (by positivity) ?_,
        by simp only [w₀]; linarith [Real.pi_pos], by simp only [w₀]; nlinarith [Real.pi_pos]⟩
      have : 3 * (Ω₁ * r₁) / 2 < ω₀ * (Ω₁ * r₁) := by nlinarith
      linarith [this]
    obtain ⟨inside, reBound⟩ := location w₀ (subRegion member)
    have expValue : Real.exp w₀.re = 3 * (Ω₁ * r₁) / 2 := Real.exp_log (by positivity)
    rw [expValue] at reBound
    refine ⟨w₀, member, ?_⟩
    have hdist : riemannianEDistOf g y (Φ (Ψc w₀)) ≤ ENNReal.ofReal (r₁ + (Ψc w₀).re) :=
      chart.distance (Ψc w₀) (stripW inside)
    refine lt_of_le_of_lt hdist ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_)
    nlinarith only [reBound, hΩ12, positiveR₁]

end CM2Thm04SectorGraph
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm2_half_stable_sector_multigraph_injective
