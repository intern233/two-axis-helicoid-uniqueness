import TwoAxisHelicoid.FirstHitNormalGraph
import TwoAxisHelicoid.FirstHitGradient
import TwoAxisHelicoid.HalfStableNormalGraphDomain

/-!
# The first-hit function satisfies the hypotheses of CM II Lemma 2.6

Let `X` be a conformal chart of the base sheet with unit normal `n = harmonicChartNormal X`, and
`S` the surface. The first-hit height (`firstHitHeight`) of the normal lines of `X` on `S`, cut
off at `ρ`, is

  `u(z) = inf {t ∈ (0, ρ] : X z + t n z ∈ S}`.

`first_hit_lemma_two_six_at`: at a point `z₀` whose first hit `t₀ < ρ` is transversal, lands on
a parametrized sheet `Y = Y_M ∘ σ` of an embedded minimal surface, and has the usual local
structure (`first_hit_eq_transverse_solution`), the function `u` satisfies the three pointwise
hypotheses of CM II Lemma 2.6 at `z₀`:

* `u` is smooth at `z₀` (it agrees near `z₀` with the inverse-function solution);
* the normal graph `X + u n` is minimal at `z₀` (`embedded_minimal_surface_parameter`);
* `|u||A| + |∇u| ≤ 4d + 8ρ ≤ 1/100`, where `d` bounds the tilt between `n(z₀)` and the hit normal
  (`normal_graph_derivative_identity`, `normal_graph_small_of_tilt`) and `|A| ≤ 2`.

The tilt `d` is supplied by `first_hit_normal_tilt` (CM II (2.12)).

`first_hit_domain_half_stable`: if the pointwise conclusions hold on an open `N` of a conformal
harmonic parametrization, then `N` is `½`-stable (CM II Lemma 2.6 for the first-hit function,
via `positive_normal_graph_domain_half_stable`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Filter Topology Set Metric Complex InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Analysis
open scoped ContDiff Manifold

/-- The first-hit height of the normal lines of `X` on `S`, cut off at `ρ`. -/
def firstHitHeight (S : Set (Fin 3 → ℝ)) (X n : ℂ → Fin 3 → ℝ) (ρ : ℝ) (z : ℂ) : ℝ :=
  sInf {t : ℝ | t ∈ Ioc 0 ρ ∧ X z + t • n z ∈ S}

/-- A hit at height `t ∈ (0, ρ]` with no hit below it is the first hit. -/
theorem firstHitHeight_eq_of_first {S : Set (Fin 3 → ℝ)} {X n : ℂ → Fin 3 → ℝ} {ρ t : ℝ}
    {z : ℂ} (ht : 0 < t) (htρ : t ≤ ρ) (hit : X z + t • n z ∈ S)
    (first : ∀ s ∈ Ioo 0 t, X z + s • n z ∉ S) : firstHitHeight S X n ρ z = t := by
  apply IsLeast.csInf_eq
  refine ⟨⟨⟨ht, htρ⟩, hit⟩, ?_⟩
  rintro s ⟨⟨hs0, _⟩, hsS⟩
  by_contra hlt
  exact first s ⟨hs0, lt_of_not_ge hlt⟩ hsS

/-- **The first-hit function satisfies CM II Lemma 2.6's pointwise hypotheses.** -/
theorem first_hit_lemma_two_six_at {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {YM : M → Fin 3 → ℝ} (embedded : Topology.IsEmbedding YM)
    (regular : ∀ q, RegularImmersionChart YM (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (YM ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {S : Set (Fin 3 → ℝ)} {X : ℂ → Fin 3 → ℝ} {σM : ℂ → M} {z₀ w₁ : ℂ} {t₀ ρ r₀ : ℝ}
    (hX : ContDiffAt ℝ ∞ X z₀) (hn : ContDiffAt ℝ ∞ (harmonicChartNormal X) z₀)
    (hY : ContDiffAt ℝ ∞ (YM ∘ σM) w₁)
    (ht₀ : 0 < t₀) (htρ : t₀ < ρ)
    (hit : X z₀ + t₀ • harmonicChartNormal X z₀ = (YM ∘ σM) w₁)
    (first : ∀ s ∈ Ioo 0 t₀, X z₀ + s • harmonicChartNormal X z₀ ∉ S)
    (T₁ : (ℂ × ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (hT₁ : ∀ v : ℂ, ∀ s : ℝ, T₁ (v, s) = fderiv ℝ (YM ∘ σM) w₁ v - s • harmonicChartNormal X z₀)
    (T₀ : (ℂ × ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (hT₀ : ∀ v : ℂ, ∀ s : ℝ, T₀ (v, s) = fderiv ℝ X z₀ v - s • harmonicChartNormal X z₀)
    (surfaceY : ∀ᶠ w in 𝓝 w₁, (YM ∘ σM) w ∈ S)
    (localY : ∀ V ∈ 𝓝 w₁, ∀ᶠ q in 𝓝 ((YM ∘ σM) w₁), q ∈ S → ∃ w ∈ V, q = (YM ∘ σM) w)
    (localX : ∀ V ∈ 𝓝 z₀, ∀ᶠ q in 𝓝 (X z₀), q ∈ S → ∃ w ∈ V, q = X w)
    (compactS : IsCompact (S ∩ closedBall (X z₀) r₀))
    (hr₀ : t₀ * ‖harmonicChartNormal X z₀‖ < r₀)
    -- the conformal chart at `z₀`
    (hlam : 0 < normalGraphChartMetric X z₀)
    (hB : fderiv ℝ X z₀ I ⬝ᵥ fderiv ℝ X z₀ I = normalGraphChartMetric X z₀)
    (hAn : fderiv ℝ X z₀ 1 ⬝ᵥ harmonicChartNormal X z₀ = 0)
    (hBn : fderiv ℝ X z₀ I ⬝ᵥ harmonicChartNormal X z₀ = 0)
    (hnunit : harmonicChartNormal X z₀ ⬝ᵥ harmonicChartNormal X z₀ = 1)
    (curvature : jacobiPotentialDensity X z₀ ≤ 4 * normalGraphChartMetric X z₀)
    -- the hit normal and the tilt
    {N₁ : Fin 3 → ℝ} (hN₁ : N₁ ⬝ᵥ N₁ = 1) (normalY : ∀ v, fderiv ℝ (YM ∘ σM) w₁ v ⬝ᵥ N₁ = 0)
    {σ d : ℝ} (hσ : σ ^ 2 = 1)
    (tilt : (N₁ - σ • harmonicChartNormal X z₀) ⬝ᵥ (N₁ - σ • harmonicChartNormal X z₀) ≤ d ^ 2)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (numeric : 4 * d + 4 * (2 * ρ) ≤ 1 / 100) :
    ContDiffAt ℝ ∞ (firstHitHeight S X (harmonicChartNormal X) ρ) z₀ ∧
      0 < firstHitHeight S X (harmonicChartNormal X) ρ z₀ ∧
      coordinateMeanCurvature (fun w => X w +
        firstHitHeight S X (harmonicChartNormal X) ρ w • harmonicChartNormal X w) z₀ = 0 ∧
      |firstHitHeight S X (harmonicChartNormal X) ρ z₀| *
          Real.sqrt (jacobiPotentialDensity X z₀ / normalGraphChartMetric X z₀) +
        Real.sqrt (((fderiv ℝ (firstHitHeight S X (harmonicChartNormal X) ρ) z₀ 1) ^ 2 +
          (fderiv ℝ (firstHitHeight S X (harmonicChartNormal X) ρ) z₀ I) ^ 2) /
            normalGraphChartMetric X z₀) ≤ 1 / 100 := by
  set n := harmonicChartNormal X with hndef
  set Y := YM ∘ σM with hYdef
  set u := firstHitHeight S X n ρ with hudef
  -- the first hit is the inverse-function solution
  obtain ⟨t, ht0, htsmooth, hev⟩ := first_hit_eq_transverse_solution hX hn hY ht₀ hit first T₁ hT₁
    T₀ hT₀ surfaceY localY localX compactS hr₀
  obtain ⟨w, t', hw0, ht'0, hw, ht', rel⟩ := local_normal_graph_of_transverse hX hn hY hit T₁ hT₁
  obtain ⟨U₁, hU₁, uniq₁⟩ := normal_line_solutions_unique (t₀ := t₀) hX hn hY T₁ hT₁
  obtain ⟨ε, εpos, hε⟩ := Metric.mem_nhds_iff.mp hU₁
  obtain ⟨η, ηpos, hη⟩ := Metric.eventually_nhds_iff.mp (localY _ (ball_mem_nhds w₁ εpos))
  have triple {z w' : ℂ} {s : ℝ} (h1 : dist z z₀ < ε) (h2 : dist w' w₁ < ε)
      (h3 : dist s t₀ < ε) : (z, (w', s)) ∈ ball ((z₀, (w₁, t₀)) : ℂ × (ℂ × ℝ)) ε := by
    rw [mem_ball, Prod.dist_eq, Prod.dist_eq]
    exact max_lt h1 (max_lt h2 h3)
  have graphCont : ContinuousAt (fun z => X z + t z • n z) z₀ :=
    hX.continuousAt.add (htsmooth.continuousAt.smul hn.continuousAt)
  have graphNear : ∀ᶠ z in 𝓝 z₀, X z + t z • n z ∈ ball (Y w₁) η := by
    have := graphCont.eventually (ball_mem_nhds (X z₀ + t z₀ • n z₀) ηpos)
    rw [ht0, hit] at this
    exact this
  have tNear : ∀ᶠ z in 𝓝 z₀, dist (t z) t₀ < min ε (ρ - t₀) := by
    have := htsmooth.continuousAt.eventually
      (ball_mem_nhds (t z₀) (lt_min εpos (show (0:ℝ) < ρ - t₀ by linarith)))
    rw [ht0] at this
    exact this
  have t'Near : ∀ᶠ z in 𝓝 z₀, dist (t' z) t₀ < ε := by
    have := ht'.continuousAt.eventually (ball_mem_nhds (t' z₀) εpos)
    rw [ht'0] at this
    exact this
  have wNear : ∀ᶠ z in 𝓝 z₀, dist (w z) w₁ < ε := by
    have := hw.continuousAt.eventually (ball_mem_nhds (w z₀) εpos)
    rw [hw0] at this
    exact this
  have same : t =ᶠ[𝓝 z₀] t' := by
    filter_upwards [hev, graphNear, tNear, t'Near, wNear, rel, ball_mem_nhds z₀ εpos]
      with z hz hball htz ht'z hwz relz hzz
    obtain ⟨_, hS, _⟩ := hz
    obtain ⟨w'', hw'', hq⟩ := hη (mem_ball.mp hball) hS
    have eq := uniq₁ (z, (w'', t z))
      (hε (triple hzz (mem_ball.mp hw'') (lt_of_lt_of_le htz (min_le_left _ _))))
      (z, (w z, t' z)) (hε (triple hzz hwz ht'z)) rfl hq relz
    exact congrArg (fun p : ℂ × (ℂ × ℝ) => p.2.2) eq
  have uEq : u =ᶠ[𝓝 z₀] t := by
    filter_upwards [hev, tNear] with z hz htz
    obtain ⟨tpos, hS, hfirst⟩ := hz
    have htle : t z ≤ ρ := by
      have := lt_of_lt_of_le htz (min_le_right _ _)
      rw [Real.dist_eq, abs_lt] at this
      linarith
    exact firstHitHeight_eq_of_first tpos htle hS hfirst
  have uEq' : u =ᶠ[𝓝 z₀] t' := uEq.trans same
  have u0 : u z₀ = t₀ := by rw [uEq.eq_of_nhds, ht0]
  have usmooth : ContDiffAt ℝ ∞ u z₀ := ht'.congr_of_eventuallyEq uEq'
  have rel' : ∀ᶠ z in 𝓝 z₀, X z + u z • n z = Y (w z) := by
    filter_upwards [uEq', rel] with z hz relz
    rw [hz]
    exact relz
  -- minimality
  have minimalAt : coordinateMeanCurvature (fun w => X w + u w • n w) z₀ = 0 := by
    have graphSmooth : ContDiffAt ℝ ∞ (fun z => X z + u z • n z) z₀ := hX.add (usmooth.smul hn)
    have sameF : (fun z => X z + u z • n z) =ᶠ[𝓝 z₀] YM ∘ (σM ∘ w) := by
      filter_upwards [rel'] with z hz
      exact hz
    have surfaceSmooth : ContDiffAt ℝ ∞ (YM ∘ (σM ∘ w)) z₀ :=
      graphSmooth.congr_of_eventuallyEq sameF.symm
    rw [coordinateMeanCurvature_congr sameF]
    exact embedded_minimal_surface_parameter embedded regular minimal surfaceSmooth
  -- smallness
  have hYw : DifferentiableAt ℝ Y (w z₀) := by
    rw [hw0]; exact hY.differentiableAt (by simp)
  have normalY' : ∀ v, fderiv ℝ Y (w z₀) v ⬝ᵥ N₁ = 0 := by rw [hw0]; exact normalY
  have id1 := normal_graph_derivative_identity (hX.differentiableAt (by simp))
    (hn.differentiableAt (by simp)) (usmooth.differentiableAt (by simp))
    (hw.differentiableAt (by simp)) hYw rel' normalY' 1
  have idI := normal_graph_derivative_identity (hX.differentiableAt (by simp))
    (hn.differentiableAt (by simp)) (usmooth.differentiableAt (by simp))
    (hw.differentiableAt (by simp)) hYw rel' normalY' I
  have hA : fderiv ℝ X z₀ 1 ⬝ᵥ fderiv ℝ X z₀ 1 = normalGraphChartMetric X z₀ := rfl
  have hue : u z₀ ^ 2 * (fderiv ℝ n z₀ 1 ⬝ᵥ fderiv ℝ n z₀ 1 + fderiv ℝ n z₀ I ⬝ᵥ fderiv ℝ n z₀ I) ≤
      (2 * ρ) ^ 2 * normalGraphChartMetric X z₀ := by
    have hP : fderiv ℝ n z₀ 1 ⬝ᵥ fderiv ℝ n z₀ 1 + fderiv ℝ n z₀ I ⬝ᵥ fderiv ℝ n z₀ I =
        jacobiPotentialDensity X z₀ := rfl
    rw [hP, u0]
    have h1 : t₀ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ ht₀.le htρ.le 2
    have hP0 : 0 ≤ jacobiPotentialDensity X z₀ := by
      rw [← hP]
      exact add_nonneg (dotProduct_self_nonneg_fin3 _) (dotProduct_self_nonneg_fin3 _)
    calc t₀ ^ 2 * jacobiPotentialDensity X z₀ ≤ ρ ^ 2 * jacobiPotentialDensity X z₀ :=
          mul_le_mul_of_nonneg_right h1 hP0
      _ ≤ ρ ^ 2 * (4 * normalGraphChartMetric X z₀) :=
          mul_le_mul_of_nonneg_left curvature (sq_nonneg ρ)
      _ = (2 * ρ) ^ 2 * normalGraphChartMetric X z₀ := by ring
  have hρ0 : 0 ≤ 2 * ρ := by linarith
  have small := normal_graph_small_of_tilt hlam hA hB hAn hBn hnunit hN₁ hσ tilt hd hd1 hρ0 hue
    id1 idI
  refine ⟨usmooth, by rw [u0]; exact ht₀, minimalAt, ?_⟩
  have hPdef : jacobiPotentialDensity X z₀ =
      fderiv ℝ n z₀ 1 ⬝ᵥ fderiv ℝ n z₀ 1 + fderiv ℝ n z₀ I ⬝ᵥ fderiv ℝ n z₀ I := rfl
  rw [hPdef]
  linarith

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private local instance firstHitDomainLocallyCompact (N : TopologicalSpace.Opens ℂ) :
    LocallyCompactSpace N :=
  N.isOpen.locallyCompactSpace
private local instance firstHitDomainSigmaCompact (N : TopologicalSpace.Opens ℂ) :
    SigmaCompactSpace N := by infer_instance

open scoped RealInnerProductSpace in
/-- **CM II Lemma 2.6 for the first-hit function.** -/
theorem first_hit_domain_half_stable (N : TopologicalSpace.Opens ℂ)
    {U : ℂ → EuclideanSpace ℝ (Fin 3)} (smooth : ContDiffOn ℝ ∞ U N)
    (harmonic : ∀ z ∈ N, HarmonicAt U z)
    (conformal : ∀ z ∈ N, ⟪fderiv ℝ U z 1, fderiv ℝ U z I⟫ = 0 ∧
      ‖fderiv ℝ U z 1‖ = ‖fderiv ℝ U z I‖)
    (regular : ∀ z ∈ N, Function.Injective (fderiv ℝ U z))
    {S : Set (Fin 3 → ℝ)} {ρ : ℝ}
    (pointwise : ∀ z ∈ N,
      ContDiffAt ℝ ∞ (firstHitHeight S (surfaceCartesianEquiv ∘ U)
        (harmonicChartNormal (surfaceCartesianEquiv ∘ U)) ρ) z ∧
      0 < firstHitHeight S (surfaceCartesianEquiv ∘ U)
        (harmonicChartNormal (surfaceCartesianEquiv ∘ U)) ρ z ∧
      coordinateMeanCurvature (fun w => (surfaceCartesianEquiv ∘ U) w +
        firstHitHeight S (surfaceCartesianEquiv ∘ U)
          (harmonicChartNormal (surfaceCartesianEquiv ∘ U)) ρ w •
          harmonicChartNormal (surfaceCartesianEquiv ∘ U) w) z = 0 ∧
      |firstHitHeight S (surfaceCartesianEquiv ∘ U)
          (harmonicChartNormal (surfaceCartesianEquiv ∘ U)) ρ z| *
          Real.sqrt (jacobiPotentialDensity (surfaceCartesianEquiv ∘ U) z /
            normalGraphChartMetric (surfaceCartesianEquiv ∘ U) z) +
        Real.sqrt (((fderiv ℝ (firstHitHeight S (surfaceCartesianEquiv ∘ U)
            (harmonicChartNormal (surfaceCartesianEquiv ∘ U)) ρ) z 1) ^ 2 +
          (fderiv ℝ (firstHitHeight S (surfaceCartesianEquiv ∘ U)
            (harmonicChartNormal (surfaceCartesianEquiv ∘ U)) ρ) z I) ^ 2) /
            normalGraphChartMetric (surfaceCartesianEquiv ∘ U) z) ≤ 1 / 100)
    {φ : N → ℝ} (smoothφ : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ φ) (compactφ : HasCompactSupport φ) :
    0 ≤ intrinsicJacobiEnergy (euclideanChartMetric N U smooth regular)
      (fun x => -surfaceGaussianCurvature (euclideanChartMetric N U smooth regular) x) φ :=
  positive_normal_graph_domain_half_stable N smooth harmonic conformal regular
    (fun z hz => (pointwise z hz).1.contDiffWithinAt) (fun z hz => (pointwise z hz).2.1)
    (fun z hz => (pointwise z hz).2.2.2) (fun z hz => (pointwise z hz).2.2.1) smoothφ compactφ

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.first_hit_lemma_two_six_at
#print axioms TwoAxisHelicoid.first_hit_domain_half_stable
