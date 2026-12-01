import TwoAxisHelicoid.FirstHitDisk
import TwoAxisHelicoid.CM2Lemma215Transfer
import TwoAxisHelicoid.CM2Cor213DeltaStability

/-!
# PStar Surface Bridge, Module 2A: Scale-Invariant Unbounded First-Hit `½`-Stability

Generalizes `FirstHitAssembly` and `FirstHitDisk` to the **unbounded, scale-free first-hit height**
`pstarFirstHitHeight S X n z := sInf {t : ℝ | 0 < t ∧ X z + t • n z ∈ S}` relative to an arbitrary
closed subsurface `S_cl ⊆ M` (`S_E := Y '' S_cl`), allowing the local curvature scale `B(m₀) > 0`
to vary arbitrarily from point to point across an open set `Ω_M ⊆ M`!

Because `pstarFirstHitHeight` is completely independent of the cutoff radius `ρ(m₀)`, every point
of `Ω_M` shares the **exact same global positive normal graph `u`**, eliminating variable-scale
overlap patching and yielding `½`-stability on all of `Ω_M` in a single shot via
`positive_normal_graph_chart_local_half_stable`:

* `pstarFirstHitHeight`, `pstarFirstHitHeight_eq_of_first`, `pstar_first_hit_attained_sub`
* `pstar_first_hit_lemma_two_six_at_unbounded`: scale-invariant Lemma 2.6 pointwise estimates at `z₀`
* `pstar_first_hit_disk_at_scaled`: local scale `B > 0` criterion on `S_E = Y '' S_cl`
* `pstar_surface_unbounded_first_hit_half_stable`: global variable-scale `½`-stability on `Ω_M ⊆ M`
* `pstar_conformal_disk_aligned_normal`: aligns a conformal disk `X : ball 0 1 → range Y` so that
  `coordinateToEuclidean (harmonicChartNormal X z) = N (Φ z)` everywhere on `ball 0 1`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceFirstHit

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ## 1. Unbounded first-hit height and attainment on a closed subsurface `S_cl ⊆ M` -/

/-- Scale-free unbounded first-hit height along the positive normal ray `{X z + t • n z : t > 0}`. -/
def pstarFirstHitHeight (S : Set (Fin 3 → ℝ)) (X n : ℂ → Fin 3 → ℝ) (z : ℂ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ X z + t • n z ∈ S}

theorem pstarFirstHitHeight_eq_of_first {S : Set (Fin 3 → ℝ)} {X n : ℂ → Fin 3 → ℝ} {t : ℝ}
    {z : ℂ} (ht : 0 < t) (hit : X z + t • n z ∈ S)
    (first : ∀ s ∈ Ioo 0 t, X z + s • n z ∉ S) :
    pstarFirstHitHeight S X n z = t := by
  apply IsLeast.csInf_eq
  refine ⟨⟨ht, hit⟩, ?_⟩
  rintro s ⟨hs0, hsS⟩
  by_contra hlt
  exact first s ⟨hs0, lt_of_not_ge hlt⟩ hsS

/-- Image of a closed subset of `M` under an embedding `Y : M → ℝ³` intersects a closed ball
in a compact set whenever `range Y` does. -/
theorem pstar_image_closed_compact_inter {M : Type*} [TopologicalSpace M]
    {Y : M → Fin 3 → ℝ} (embedded : IsEmbedding Y) {S_cl : Set M} (hS : IsClosed S_cl)
    {c : Fin 3 → ℝ} {ρ : ℝ} (hcomp : IsCompact (range Y ∩ closedBall c ρ)) :
    IsCompact ((Y '' S_cl) ∩ closedBall c ρ) := by
  obtain ⟨F, hFclosed, hFpre⟩ := embedded.isInducing.isClosed_iff.mp hS
  have himg : Y '' S_cl = F ∩ range Y := by
    ext y; constructor
    · rintro ⟨m, hm, rfl⟩
      have hmF : Y m ∈ F := by rw [← hFpre] at hm; exact hm
      exact ⟨hmF, m, rfl⟩
    · rintro ⟨hyF, m, rfl⟩
      refine ⟨m, ?_, rfl⟩
      rw [← hFpre]; exact hyF
  have heq : (Y '' S_cl) ∩ closedBall c ρ = F ∩ (range Y ∩ closedBall c ρ) := by
    rw [himg]
    exact Set.inter_assoc F (range Y) (closedBall c ρ)
  rw [heq]
  exact hcomp.inter_left hFclosed

/-- Attainment of the positive first hit along a normal ray on a closed subsurface `S_cl ⊆ M`. -/
theorem pstar_first_hit_attained_sub {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {N : M → SurfaceEuclideanSpace}
    (embedded : IsEmbedding Y) (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {p₁ : M} {B R₁ : ℝ} (G₁ : UniformTangentGraph Y N p₁ B R₁) (unit₁ : ‖N p₁‖ = 1)
    (R₁pos : 0 < R₁) {n : Fin 3 → ℝ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (normal : coordinateToEuclidean n = ε • N p₁) (nNorm : ‖n‖ ≤ 1)
    {S_cl : Set M} {ρ ρ' : ℝ}
    (compact : IsCompact ((Y '' S_cl) ∩ closedBall (Y p₁) ρ')) (hρ' : ρ ≤ ρ')
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo 0 ρ) (hit₁ : Y p₁ + t₁ • n ∈ Y '' S_cl) :
    ∃ t₀ ∈ Ioo 0 ρ,
      (∃ p₂ ∈ S_cl, Y p₂ = Y p₁ + t₀ • n) ∧
      ∀ s ∈ Ioo 0 t₀, Y p₁ + s • n ∉ Y '' S_cl := by
  obtain ⟨δ, δpos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Ioo (0 : ℝ) δ, Y p₁ + s • n ∉ range Y := by
    have openO := G₁.parameter_image_isOpen embedded regular unit₁
    have memO : p₁ ∈ G₁.parameter '' ball 0 R₁ := ⟨0, mem_ball_self R₁pos, G₁.center⟩
    have nhdsO := openO.mem_nhds memO
    rw [embedded.isInducing.nhds_eq_comap p₁] at nhdsO
    obtain ⟨W, hW, hWsub⟩ := mem_comap.mp nhdsO
    obtain ⟨δ, δpos, hδW⟩ := Metric.mem_nhds_iff.mp hW
    refine ⟨δ, δpos, ?_⟩
    rintro s ⟨hs0, hsδ⟩ ⟨m, hm⟩
    have inW : Y m ∈ W := by
      apply hδW
      rw [mem_ball, hm, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hs0.le]
      calc s * ‖n‖ ≤ s * 1 := mul_le_mul_of_nonneg_left nNorm hs0.le
        _ < δ := by rw [mul_one]; exact hsδ
    have onSheet := hWsub inW
    have hitm : coordinateToEuclidean (Y m) =
        coordinateToEuclidean (Y p₁) + (s * ε) • N p₁ := by
      rw [hm, map_add, map_smul, normal, smul_smul]
    have hsε : s * ε ≠ 0 :=
      mul_ne_zero hs0.ne' (by rcases hε with h | h <;> rw [h] <;> norm_num)
    exact normal_hit_not_on_sheet G₁ unit₁ hsε hitm onSheet
  have hδ_sub : ∀ s ∈ Ioo (0 : ℝ) δ, Y p₁ + s • n ∉ Y '' S_cl :=
    fun s hs ⟨m, _, hm⟩ => hδ s hs ⟨m, hm⟩
  have t₁δ : δ ≤ t₁ := by
    by_contra hlt
    exact hδ_sub t₁ ⟨ht₁.1, lt_of_not_ge hlt⟩ hit₁
  have inBall : ∀ s, 0 ≤ s → s ≤ ρ → Y p₁ + s • n ∈ closedBall (Y p₁) ρ' := by
    intro s hs0 hsρ
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0]
    calc s * ‖n‖ ≤ s * 1 := mul_le_mul_of_nonneg_left nNorm hs0
      _ ≤ ρ' := by rw [mul_one]; linarith only [hsρ, hρ']
  let H : Set ℝ := Icc (δ / 2) t₁ ∩
    (fun t : ℝ => Y p₁ + t • n) ⁻¹' ((Y '' S_cl) ∩ closedBall (Y p₁) ρ')
  have Hcompact : IsCompact H :=
    isCompact_Icc.inter_right (compact.isClosed.preimage
      (continuous_const.add (continuous_id.smul continuous_const)))
  have Hne : t₁ ∈ H :=
    ⟨⟨by linarith only [δpos, t₁δ], le_rfl⟩, hit₁, inBall t₁ ht₁.1.le ht₁.2.le⟩
  obtain ⟨⟨h1, h2⟩, ⟨⟨p₂, hp₂S, hp₂eq⟩, _⟩⟩ := Hcompact.sInf_mem ⟨t₁, Hne⟩
  refine ⟨sInf H, ⟨by linarith only [δpos, h1], lt_of_le_of_lt h2 ht₁.2⟩, ⟨p₂, hp₂S, hp₂eq⟩, ?_⟩
  rintro s ⟨hs0, hst⟩ hsY
  by_cases hsδ : s < δ
  · exact hδ_sub s ⟨hs0, hsδ⟩ hsY
  · have hsH : s ∈ H :=
      ⟨⟨by linarith only [not_lt.mp hsδ, δpos], by linarith only [hst, h2]⟩, hsY,
        inBall s hs0.le (by linarith only [hst, h2, ht₁.2])⟩
    have := csInf_le Hcompact.bddBelow hsH
    linarith only [hst, this]

/-! ## 2. Scale-invariant Lemma 2.6 pointwise estimates for `pstarFirstHitHeight` -/

/-- Scale-invariant version of `first_hit_lemma_two_six_at` for the unbounded first-hit height
`pstarFirstHitHeight S X (harmonicChartNormal X)` at an arbitrary local curvature scale `Amax ≥ 0`. -/
theorem pstar_first_hit_lemma_two_six_at_unbounded {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {YM : M → Fin 3 → ℝ} (embedded : Topology.IsEmbedding YM)
    (regular : ∀ q, RegularImmersionChart YM (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (YM ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {S : Set (Fin 3 → ℝ)} {X : ℂ → Fin 3 → ℝ} {σM : ℂ → M} {z₀ w₁ : ℂ} {t₀ ρ r₀ Amax : ℝ}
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
    (hlam : 0 < normalGraphChartMetric X z₀)
    (hB : fderiv ℝ X z₀ I ⬝ᵥ fderiv ℝ X z₀ I = normalGraphChartMetric X z₀)
    (hAn : fderiv ℝ X z₀ 1 ⬝ᵥ harmonicChartNormal X z₀ = 0)
    (hBn : fderiv ℝ X z₀ I ⬝ᵥ harmonicChartNormal X z₀ = 0)
    (hnunit : harmonicChartNormal X z₀ ⬝ᵥ harmonicChartNormal X z₀ = 1)
    (hAmax : 0 ≤ Amax)
    (curvature : jacobiPotentialDensity X z₀ ≤ Amax ^ 2 * normalGraphChartMetric X z₀)
    {N₁ : Fin 3 → ℝ} (hN₁ : N₁ ⬝ᵥ N₁ = 1) (normalY : ∀ v, fderiv ℝ (YM ∘ σM) w₁ v ⬝ᵥ N₁ = 0)
    {σ d : ℝ} (hσ : σ ^ 2 = 1)
    (tilt : (N₁ - σ • harmonicChartNormal X z₀) ⬝ᵥ (N₁ - σ • harmonicChartNormal X z₀) ≤ d ^ 2)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (numeric : 4 * d + 4 * (Amax * ρ) ≤ 1 / 100) :
    ContDiffAt ℝ ∞ (pstarFirstHitHeight S X (harmonicChartNormal X)) z₀ ∧
      0 < pstarFirstHitHeight S X (harmonicChartNormal X) z₀ ∧
      coordinateMeanCurvature (fun w => X w +
        pstarFirstHitHeight S X (harmonicChartNormal X) w • harmonicChartNormal X w) z₀ = 0 ∧
      |pstarFirstHitHeight S X (harmonicChartNormal X) z₀| *
          Real.sqrt (jacobiPotentialDensity X z₀ / normalGraphChartMetric X z₀) +
        Real.sqrt (((fderiv ℝ (pstarFirstHitHeight S X (harmonicChartNormal X)) z₀ 1) ^ 2 +
          (fderiv ℝ (pstarFirstHitHeight S X (harmonicChartNormal X)) z₀ I) ^ 2) /
            normalGraphChartMetric X z₀) ≤ 1 / 100 := by
  set n := harmonicChartNormal X with hndef
  set Y := YM ∘ σM with hYdef
  set u := pstarFirstHitHeight S X n with hudef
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
  have tNear : ∀ᶠ z in 𝓝 z₀, dist (t z) t₀ < ε := by
    have := htsmooth.continuousAt.eventually (ball_mem_nhds (t z₀) εpos)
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
      (hε (triple hzz (mem_ball.mp hw'') htz))
      (z, (w z, t' z)) (hε (triple hzz hwz ht'z)) rfl hq relz
    exact congrArg (fun p : ℂ × (ℂ × ℝ) => p.2.2) eq
  have uEq : u =ᶠ[𝓝 z₀] t := by
    filter_upwards [hev] with z hz
    obtain ⟨tpos, hS, hfirst⟩ := hz
    exact pstarFirstHitHeight_eq_of_first tpos hS hfirst
  have uEq' : u =ᶠ[𝓝 z₀] t' := uEq.trans same
  have u0 : u z₀ = t₀ := by rw [uEq.eq_of_nhds, ht0]
  have usmooth : ContDiffAt ℝ ∞ u z₀ := ht'.congr_of_eventuallyEq uEq'
  have rel' : ∀ᶠ z in 𝓝 z₀, X z + u z • n z = Y (w z) := by
    filter_upwards [uEq', rel] with z hz relz
    rw [hz]
    exact relz
  have minimalAt : coordinateMeanCurvature (fun w => X w + u w • n w) z₀ = 0 := by
    have graphSmooth : ContDiffAt ℝ ∞ (fun z => X z + u z • n z) z₀ := hX.add (usmooth.smul hn)
    have sameF : (fun z => X z + u z • n z) =ᶠ[𝓝 z₀] YM ∘ (σM ∘ w) := by
      filter_upwards [rel'] with z hz; exact hz
    have surfaceSmooth : ContDiffAt ℝ ∞ (YM ∘ (σM ∘ w)) z₀ :=
      graphSmooth.congr_of_eventuallyEq sameF.symm
    rw [coordinateMeanCurvature_congr sameF]
    exact embedded_minimal_surface_parameter embedded regular minimal surfaceSmooth
  have hYw : DifferentiableAt ℝ Y (w z₀) := by rw [hw0]; exact hY.differentiableAt (by simp)
  have normalY' : ∀ v, fderiv ℝ Y (w z₀) v ⬝ᵥ N₁ = 0 := by rw [hw0]; exact normalY
  have id1 := normal_graph_derivative_identity (hX.differentiableAt (by simp))
    (hn.differentiableAt (by simp)) (usmooth.differentiableAt (by simp))
    (hw.differentiableAt (by simp)) hYw rel' normalY' 1
  have idI := normal_graph_derivative_identity (hX.differentiableAt (by simp))
    (hn.differentiableAt (by simp)) (usmooth.differentiableAt (by simp))
    (hw.differentiableAt (by simp)) hYw rel' normalY' I
  have hA : fderiv ℝ X z₀ 1 ⬝ᵥ fderiv ℝ X z₀ 1 = normalGraphChartMetric X z₀ := rfl
  have hue : u z₀ ^ 2 * (fderiv ℝ n z₀ 1 ⬝ᵥ fderiv ℝ n z₀ 1 + fderiv ℝ n z₀ I ⬝ᵥ fderiv ℝ n z₀ I) ≤
      (Amax * ρ) ^ 2 * normalGraphChartMetric X z₀ := by
    have hP : fderiv ℝ n z₀ 1 ⬝ᵥ fderiv ℝ n z₀ 1 + fderiv ℝ n z₀ I ⬝ᵥ fderiv ℝ n z₀ I =
        jacobiPotentialDensity X z₀ := rfl
    rw [hP, u0]
    have h1 : t₀ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ ht₀.le htρ.le 2
    have hP0 : 0 ≤ jacobiPotentialDensity X z₀ := by
      rw [← hP]
      exact add_nonneg (dotProduct_self_nonneg_fin3 _) (dotProduct_self_nonneg_fin3 _)
    calc t₀ ^ 2 * jacobiPotentialDensity X z₀
        ≤ ρ ^ 2 * jacobiPotentialDensity X z₀ := mul_le_mul_of_nonneg_right h1 hP0
      _ ≤ ρ ^ 2 * (Amax ^ 2 * normalGraphChartMetric X z₀) :=
          mul_le_mul_of_nonneg_left curvature (sq_nonneg ρ)
      _ = (Amax * ρ) ^ 2 * normalGraphChartMetric X z₀ := by ring
  have he0 : 0 ≤ Amax * ρ := mul_nonneg hAmax (lt_trans ht₀ htρ).le
  have small := normal_graph_small_of_tilt hlam hA hB hAn hBn hnunit hN₁ hσ tilt hd hd1 he0 hue
    id1 idI
  refine ⟨usmooth, by rw [u0]; exact ht₀, minimalAt, ?_⟩
  have hPdef : jacobiPotentialDensity X z₀ =
      fderiv ℝ n z₀ 1 ⬝ᵥ fderiv ℝ n z₀ 1 + fderiv ℝ n z₀ I ⬝ᵥ fderiv ℝ n z₀ I := rfl
  rw [hPdef]
  linarith only [small, numeric]

/-! ## 3. Local-scale criterion on `S_E = Y '' S_cl` and global variable-scale `½`-stability -/

/-- Scale-invariant outer sheet radius factor `1 / 40` (at `B`, sheet radius is `(1 / 40) / B`). -/
def pstarFirstHitSheetFactor : ℝ := 1 / 40

/-- Scale-invariant normal-ray search radius factor `2 * 10⁻⁹` (at `B`, radius is `(2 * 10⁻⁹) / B`). -/
def pstarFirstHitRadiusFactor : ℝ := 2 / 1000000000

private theorem pstarFirstHit_inner_dot (a b : Fin 3 → ℝ) :
    ⟪coordinateToEuclidean a, coordinateToEuclidean b⟫ = a ⬝ᵥ b := by
  rw [coordinateToEuclidean_apply, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
    star_trivial, dotProduct_comm]

/-- **Local-scale criterion for `pstarFirstHitHeight (Y '' S_cl) X (harmonicChartNormal X)`:**
at any `z₀ ∈ D` where `X z₀ = Y m₀` has a local scale `B > 0`, a sheet `G₁` of radius
`pstarFirstHitSheetFactor / B`, a hit along the positive normal ray inside
`pstarFirstHitRadiusFactor / B`, and the first hit point `p₂ ∈ S_cl` lies in `interior S_cl`
with its own sheet `G₂` of radius `pstarFirstHitSheetFactor / B`, the **unbounded** first-hit
height satisfies all four CM II Lemma 2.6 pointwise properties at `z₀`. -/
theorem pstar_first_hit_disk_at_scaled {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {N : M → SurfaceEuclideanSpace}
    (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {S_cl : Set M} {X : ℂ → Fin 3 → ℝ} {D : Set ℂ} (openD : IsOpen D)
    (onY : ∀ z ∈ D, X z ∈ range Y)
    (analytic : ∀ z ∈ D, AnalyticAt ℝ X z)
    (conformal : ∀ z ∈ D, ConformalCoordinateDerivatives X z)
    (injective : ∀ z ∈ D, Injective (fderiv ℝ X z))
    {z₀ : ℂ} (hz₀ : z₀ ∈ D) {m₀ : M} (hm₀ : X z₀ = Y m₀)
    {B : ℝ} (hBpos : 0 < B)
    (curvature : jacobiPotentialDensity X z₀ ≤ (2 * B) ^ 2 * normalGraphChartMetric X z₀)
    (G₁ : UniformTangentGraph Y N m₀ B (pstarFirstHitSheetFactor / B))
    (compact : IsCompact ((Y '' S_cl) ∩ closedBall (X z₀) (2 * (pstarFirstHitRadiusFactor / B))))
    (hit : ∃ t ∈ Ioo 0 (pstarFirstHitRadiusFactor / B),
      X z₀ + t • harmonicChartNormal X z₀ ∈ Y '' S_cl)
    (hit_interior : ∀ (t₀ : ℝ) (p₂ : M),
      t₀ ∈ Ioo 0 (pstarFirstHitRadiusFactor / B) →
      p₂ ∈ S_cl → Y p₂ = X z₀ + t₀ • harmonicChartNormal X z₀ →
      (∀ s ∈ Ioo 0 t₀, X z₀ + s • harmonicChartNormal X z₀ ∉ Y '' S_cl) →
      S_cl ∈ 𝓝 p₂ ∧ Nonempty (UniformTangentGraph Y N p₂ B (pstarFirstHitSheetFactor / B))) :
    ContDiffAt ℝ ∞ (pstarFirstHitHeight (Y '' S_cl) X (harmonicChartNormal X)) z₀ ∧
      0 < pstarFirstHitHeight (Y '' S_cl) X (harmonicChartNormal X) z₀ ∧
      coordinateMeanCurvature (fun w => X w +
        pstarFirstHitHeight (Y '' S_cl) X (harmonicChartNormal X) w •
          harmonicChartNormal X w) z₀ = 0 ∧
      |pstarFirstHitHeight (Y '' S_cl) X (harmonicChartNormal X) z₀| *
          Real.sqrt (jacobiPotentialDensity X z₀ / normalGraphChartMetric X z₀) +
        Real.sqrt (((fderiv ℝ (pstarFirstHitHeight (Y '' S_cl) X (harmonicChartNormal X)) z₀ 1) ^ 2 +
          (fderiv ℝ (pstarFirstHitHeight (Y '' S_cl) X (harmonicChartNormal X)) z₀ I) ^ 2) /
            normalGraphChartMetric X z₀) ≤ 1 / 100 := by
  set R₁ : ℝ := pstarFirstHitSheetFactor / B with hR₁_def
  set r : ℝ := (1 / 200) / B with hr_def
  set τ : ℝ := (1 / 200000) / B with hτ_def
  set ρ : ℝ := pstarFirstHitRadiusFactor / B with hρ_def
  set d : ℝ := 1 / 500 with hd_def
  have hR₁_pos : 0 < R₁ := by rw [hR₁_def, pstarFirstHitSheetFactor]; positivity
  have hr_pos : 0 < r := by rw [hr_def]; positivity
  have hτ_pos : 0 < τ := by rw [hτ_def]; positivity
  have hρ_pos : 0 < ρ := by rw [hρ_def, pstarFirstHitRadiusFactor]; positivity
  have hrR : r ≤ R₁ := by
    rw [hr_def, hR₁_def, pstarFirstHitSheetFactor]
    exact div_le_div_of_nonneg_right (by norm_num) hBpos.le
  obtain ⟨hNan, hp, hab, _, _, hnunit, hNA, hNB⟩ :=
    harmonicChartNormal_data (analytic z₀ hz₀) (conformal z₀ hz₀) (injective z₀ hz₀)
  set n := harmonicChartNormal X with hn_def
  have hXs : ContDiffAt ℝ ∞ X z₀ := (analytic z₀ hz₀).contDiffAt
  have hns : ContDiffAt ℝ ∞ n z₀ := hNan.contDiffAt
  have onYev : ∀ᶠ z in 𝓝 z₀, X z ∈ range Y :=
    Filter.eventually_of_mem (openD.mem_nhds hz₀) fun z hz => onY z hz
  have orth := immersed_parametrization_normal embedded regular hm₀ onYev hXs
    (injective z₀ hz₀) (perpendicular m₀)
  obtain ⟨ε, hε, hnε⟩ := harmonic_normal_eq_sign (analytic z₀ hz₀) (conformal z₀ hz₀)
    (injective z₀ hz₀) (unit m₀) orth
  have hε2 : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have hεabs : |ε| = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have nNorm : ‖n z₀‖ ≤ 1 := fin3_norm_le_one_of_dot hnunit
  obtain ⟨t₁, ht₁, hit₁⟩ := hit
  rw [hm₀] at hit₁
  have compact₀ : IsCompact ((Y '' S_cl) ∩ closedBall (Y m₀) (2 * ρ)) := by
    rw [← hm₀]; exact compact
  obtain ⟨t₀, ht₀, ⟨p₂, hp₂S, hp₂eq⟩, first₀⟩ := pstar_first_hit_attained_sub embedded regular G₁
    (unit m₀) hR₁_pos hε hnε nNorm compact₀ (by linarith only [hρ_pos]) ht₁ hit₁
  have hp₂eqX : Y p₂ = X z₀ + t₀ • n z₀ := by rw [hm₀]; exact hp₂eq
  have firstX : ∀ s ∈ Ioo 0 t₀, X z₀ + s • n z₀ ∉ Y '' S_cl := by rw [hm₀]; exact first₀
  obtain ⟨hp₂_nhds, ⟨G₂full⟩⟩ := hit_interior t₀ p₂ ht₀ hp₂S hp₂eqX firstX
  let G₂ := G₂full.restrict hrR
  set e₂ := chartAt ℂ p₂ with he₂
  set w₁ := e₂ p₂ with hw₁
  have w₁t : w₁ ∈ e₂.target := e₂.map_source (mem_chart_source ℂ p₂)
  obtain ⟨hYs, hYi⟩ := regular p₂ w₁ w₁t
  have Yw₁ : (Y ∘ e₂.symm) w₁ = Y p₂ := by
    show Y (e₂.symm (e₂ p₂)) = Y p₂
    rw [e₂.left_inv (mem_chart_source ℂ p₂)]
  have hitX : X z₀ + t₀ • n z₀ = (Y ∘ e₂.symm) w₁ := by rw [Yw₁, hp₂eqX]
  have hitE : coordinateToEuclidean (Y p₂) = coordinateToEuclidean (Y m₀) + (t₀ * ε) • N m₀ := by
    rw [hp₂eq, map_add, map_smul, hnε, smul_smul]
  have abst : |t₀ * ε| = t₀ := by rw [abs_mul, hεabs, mul_one, abs_of_pos ht₀.1]
  have htε : t₀ * ε ≠ 0 := by
    intro h0
    have := congrArg abs h0
    rw [abst, abs_zero] at this
    exact ht₀.1.ne' this
  have hfits : 4 * r + |t₀ * ε| < R₁ := by
    rw [abst]
    have hlt : 4 * r + ρ < R₁ := by
      rw [hr_def, hρ_def, hR₁_def, pstarFirstHitSheetFactor, pstarFirstHitRadiusFactor]
      have hnum : (4 * (1 / 200) + 2 / 1000000000 : ℝ) < 1 / 40 := by norm_num
      have hdiv := div_lt_div_of_pos_right hnum hBpos
      linarith only [hdiv, show (4 * (1 / 200) + 2 / 1000000000 : ℝ) / B =
        4 * ((1 / 200) / B) + (2 / 1000000000) / B by ring]
    linarith only [hlt, ht₀.2]
  have htτ : |t₀ * ε| ≤ τ := by
    rw [abst]
    have hρτ : ρ ≤ τ := by
      rw [hρ_def, hτ_def, pstarFirstHitRadiusFactor]
      exact div_le_div_of_nonneg_right (by norm_num) hBpos.le
    linarith only [ht₀.2, hρτ]
  have hBτ : 8 * B * τ ≤ 1 := by
    rw [hτ_def]
    have h1 : 8 * B * ((1 / 200000) / B) = 8 / 200000 := by field_simp [hBpos.ne']
    linarith only [h1]
  have hroom : 4 * τ < r := by
    rw [hτ_def, hr_def]
    have h1 : (4 * (1 / 200000) : ℝ) < 1 / 200 := by norm_num
    have hdiv := div_lt_div_of_pos_right h1 hBpos
    linarith only [hdiv, show (4 * (1 / 200000) : ℝ) / B = 4 * ((1 / 200000) / B) by ring]
  obtain ⟨σ, hσ, tilt₀⟩ := first_hit_normal_tilt G₁ G₂ embedded regular perpendicular (unit m₀)
    (unit p₂) hBpos.le hr_pos hrR htε hitE hfits hτ_pos htτ hBτ hroom
  rw [abst] at tilt₀
  set N₁ : Fin 3 → ℝ := surfaceCartesianEquiv (N p₂) with hN₁def
  have hN₁E : coordinateToEuclidean N₁ = N p₂ := surfaceCartesianEquiv.symm_apply_apply (N p₂)
  have hN₁ : N₁ ⬝ᵥ N₁ = 1 := by
    rw [← pstarFirstHit_inner_dot, hN₁E, real_inner_self_eq_norm_sq, unit p₂, one_pow]
  have normalY : ∀ v, fderiv ℝ (Y ∘ e₂.symm) w₁ v ⬝ᵥ N₁ = 0 := fun v => by
    rw [← pstarFirstHit_inner_dot, hN₁E]
    exact perpendicular p₂ v
  set σ' := σ * ε with hσ'def
  have hσ' : σ' ^ 2 = 1 := by
    rw [hσ'def, mul_pow]
    rcases hσ with h | h <;> rcases hε with h' | h' <;> rw [h, h'] <;> norm_num
  have keyE : coordinateToEuclidean (N₁ - σ' • n z₀) = N p₂ - σ • N m₀ := by
    rw [map_sub, map_smul, hN₁E, hnε, smul_smul, hσ'def,
      show σ * ε * ε = σ by linear_combination σ * hε2]
  have normSwap : ‖N p₂ - σ • N m₀‖ = ‖N m₀ - σ • N p₂‖ := by
    rcases hσ with h | h <;> rw [h]
    · rw [one_smul, one_smul, norm_sub_rev]
    · rw [neg_one_smul, neg_one_smul, sub_neg_eq_add, sub_neg_eq_add, add_comm]
  have hd_num : 2 * ((ρ + 10 * (8 * B) * τ ^ 2) / τ) ^ 2 ≤ d ^ 2 := by
    have hsimp : (ρ + 10 * (8 * B) * τ ^ 2) / τ = 8 / 10000 := by
      rw [hρ_def, hτ_def, pstarFirstHitRadiusFactor]
      field_simp [hBpos.ne']
      norm_num
    rw [hsimp, hd_def]
    norm_num
  have tiltBound : (N₁ - σ' • n z₀) ⬝ᵥ (N₁ - σ' • n z₀) ≤ d ^ 2 := by
    rw [← pstarFirstHit_inner_dot, keyE, real_inner_self_eq_norm_sq, normSwap]
    have mono : (t₀ + 10 * (8 * B) * τ ^ 2) / τ ≤ (ρ + 10 * (8 * B) * τ ^ 2) / τ :=
      div_le_div_of_nonneg_right (by linarith only [ht₀.2]) hτ_pos.le
    have nonneg : 0 ≤ (t₀ + 10 * (8 * B) * τ ^ 2) / τ := by
      apply div_nonneg _ hτ_pos.le
      nlinarith only [ht₀.1, hBpos, sq_nonneg τ]
    have hpow := pow_le_pow_left₀ nonneg mono 2
    calc ‖N m₀ - σ • N p₂‖ ^ 2
        ≤ 2 * ((t₀ + 10 * (8 * B) * τ ^ 2) / τ) ^ 2 := tilt₀
      _ ≤ 2 * ((ρ + 10 * (8 * B) * τ ^ 2) / τ) ^ 2 :=
          mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ ≤ d ^ 2 := hd_num
  have dim : Module.finrank ℝ (Fin 3 → ℝ) = 3 := Module.finrank_fin_fun ℝ
  let ℓ₁ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => v ⬝ᵥ N₁
      map_add' := fun a b => add_dotProduct a b N₁
      map_smul' := fun c a => by simp [smul_dotProduct] }
  have expand : (N₁ - σ' • n z₀) ⬝ᵥ (N₁ - σ' • n z₀) =
      N₁ ⬝ᵥ N₁ - 2 * σ' * (n z₀ ⬝ᵥ N₁) + σ' ^ 2 * (n z₀ ⬝ᵥ n z₀) := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm N₁ (n z₀)]
    ring
  have transverse : ℓ₁ (n z₀) ≠ 0 := by
    show n z₀ ⬝ᵥ N₁ ≠ 0
    intro h0
    rw [expand, hN₁, h0, hσ', hnunit] at tiltBound
    rw [hd_def] at tiltBound
    norm_num at tiltBound
  obtain ⟨T₁, hT₁⟩ := exists_transversal_equiv dim (fderiv ℝ (Y ∘ e₂.symm) w₁) hYi (n z₀) ℓ₁
    normalY transverse
  let ℓ₀ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => v ⬝ᵥ n z₀
      map_add' := fun a b => add_dotProduct a b (n z₀)
      map_smul' := fun c a => by simp [smul_dotProduct] }
  have hAn : fderiv ℝ X z₀ 1 ⬝ᵥ n z₀ = 0 := by rw [dotProduct_comm]; exact hNA
  have hBn : fderiv ℝ X z₀ I ⬝ᵥ n z₀ = 0 := by rw [dotProduct_comm]; exact hNB
  have tangent₀ : ∀ v, ℓ₀ (fderiv ℝ X z₀ v) = 0 := fun v => by
    show fderiv ℝ X z₀ v ⬝ᵥ n z₀ = 0
    rw [fderiv_plane_decompose (fderiv ℝ X z₀) v, add_dotProduct, smul_dotProduct,
      smul_dotProduct, hAn, hBn, smul_zero, smul_zero, add_zero]
  obtain ⟨T₀, hT₀⟩ := exists_self_transversal_equiv dim (fderiv ℝ X z₀) (injective z₀ hz₀)
    (n z₀) ℓ₀ tangent₀ hnunit
  have surfaceY : ∀ᶠ w in 𝓝 w₁, (Y ∘ e₂.symm) w ∈ Y '' S_cl := by
    have hcont : ContinuousAt e₂.symm w₁ := e₂.continuousAt_symm w₁t
    have hev : ∀ᶠ w in 𝓝 w₁, e₂.symm w ∈ S_cl := by
      have h1 : e₂.symm w₁ = p₂ := e₂.left_inv (mem_chart_source ℂ p₂)
      exact hcont.eventually (h1 ▸ hp₂_nhds)
    filter_upwards [hev] with w hw
    exact ⟨e₂.symm w, hw, rfl⟩
  have surfaceY_range : ∀ᶠ w in 𝓝 w₁, (Y ∘ e₂.symm) w ∈ range Y :=
    Filter.Eventually.of_forall fun w => ⟨_, rfl⟩
  have localY_range := immersed_parametrization_locally_onto embedded regular Yw₁ surfaceY_range hYs hYi
  have localY : ∀ V ∈ 𝓝 w₁, ∀ᶠ q in 𝓝 ((Y ∘ e₂.symm) w₁), q ∈ Y '' S_cl → ∃ w ∈ V, q = (Y ∘ e₂.symm) w :=
    fun V hV => (localY_range V hV).mono fun q hq hqS => hq (image_subset_range _ _ hqS)
  have localX_range := immersed_parametrization_locally_onto embedded regular hm₀ onYev hXs (injective z₀ hz₀)
  have localX : ∀ V ∈ 𝓝 z₀, ∀ᶠ q in 𝓝 (X z₀), q ∈ Y '' S_cl → ∃ w ∈ V, q = X w :=
    fun V hV => (localX_range V hV).mono fun q hq hqS => hq (image_subset_range _ _ hqS)
  have hr₀ : t₀ * ‖n z₀‖ < 2 * ρ := by
    calc t₀ * ‖n z₀‖ ≤ t₀ * 1 := mul_le_mul_of_nonneg_left nNorm ht₀.1.le
      _ < 2 * ρ := by linarith only [ht₀.2, hρ_pos]
  have hnumeric : 4 * d + 4 * ((2 * B) * ρ) ≤ 1 / 100 := by
    rw [hd_def, hρ_def, pstarFirstHitRadiusFactor]
    have hcancel : (2 * B) * ((2 / 1000000000 : ℝ) / B) = 4 / 1000000000 := by
      field_simp [hBpos.ne']; ring
    linarith only [hcancel]
  exact pstar_first_hit_lemma_two_six_at_unbounded embedded regular minimal hXs hns hYs ht₀.1 ht₀.2
    hitX firstX T₁ hT₁ T₀ hT₀ surfaceY localY localX compact hr₀ hp hab.symm hAn hBn hnunit
    (by positivity : 0 ≤ 2 * B) curvature hN₁ normalY hσ' tiltBound
    (by rw [hd_def]; norm_num) (by rw [hd_def]; norm_num) hnumeric

/-- **Global variable-scale `½`-stability on an open subset `Ω_M ⊆ Φ '' D`:**
if every point `m₀ = Φ z₀ ∈ Ω_M` satisfies the local-scale first-hit criterion on `S_E = Y '' S_cl`
at its own scale `B(m₀) > 0`, then **`Ω_M` is `½`-stable** for `(M, g)`! -/
theorem pstar_surface_unbounded_first_hit_half_stable
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T2Space M] [SigmaCompactSpace M] [Nonempty M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    {N : M → SurfaceEuclideanSpace}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {X : ℂ → Fin 3 → ℝ} (D : TopologicalSpace.Opens ℂ)
    (onY : ∀ z ∈ D, X z ∈ range Y)
    (analytic : ∀ z ∈ D, AnalyticAt ℝ X z)
    (conformal : ∀ z ∈ D, ConformalCoordinateDerivatives X z)
    (immersed : ∀ z ∈ D, Injective (fderiv ℝ X z))
    (injX : InjOn X D)
    {S_cl Ω_M : Set M} (openΩ : IsOpen Ω_M)
    (hcover : ∀ m ∈ Ω_M, ∃ z ∈ D, X z = Y m)
    (hlocal : ∀ z ∈ D, ∀ m ∈ Ω_M, X z = Y m →
      ∃ B : ℝ, 0 < B ∧
        surfaceCurvatureScale Y m ≤ B ∧
        Nonempty (UniformTangentGraph Y N m B (pstarFirstHitSheetFactor / B)) ∧
        IsCompact ((Y '' S_cl) ∩ closedBall (X z) (2 * (pstarFirstHitRadiusFactor / B))) ∧
        (∃ t ∈ Ioo 0 (pstarFirstHitRadiusFactor / B),
          X z + t • harmonicChartNormal X z ∈ Y '' S_cl) ∧
        (∀ (t₀ : ℝ) (p₂ : M),
          t₀ ∈ Ioo 0 (pstarFirstHitRadiusFactor / B) →
          p₂ ∈ S_cl → Y p₂ = X z + t₀ • harmonicChartNormal X z →
          (∀ s ∈ Ioo 0 t₀, X z + s • harmonicChartNormal X z ∉ Y '' S_cl) →
          S_cl ∈ 𝓝 p₂ ∧ Nonempty (UniformTangentGraph Y N p₂ B (pstarFirstHitSheetFactor / B))))
    {f : M → ℝ} (smoothf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f)
    (compactf : HasCompactSupport f) (supportf : tsupport f ⊆ Ω_M) :
    0 ≤ intrinsicJacobiEnergy g (fun x => -surfaceGaussianCurvature g x) f := by
  obtain ⟨Φ, hΦsrc, hYΦ, hisomΦ⟩ := cm2_conformal_disk_partialDiffeomorph g embedded smoothY
    isometric regular D onY (fun z hz => (analytic z hz).contDiffAt) immersed injX
  obtain ⟨hsmU, hharmU, hconfU, hregU, hcurvDens⟩ := cm2_conformal_disk_curvature_density g embedded
    regular minimal D Φ hΦsrc onY analytic conformal immersed hisomΦ
  have hΩD_open : IsOpen ((D : Set ℂ) ∩ (Φ : ℂ → M) ⁻¹' Ω_M) := by
    have h1 : ContinuousOn (Φ : ℂ → M) (D : Set ℂ) := hΦsrc ▸ Φ.contMDiffOn_toFun.continuousOn
    exact h1.isOpen_inter_preimage D.isOpen openΩ
  let Ω_D : TopologicalSpace.Opens ℂ := ⟨(D : Set ℂ) ∩ (Φ : ℂ → M) ⁻¹' Ω_M, hΩD_open⟩
  have hwithin : (Ω_D : Set ℂ) ⊆ Φ.source := by
    rw [hΦsrc]; exact inter_subset_left
  have hΩ_img : Φ '' (Ω_D : Set ℂ) = Ω_M := by
    ext m; constructor
    · rintro ⟨z, ⟨_, hzm⟩, rfl⟩; exact hzm
    · intro hm
      obtain ⟨z, hzD, hzY⟩ := hcover m hm
      have hΦz : Φ z = m := embedded.injective ((hYΦ z hzD).trans hzY)
      refine ⟨z, ⟨hzD, ?_⟩, hΦz⟩
      show Φ z ∈ Ω_M; rw [hΦz]; exact hm
  let u : ℂ → ℝ := pstarFirstHitHeight (Y '' S_cl) X (harmonicChartNormal X)
  have hpoint : ∀ z ∈ Ω_D,
      ContDiffAt ℝ ∞ u z ∧ 0 < u z ∧
      coordinateMeanCurvature (fun w => X w + u w • harmonicChartNormal X w) z = 0 ∧
      |u z| * Real.sqrt (jacobiPotentialDensity X z / normalGraphChartMetric X z) +
        Real.sqrt (((fderiv ℝ u z 1) ^ 2 + (fderiv ℝ u z I) ^ 2) /
          normalGraphChartMetric X z) ≤ 1 / 100 := by
    intro z ⟨hzD, hzΩ⟩
    obtain ⟨B, hBpos, hκ, ⟨G₁⟩, hcomp, hhit, hint⟩ := hlocal z hzD (Φ z) hzΩ (hYΦ z hzD).symm
    have hcurvX : jacobiPotentialDensity X z ≤ (2 * B) ^ 2 * normalGraphChartMetric X z := by
      rw [hcurvDens z hzD]
      have hK := minimal_nonpos_curv_scale_sq g smoothY isometric regular minimal (Φ z)
      have hsq : surfaceCurvatureScale Y (Φ z) ^ 2 ≤ B ^ 2 :=
        pow_le_pow_left₀ (surfaceCurvatureScale_nonnegative _ _) hκ 2
      have hA2 : -2 * surfaceGaussianCurvature g (Φ z) ≤ (2 * B) ^ 2 := by
        have hnn : 0 ≤ B ^ 2 := sq_nonneg B
        linarith only [hK, hsq, hnn]
      have hlam_nn : 0 ≤ normalGraphChartMetric X z := by
        unfold normalGraphChartMetric planePartial
        exact dotProduct_self_nonneg_fin3 _
      exact mul_le_mul_of_nonneg_right hA2 hlam_nn
    exact pstar_first_hit_disk_at_scaled embedded regular minimal unit perpendicular D.isOpen
      onY analytic conformal immersed hzD (hYΦ z hzD).symm hBpos hcurvX G₁ hcomp hhit hint
  have hback : surfaceCartesianEquiv ∘ (coordinateToEuclidean ∘ X) = X := by
    funext w; exact surfaceCartesian_toEuclidean (X w)
  refine positive_normal_graph_chart_local_half_stable g Φ Ω_D hwithin
    (hsmU.mono inter_subset_left) (fun z hz => hharmU z hz.1)
    (fun z hz => hconfU z hz.1) (fun z hz => hregU z hz.1)
    (fun z hz => hisomΦ z hz.1)
    (fun z hz => (hpoint z hz).1.contDiffWithinAt)
    (fun z hz => (hpoint z hz).2.1)
    (fun z hz => by rw [hback]; exact (hpoint z hz).2.2.2)
    (fun z hz => by rw [hback]; exact (hpoint z hz).2.2.1)
    smoothf compactf (hΩ_img.symm ▸ supportf)

/-! ## 4. Normal-aligned conformal disk cover (`coordinateToEuclidean (harmonicChartNormal X z) = N (Φ z)`) -/

/-- Aligns a conformal analytic injective disk `X : ball 0 1 → range Y` (composing with complex
conjugation if necessary via `cm2_conformal_disk_conjugate_data`) so that its harmonic chart normal
equals `+N` everywhere on `ball 0 1`. -/
theorem pstar_conformal_disk_aligned_normal {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {N : M → SurfaceEuclideanSpace}
    (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (continuousN : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {X : ℂ → Fin 3 → ℝ}
    (onY : ∀ z ∈ ball (0 : ℂ) 1, X z ∈ range Y)
    (analytic : ∀ z ∈ ball (0 : ℂ) 1, AnalyticAt ℝ X z)
    (conformal : ∀ z ∈ ball (0 : ℂ) 1, ConformalCoordinateDerivatives X z)
    (immersed : ∀ z ∈ ball (0 : ℂ) 1, Injective (fderiv ℝ X z))
    (injX : InjOn X (ball (0 : ℂ) 1)) :
    ∃ X' : ℂ → Fin 3 → ℝ,
      (X' '' ball (0 : ℂ) 1 = X '' ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, X' z ∈ range Y) ∧
      (∀ z ∈ ball (0 : ℂ) 1, AnalyticAt ℝ X' z) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ConformalCoordinateDerivatives X' z) ∧
      (∀ z ∈ ball (0 : ℂ) 1, Injective (fderiv ℝ X' z)) ∧
      InjOn X' (ball (0 : ℂ) 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, ∀ m : M, X' z = Y m →
        coordinateToEuclidean (harmonicChartNormal X' z) = N m := by
  have hsign : ∀ (X₀ : ℂ → Fin 3 → ℝ),
      (∀ z ∈ ball (0 : ℂ) 1, X₀ z ∈ range Y) →
      (∀ z ∈ ball (0 : ℂ) 1, AnalyticAt ℝ X₀ z) →
      (∀ z ∈ ball (0 : ℂ) 1, ConformalCoordinateDerivatives X₀ z) →
      (∀ z ∈ ball (0 : ℂ) 1, Injective (fderiv ℝ X₀ z)) →
      ∀ z ∈ ball (0 : ℂ) 1, ∀ m : M, X₀ z = Y m →
        ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ coordinateToEuclidean (harmonicChartNormal X₀ z) = ε • N m := by
    intro X₀ honY hAn hConf hImm z hz m hm
    have honEv : ∀ᶠ w in 𝓝 z, X₀ w ∈ range Y :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw => honY w hw
    have horth := immersed_parametrization_normal embedded regular hm honEv
      (hAn z hz).contDiffAt (hImm z hz) (perpendicular m)
    exact harmonic_normal_eq_sign (hAn z hz) (hConf z hz) (hImm z hz) (unit m) horth
  have hconst_sign : ∀ (X₀ : ℂ → Fin 3 → ℝ),
      (∀ z ∈ ball (0 : ℂ) 1, X₀ z ∈ range Y) →
      (∀ z ∈ ball (0 : ℂ) 1, AnalyticAt ℝ X₀ z) →
      (∀ z ∈ ball (0 : ℂ) 1, ConformalCoordinateDerivatives X₀ z) →
      (∀ z ∈ ball (0 : ℂ) 1, Injective (fderiv ℝ X₀ z)) →
      (∀ m₀ : M, X₀ 0 = Y m₀ → coordinateToEuclidean (harmonicChartNormal X₀ 0) = N m₀) →
      ∀ z ∈ ball (0 : ℂ) 1, ∀ m : M, X₀ z = Y m →
        coordinateToEuclidean (harmonicChartNormal X₀ z) = N m := by
    intro X₀ honY hAn hConf hImm h0 z hz m hm
    classical
    have : Nonempty M := ⟨m⟩
    let φ : ℂ → M := fun w => Function.invFun Y (X₀ w)
    have hYφ : ∀ w ∈ ball (0 : ℂ) 1, Y (φ w) = X₀ w := fun w hw => Function.invFun_eq (honY w hw)
    have hXc : ContinuousOn X₀ (ball (0 : ℂ) 1) := fun w hw =>
      (hAn w hw).continuousAt.continuousWithinAt
    have hφcont : ContinuousOn φ (ball (0 : ℂ) 1) :=
      embedded.isInducing.continuousOn_iff.mpr (hXc.congr fun w hw => hYφ w hw)
    let f : ℂ → ℝ := fun w => ⟪coordinateToEuclidean (harmonicChartNormal X₀ w), N (φ w)⟫
    have hfcont : ContinuousOn f (ball (0 : ℂ) 1) := by
      have hnc : ContinuousOn (harmonicChartNormal X₀) (ball (0 : ℂ) 1) := fun w hw =>
        (harmonicChartNormal_data (hAn w hw) (hConf w hw) (hImm w hw)).1.continuousAt.continuousWithinAt
      exact (coordinateToEuclidean.continuous.comp_continuousOn hnc).inner
        (continuousN.comp_continuousOn hφcont)
    have hf_pm : ∀ w ∈ ball (0 : ℂ) 1, f w = 1 ∨ f w = -1 := by
      intro w hw
      obtain ⟨ε, hε, hEq⟩ := hsign X₀ honY hAn hConf hImm w hw (φ w) (hYφ w hw).symm
      rcases hε with rfl | rfl
      · left
        change ⟪coordinateToEuclidean (harmonicChartNormal X₀ w), N (φ w)⟫ = 1
        rw [hEq, one_smul, real_inner_self_eq_norm_sq, unit (φ w), one_pow]
      · right
        change ⟪coordinateToEuclidean (harmonicChartNormal X₀ w), N (φ w)⟫ = -1
        rw [hEq, neg_one_smul, inner_neg_left, real_inner_self_eq_norm_sq, unit (φ w), one_pow]
    have hf0 : f 0 = 1 := by
      have hφ0 : X₀ 0 = Y (φ 0) := (hYφ 0 (mem_ball_self zero_lt_one)).symm
      change ⟪coordinateToEuclidean (harmonicChartNormal X₀ 0), N (φ 0)⟫ = 1
      rw [h0 (φ 0) hφ0, real_inner_self_eq_norm_sq, unit (φ 0), one_pow]
    have hfz : f z = 1 := by
      have hconn : IsPreconnected (f '' ball (0 : ℂ) 1) :=
        (convex_ball (0 : ℂ) 1).isPreconnected.image f hfcont
      by_contra hne
      have hneg : f z = -1 := (hf_pm z hz).resolve_left hne
      have hsub : f '' ball (0 : ℂ) 1 ⊆ Iio (0 : ℝ) ∪ Ioi (0 : ℝ) := by
        rintro _ ⟨w, hw, rfl⟩
        rcases hf_pm w hw with h1 | h1
        · exact Or.inr (mem_Ioi.mpr (by linarith only [h1]))
        · exact Or.inl (mem_Iio.mpr (by linarith only [h1]))
      obtain ⟨w, _, h1, h2⟩ := hconn (Iio 0) (Ioi 0) isOpen_Iio isOpen_Ioi hsub
        ⟨f z, ⟨z, hz, rfl⟩, mem_Iio.mpr (by linarith only [hneg])⟩
        ⟨f 0, ⟨0, mem_ball_self zero_lt_one, rfl⟩, mem_Ioi.mpr (by linarith only [hf0])⟩
      exact lt_asymm (mem_Iio.mp h1) (mem_Ioi.mp h2)
    obtain ⟨ε, hε, hEq⟩ := hsign X₀ honY hAn hConf hImm z hz m hm
    have hmφ : φ z = m := embedded.injective ((hYφ z hz).trans hm)
    rcases hε with rfl | rfl
    · rwa [one_smul] at hEq
    · change ⟪coordinateToEuclidean (harmonicChartNormal X₀ z), N (φ z)⟫ = 1 at hfz
      rw [hmφ, hEq, neg_one_smul, inner_neg_left, real_inner_self_eq_norm_sq, unit m, one_pow] at hfz
      norm_num at hfz
  obtain ⟨m₀, hm₀⟩ := onY 0 (mem_ball_self zero_lt_one)
  obtain ⟨ε₀, hε₀, hEq₀⟩ := hsign X onY analytic conformal immersed 0 (mem_ball_self zero_lt_one)
    m₀ hm₀.symm
  rcases hε₀ with rfl | rfl
  · refine ⟨X, rfl, onY, analytic, conformal, immersed, injX,
      hconst_sign X onY analytic conformal immersed fun m h0 => ?_⟩
    have hm : m = m₀ := embedded.injective (h0.symm.trans hm₀.symm)
    rw [hm, hEq₀, one_smul]
  · let Xbar : ℂ → Fin 3 → ℝ := X ∘ Complex.conjCLE
    have hconjBall : ∀ z ∈ ball (0 : ℂ) 1, Complex.conjCLE z ∈ ball (0 : ℂ) 1 := fun z hz => by
      rw [mem_ball_zero_iff] at hz ⊢
      simpa using hz
    have hdata : ∀ z ∈ ball (0 : ℂ) 1,
        AnalyticAt ℝ Xbar z ∧ ConformalCoordinateDerivatives Xbar z ∧
        Injective (fderiv ℝ Xbar z) ∧
        harmonicChartNormal Xbar z = -harmonicChartNormal X (Complex.conjCLE z) := by
      intro z hz
      have h := cm2_conformal_disk_conjugate_data (analytic _ (hconjBall z hz))
        (conformal _ (hconjBall z hz)) (immersed _ (hconjBall z hz))
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩
    have himg : Xbar '' ball (0 : ℂ) 1 = X '' ball (0 : ℂ) 1 := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨Complex.conjCLE z, hconjBall z hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨Complex.conjCLE z, hconjBall z hz, by simp [Xbar]⟩
    have honY' : ∀ z ∈ ball (0 : ℂ) 1, Xbar z ∈ range Y := fun z hz => onY _ (hconjBall z hz)
    have hinj' : InjOn Xbar (ball (0 : ℂ) 1) := fun z₁ hz₁ z₂ hz₂ heq =>
      Complex.conjCLE.injective (injX (hconjBall z₁ hz₁) (hconjBall z₂ hz₂) heq)
    refine ⟨Xbar, himg, honY', fun z hz => (hdata z hz).1, fun z hz => (hdata z hz).2.1,
      fun z hz => (hdata z hz).2.2.1, hinj',
      hconst_sign Xbar honY' (fun z hz => (hdata z hz).1) (fun z hz => (hdata z hz).2.1)
        (fun z hz => (hdata z hz).2.2.1) fun m h0 => ?_⟩
    have h0' : X 0 = Y m := by simpa [Xbar] using h0
    have hm : m = m₀ := embedded.injective (h0'.symm.trans hm₀.symm)
    rw [hm, (hdata 0 (mem_ball_self zero_lt_one)).2.2.2]
    simp only [map_zero, map_neg, hEq₀, neg_one_smul, neg_neg]

end PStarSurfaceFirstHit
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstarFirstHitHeight_eq_of_first
#print axioms TwoAxisHelicoid.pstar_image_closed_compact_inter
#print axioms TwoAxisHelicoid.pstar_first_hit_attained_sub
#print axioms TwoAxisHelicoid.pstar_first_hit_lemma_two_six_at_unbounded
#print axioms TwoAxisHelicoid.pstar_first_hit_disk_at_scaled
#print axioms TwoAxisHelicoid.pstar_surface_unbounded_first_hit_half_stable
#print axioms TwoAxisHelicoid.pstar_conformal_disk_aligned_normal
