import TwoAxisHelicoid.AlmostFlatSubsectorCore
import TwoAxisHelicoid.AlmostFlatSubsectorFermiChartLemma
import TwoAxisHelicoid.AlmostFlatSubsectorScaleCorollary

/-!
# CM I §II.1, Package A12: unconditional Corollaries II.1.23 and II.1.34

This module discharges `AlmostFlatSectorStatement` via Package A9
(`almost_flat_sector_statement_exists`) and combines it with Package A11 (the Fermi
chart along a curve) and Package B3 (the polar chart for `½`-stable surfaces) to
deliver the unconditional main corollaries of CM I §II.1 for smooth isometric
minimal immersions (without embeddedness, disk topology, completeness, injectivity
of the exponential map, or auxiliary curves `γ∂`):

* `almost_flat_unconditional_subsector_graph`: **unconditional CM I Corollary II.1.23**
  on a globally stable minimal immersion, using the exact `r₁ / 2` intrinsic ball
  margin of CM I via `[Sc]` at radius `r₁ / 4` (`almostFlatUnconditionalStableBound`).
* `almost_flat_unconditional_fermi_weighted_graph`: **unconditional weighted/local
  CM I Corollary II.1.23** on a Fermi sector that is `c`-weighted stable (`c ≥ 1/2`)
  only on a set `U` containing its closed `r₁ / 8`-tube, with arbitrary multiplicity
  `N ≥ 1` and integral turning bound `∫_γ k_g ≤ K₀ m₁` (Remark II.1.32).
* `almost_flat_unconditional_half_stable_graph`: **unconditional CM I Corollary II.1.34
  (= CM II Corollary 4.2)** on a `½`-stable polar sector, discharging the `core`
  hypothesis of `almost_flat_scale_half_stable_graph`. Because Package A9 requires
  neither `ε < 1` nor `0 ≤ K₀`, no extra restrictions (`ε / 2 < 1` or `0 ≤ C₀`)
  need to be added.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal TwoAxisHelicoid.PlateauOperators Interval
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The `[Sc]` constant for globally stable minimal immersions with `r₁ / 2` intrinsic
ball margin (`[Sc]` applied at radius `r₁ / 4`, so `|A|² = 2κ² ≤ 32 C² / r₁²`). -/
def almostFlatUnconditionalStableBound : ℝ := 32 * universalStableCurvatureConstant ^ 2

section ConditionalFermi

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

/-- `[Sc]` on a Fermi strip of a globally stable minimal immersion using CM's `r₁ / 2`
intrinsic ball margin (`|A|² ≤ 32 C² / r₁²`). -/
theorem almost_flat_unconditional_fermi_potential
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w) =
          g.inner p v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    (stable : ∀ f : M → ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2 * surfaceGaussianCurvature g x) f)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} {L R r₁ : ℝ} {W : Set ℂ} {J : ℂ → ℝ}
    (data : AlmostFlatFermiChartData g Y ν L R W J) (hr : 0 < r₁)
    (compact : ∀ s ∈ Icc 0 L,
      IsCompact {x | riemannianEDistOf g (ν s).proj x ≤ ENNReal.ofReal (R + r₁ / 2)}) :
    ∀ z ∈ almostFlatStrip L R,
      0 ≤ almostFlatPotential J z ∧
        almostFlatPotential J z ≤ almostFlatUnconditionalStableBound / r₁ ^ 2 := by
  obtain ⟨-, -, -, scale, nonneg⟩ := almost_flat_chart_fermi_surface g smooth isometric regular
    minimal data.openW data.diffeo data.smoothJ data.positiveJ data.metric data.closed
  have stripW : almostFlatStrip L R ⊆ W := (almostFlatStrip_subset_closedStrip L R).trans data.closed
  intro z hz
  refine ⟨nonneg z (stripW hz), ?_⟩
  have hball : IsCompact {x | riemannianEDistOf g (almostFlatFermiMap g ν z) x ≤
      ENNReal.ofReal (2 * (r₁ / 4))} := by
    rw [show 2 * (r₁ / 4) = r₁ / 2 by ring]
    exact almost_flat_fermi_chart_strip_compact data (by positivity) compact
      (almostFlatStrip_subset_closedStrip L R hz)
  have hsc := stable_immersed_universal_curvature_estimate g smooth isometric regular minimal
    nonpositive stable (almostFlatFermiMap g ν z) (r₁ / 4) (by positivity) hball
  have hκ0 := surfaceCurvatureScale_nonnegative Y (almostFlatFermiMap g ν z)
  have hκ : surfaceCurvatureScale Y (almostFlatFermiMap g ν z) ≤
      4 * universalStableCurvatureConstant / r₁ := by
    rw [le_div_iff₀ hr]
    linarith only [hsc]
  have hsq : surfaceCurvatureScale Y (almostFlatFermiMap g ν z) ^ 2 ≤
      (4 * universalStableCurvatureConstant / r₁) ^ 2 :=
    pow_le_pow_left₀ hκ0 hκ 2
  have heq : almostFlatUnconditionalStableBound / r₁ ^ 2 =
      2 * (4 * universalStableCurvatureConstant / r₁) ^ 2 := by
    unfold almostFlatUnconditionalStableBound
    field_simp [hr.ne']
    ring
  rw [scale z (stripW hz), heq]
  linarith only [hsq]

/-- **CM I Corollary II.1.23 on a globally stable minimal immersion** (core-parametrized form). -/
theorem almost_flat_unconditional_fermi_graph_of_core {ω₀ ε : ℝ} {m₁ : ℕ} {Ω₁ : ℝ}
    (core : AlmostFlatSectorStatement ω₀ (ε / 2) 2 1 (32 * Real.pi) (64 * Real.pi)
      almostFlatUnconditionalStableBound m₁ Ω₁)
    (hω : 8 < ω₀) (hm : 0 < m₁) (hΩ : 0 < Ω₁)
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w) =
          g.inner p v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    (stable : ∀ f : M → ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2 * surfaceGaussianCurvature g x) f)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} (curve : AlmostFlatNormalCurve g ν)
    {r₁ : ℝ} (hr : 0 < r₁)
    (curvature : ∀ s ∈ Icc 0 (32 * Real.pi * (m₁ : ℝ) * r₁),
      1 / (2 * r₁) ≤ almostFlatGeodesicCurvature Y ν s ∧
        almostFlatGeodesicCurvature Y ν s ≤ 2 / r₁)
    (ball : ∀ s ∈ Icc 0 (32 * Real.pi * (m₁ : ℝ) * r₁),
      ‖coordinateToEuclidean (Y (ν s).proj)‖ ≤ 2 * r₁)
    (compact : ∀ s ∈ Icc 0 (32 * Real.pi * (m₁ : ℝ) * r₁),
      IsCompact {x | riemannianEDistOf g (ν s).proj x ≤
        ENNReal.ofReal (Ω₁ ^ 2 * ω₀ * r₁ + r₁ / 2)}) :
    ∃ (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (Ψ : ℂ → M) (u : ℂ → ℝ) (α : ℝ),
      AlmostFlatMultigraph Y (surfaceCurvatureScale Y) T Ψ u
        (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α 2 (ε / 2) ∧
      (∀ w ∈ almostFlatLogRegion (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α 2,
        ∃ z ∈ almostFlatStrip (32 * Real.pi * (m₁ : ℝ) * r₁) (Ω₁ ^ 2 * ω₀ * r₁),
          Ψ w = almostFlatFermiMap g ν z) ∧
      ∃ w ∈ almostFlatLogRegion (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α 2,
        ∃ s ∈ Icc 0 (32 * Real.pi * (m₁ : ℝ) * r₁),
          riemannianEDistOf g (ν s).proj (Ψ w) < ENNReal.ofReal (2 * Ω₁ * r₁) := by
  set L : ℝ := 32 * Real.pi * (m₁ : ℝ) * r₁ with hLdef
  set R : ℝ := Ω₁ ^ 2 * ω₀ * r₁ with hRdef
  have hωpos : 0 < ω₀ := by linarith only [hω]
  have hmReal : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast hm
  have hpi := Real.pi_pos
  have hLpos : 0 < L := by rw [hLdef]; positivity
  have hRpos : 0 < R := by rw [hRdef]; positivity
  have hconvex : ∀ s ∈ Icc 0 L, 0 ≤ almostFlatGeodesicCurvature Y ν s := fun s hs =>
    (by positivity : (0 : ℝ) ≤ 1 / (2 * r₁)).trans (curvature s hs).1
  -- A11: the Fermi chart and its induced Fermi strip
  obtain ⟨W, J, data, fermi, -, scaleEq, -, -⟩ :=
    almost_flat_fermi_chart_surface g smooth isometric regular minimal nonpositive curve
      hRpos.le (by positivity : (0 : ℝ) < r₁ / 2) hconvex compact
  have stripW : almostFlatStrip L R ⊆ W := (almostFlatStrip_subset_closedStrip L R).trans data.closed
  -- Base length, geodesic curvature, turning and extrinsic ball bounds
  have hlenEq : almostFlatLevelLength J 0 L 0 = 32 * Real.pi * (m₁ : ℝ) * r₁ :=
    (almost_flat_fermi_chart_base_length data hLpos.le).trans hLdef
  have hkg : ∀ s ∈ Icc 0 L,
      J (polarParameterCLM (0, s)) ≤ 2 * r₁ * radialPartial J (polarParameterCLM (0, s)) := by
    intro s hs
    rw [(data.initial s hs).1, (data.initial s hs).2]
    exact ((div_le_iff₀ (by positivity : (0 : ℝ) < 2 * r₁)).mp (curvature s hs).1).trans_eq
      (mul_comm _ _)
  have hturning : almostFlatLevelCurvature J 0 L 0 ≤ 64 * Real.pi * (m₁ : ℝ) := by
    have hInt : IntervalIntegrable (fun s => radialPartial J (polarParameterCLM (0, s))) volume 0 L :=
      (almost_flat_slice_continuous (radialPartial_smooth data.smoothJ).continuous 0).intervalIntegrable 0 L
    have hle : almostFlatLevelCurvature J 0 L 0 ≤ ∫ _ in (0 : ℝ)..L, (2 / r₁) := by
      unfold almostFlatLevelCurvature
      apply intervalIntegral.integral_mono_on hLpos.le hInt intervalIntegrable_const
      intro s hs
      rw [(data.initial s hs).2]
      exact (curvature s hs).2
    have heval : (∫ _ in (0 : ℝ)..L, (2 / r₁)) = 64 * Real.pi * (m₁ : ℝ) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, hLdef]
      field_simp [hr.ne']
      ring
    exact hle.trans_eq heval
  have hbase : ∀ s ∈ Icc 0 L,
      ‖coordinateToEuclidean ((Y ∘ almostFlatFermiMap g ν) (polarParameterCLM (0, s)))‖ ≤ 2 * r₁ := by
    intro s hs
    simp only [Function.comp_apply, data.base s]
    exact ball s hs
  -- `[Sc]` potential bound and lifted strip stability
  have hpot := almost_flat_unconditional_fermi_potential g smooth isometric regular minimal
    nonpositive stable data hr compact
  have stableU : ∀ f : M → ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ univ →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2 * 1 * surfaceGaussianCurvature g x) f := by
    intro f hf hc _
    have e : (fun x => -2 * 1 * surfaceGaussianCurvature g x) =
        fun x => -2 * surfaceGaussianCurvature g x := by
      funext x
      ring
    rw [e]
    exact stable f hf hc
  have hstab := almost_flat_chart_stability g stableU data.openW data.diffeo data.smoothJ
    data.positiveJ data.metric (isOpen_almostFlatStrip L R) stripW (subset_univ _)
  -- Apply the core statement and push forward along the Fermi map
  obtain ⟨T, Ψc, u, α, graph, located⟩ :=
    core (Y ∘ almostFlatFermiMap g ν) J W r₁ L hr hLpos fermi hlenEq hkg hturning hbase hpot hstab
  have continuousΦ : ContinuousOn (almostFlatFermiMap g ν) W := fun z hz =>
    (data.diffeo ⟨z, hz⟩).contMDiffAt.continuousAt.continuousWithinAt
  have mapsΦ : MapsTo Ψc (almostFlatLogRegion (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α 2) W :=
    fun w hw => stripW (located w hw).1
  have graphM := graph.comp continuousΦ mapsΦ (fun _ _ => rfl) (fun z hz => (scaleEq z hz).symm)
  -- Distance witness just outside the inner circle `r = Ω₁ r₁ / 2`
  have hΩr : 0 < Ω₁ * r₁ := mul_pos hΩ hr
  let w₀ : ℂ := ⟨Real.log (3 * (Ω₁ * r₁) / 4), α + Real.pi⟩
  have hw₀ : w₀ ∈ almostFlatLogRegion (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α 2 := by
    refine ⟨Real.log_lt_log (by positivity) (by linarith only [hΩr]),
      Real.log_lt_log (by positivity) (by nlinarith only [hω, hΩr]),
      by simp only [w₀]; linarith only [hpi],
      by simp only [w₀]; push_cast; linarith only [hpi]⟩
  obtain ⟨hinside, hre⟩ := located w₀ hw₀
  have hexp : Real.exp w₀.re = 3 * (Ω₁ * r₁) / 4 := Real.exp_log (by positivity)
  rw [hexp] at hre
  have hdist := data.distance (Ψc w₀) (stripW hinside) hinside.1.le
  refine ⟨T, almostFlatFermiMap g ν ∘ Ψc, u, α, graphM,
    fun w hw => ⟨Ψc w, (located w hw).1, rfl⟩,
    w₀, hw₀, (Ψc w₀).im, ⟨hinside.2.2.1.le, hinside.2.2.2.le⟩,
    lt_of_le_of_lt hdist ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_)⟩
  linarith only [hre, hΩr]

/-- **Weighted/local CM I Corollary II.1.23 on a Fermi sector** (core-parametrized form):
for `c ≥ 1/2` weighted stability on a set `U` containing the closed `r₁ / 8`-tube of the
Fermi sector, arbitrary `N ≥ 1`, base length `Λ m₁ r₁`, `k_g ≥ 1 / (2 r₁)` and
`∫_γ k_g ≤ K₀ m₁`. -/
theorem almost_flat_unconditional_fermi_weighted_graph_of_core
    {ω₀ ε c Λ K₀ : ℝ} {N m₁ : ℕ} {Ω₁ : ℝ}
    (core : AlmostFlatSectorStatement ω₀ (ε / 2) N c Λ K₀ almostFlatScaleHalfStableBound m₁ Ω₁)
    (hω : 8 < ω₀) (hN : 0 < N) (hc : 1 / 2 ≤ c) (hΛ : 0 < Λ) (hm : 0 < m₁) (hΩ : 0 < Ω₁)
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w) =
          g.inner p v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    {U : Set M}
    (weightedStable : ∀ f : M → ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ U →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2 * c * surfaceGaussianCurvature g x) f)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} (curve : AlmostFlatNormalCurve g ν)
    {r₁ : ℝ} (hr : 0 < r₁)
    (curvatureLower : ∀ s ∈ Icc 0 (Λ * (m₁ : ℝ) * r₁),
      1 / (2 * r₁) ≤ almostFlatGeodesicCurvature Y ν s)
    (turning : ∫ s in (0 : ℝ)..(Λ * (m₁ : ℝ) * r₁),
      almostFlatGeodesicCurvature Y ν s ≤ K₀ * (m₁ : ℝ))
    (ball : ∀ s ∈ Icc 0 (Λ * (m₁ : ℝ) * r₁),
      ‖coordinateToEuclidean (Y (ν s).proj)‖ ≤ 2 * r₁)
    (compact : ∀ s ∈ Icc 0 (Λ * (m₁ : ℝ) * r₁),
      IsCompact {x | riemannianEDistOf g (ν s).proj x ≤
        ENNReal.ofReal (Ω₁ ^ 2 * ω₀ * r₁ + r₁ / 8)})
    (tube : ∀ z ∈ almostFlatClosedStrip (Λ * (m₁ : ℝ) * r₁) (Ω₁ ^ 2 * ω₀ * r₁),
      {x | riemannianEDistOf g (almostFlatFermiMap g ν z) x ≤ ENNReal.ofReal (r₁ / 8)} ⊆ U) :
    ∃ (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (Ψ : ℂ → M) (u : ℂ → ℝ) (α : ℝ),
      AlmostFlatMultigraph Y (surfaceCurvatureScale Y) T Ψ u
        (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α N (ε / 2) ∧
      (∀ w ∈ almostFlatLogRegion (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α N,
        ∃ z ∈ almostFlatStrip (Λ * (m₁ : ℝ) * r₁) (Ω₁ ^ 2 * ω₀ * r₁),
          Ψ w = almostFlatFermiMap g ν z) ∧
      ∃ w ∈ almostFlatLogRegion (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α N,
        ∃ s ∈ Icc 0 (Λ * (m₁ : ℝ) * r₁),
          riemannianEDistOf g (ν s).proj (Ψ w) < ENNReal.ofReal (2 * Ω₁ * r₁) := by
  set L : ℝ := Λ * (m₁ : ℝ) * r₁ with hLdef
  set R : ℝ := Ω₁ ^ 2 * ω₀ * r₁ with hRdef
  have hωpos : 0 < ω₀ := by linarith only [hω]
  have hmReal : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast hm
  have hpi := Real.pi_pos
  have hLpos : 0 < L := by rw [hLdef]; positivity
  have hRpos : 0 < R := by rw [hRdef]; positivity
  have hconvex : ∀ s ∈ Icc 0 L, 0 ≤ almostFlatGeodesicCurvature Y ν s := fun s hs =>
    (by positivity : (0 : ℝ) ≤ 1 / (2 * r₁)).trans (curvatureLower s hs)
  -- A11: the Fermi chart and its induced Fermi strip
  obtain ⟨W, J, data, fermi, -, scaleEq, -, -⟩ :=
    almost_flat_fermi_chart_surface g smooth isometric regular minimal nonpositive curve
      hRpos.le (by positivity : (0 : ℝ) < r₁ / 8) hconvex compact
  have stripW : almostFlatStrip L R ⊆ W := (almostFlatStrip_subset_closedStrip L R).trans data.closed
  have hlenEq : almostFlatLevelLength J 0 L 0 = Λ * (m₁ : ℝ) * r₁ :=
    (almost_flat_fermi_chart_base_length data hLpos.le).trans hLdef
  have hkg : ∀ s ∈ Icc 0 L,
      J (polarParameterCLM (0, s)) ≤ 2 * r₁ * radialPartial J (polarParameterCLM (0, s)) := by
    intro s hs
    rw [(data.initial s hs).1, (data.initial s hs).2]
    exact ((div_le_iff₀ (by positivity : (0 : ℝ) < 2 * r₁)).mp (curvatureLower s hs)).trans_eq
      (mul_comm _ _)
  have hturning : almostFlatLevelCurvature J 0 L 0 ≤ K₀ * (m₁ : ℝ) := by
    rw [almost_flat_fermi_chart_base_turning data hLpos.le]
    exact turning
  have hbase : ∀ s ∈ Icc 0 L,
      ‖coordinateToEuclidean ((Y ∘ almostFlatFermiMap g ν) (polarParameterCLM (0, s)))‖ ≤ 2 * r₁ := by
    intro s hs
    simp only [Function.comp_apply, data.base s]
    exact ball s hs
  -- B2 `[Sc]` for `c ≥ 1/2`-weighted local stability on the `r₁ / 8`-tube
  have hcompactTube : ∀ z ∈ almostFlatClosedStrip L R,
      IsCompact {x | riemannianEDistOf g (almostFlatFermiMap g ν z) x ≤ ENNReal.ofReal (r₁ / 8)} :=
    fun z hz => almost_flat_fermi_chart_strip_compact data (by positivity) compact hz
  have hpot : ∀ z ∈ almostFlatStrip L R,
      0 ≤ almostFlatPotential J z ∧
        almostFlatPotential J z ≤ almostFlatScaleHalfStableBound / r₁ ^ 2 := fun z hz =>
    almost_flat_scale_half_stable_potential g smooth isometric regular minimal nonpositive
      hc weightedStable data.openW data.diffeo data.smoothJ data.positiveJ data.metric hr
      data.closed hcompactTube tube z (almostFlatStrip_subset_closedStrip L R hz)
  have hinto : almostFlatFermiMap g ν '' almostFlatStrip L R ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    apply tube z (almostFlatStrip_subset_closedStrip L R hz)
    show riemannianEDistOf g (almostFlatFermiMap g ν z) (almostFlatFermiMap g ν z) ≤ _
    rw [riemannianEDistOf_self]
    exact zero_le
  have hstab := almost_flat_chart_stability g weightedStable data.openW data.diffeo data.smoothJ
    data.positiveJ data.metric (isOpen_almostFlatStrip L R) stripW hinto
  -- Apply the core statement and push forward along the Fermi map
  obtain ⟨T, Ψc, u, α, graph, located⟩ :=
    core (Y ∘ almostFlatFermiMap g ν) J W r₁ L hr hLpos fermi hlenEq hkg hturning hbase hpot hstab
  have continuousΦ : ContinuousOn (almostFlatFermiMap g ν) W := fun z hz =>
    (data.diffeo ⟨z, hz⟩).contMDiffAt.continuousAt.continuousWithinAt
  have mapsΦ : MapsTo Ψc (almostFlatLogRegion (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α N) W :=
    fun w hw => stripW (located w hw).1
  have graphM := graph.comp continuousΦ mapsΦ (fun _ _ => rfl) (fun z hz => (scaleEq z hz).symm)
  -- Distance witness just outside the inner circle `r = Ω₁ r₁ / 2`
  have hΩr : 0 < Ω₁ * r₁ := mul_pos hΩ hr
  have hcastN : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  let w₀ : ℂ := ⟨Real.log (3 * (Ω₁ * r₁) / 4), α + Real.pi⟩
  have hw₀ : w₀ ∈ almostFlatLogRegion (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α N := by
    refine ⟨Real.log_lt_log (by positivity) (by linarith only [hΩr]),
      Real.log_lt_log (by positivity) (by nlinarith only [hω, hΩr]),
      by simp only [w₀]; linarith only [hpi],
      by simp only [w₀]; nlinarith only [hpi, hcastN]⟩
  obtain ⟨hinside, hre⟩ := located w₀ hw₀
  have hexp : Real.exp w₀.re = 3 * (Ω₁ * r₁) / 4 := Real.exp_log (by positivity)
  rw [hexp] at hre
  have hdist := data.distance (Ψc w₀) (stripW hinside) hinside.1.le
  refine ⟨T, almostFlatFermiMap g ν ∘ Ψc, u, α, graphM,
    fun w hw => ⟨Ψc w, (located w hw).1, rfl⟩,
    w₀, hw₀, (Ψc w₀).im, ⟨hinside.2.2.1.le, hinside.2.2.2.le⟩,
    lt_of_le_of_lt hdist ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_)⟩
  linarith only [hre, hΩr]

end ConditionalFermi

/-- **Unconditional CM I Corollary II.1.23**: given `ω₀ > 8` and `ε > 0`, there exist
universal constants `m₁ > 0` and `Ω₁ > 12` (independent of the surface `M`, the curve `γ`
and the scale `r₁`) such that on every globally stable smooth isometric minimal immersion
and every unit-speed curve `γ = proj ∘ ν` of length `32π m₁ r₁` in `B_{2r₁}` with
`1 / (2 r₁) ≤ k_g ≤ 2 / r₁` and compact `(Ω₁² ω₀ r₁ + r₁ / 2)`-balls, the Fermi sector
contains a `2`-valued almost flat graph over `Ω₁ r₁ / 2 < r < 2 ω₀ Ω₁ r₁` with gradient
`≤ ε / 2`, `|A| ≤ ε / (2 r)`, and a point within intrinsic distance `< 2 Ω₁ r₁` of `γ`. -/
theorem almost_flat_unconditional_subsector_graph.{u} {ω₀ ε : ℝ} (hω : 8 < ω₀) (hε : 0 < ε) :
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
        (∀ f : M → ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
          0 ≤ intrinsicJacobiEnergy g (fun x => -2 * surfaceGaussianCurvature g x) f) →
        ∀ {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M}, AlmostFlatNormalCurve g ν →
        ∀ {r₁ : ℝ}, 0 < r₁ →
        (∀ s ∈ Icc 0 (32 * Real.pi * (m₁ : ℝ) * r₁),
          1 / (2 * r₁) ≤ almostFlatGeodesicCurvature Y ν s ∧
            almostFlatGeodesicCurvature Y ν s ≤ 2 / r₁) →
        (∀ s ∈ Icc 0 (32 * Real.pi * (m₁ : ℝ) * r₁),
          ‖coordinateToEuclidean (Y (ν s).proj)‖ ≤ 2 * r₁) →
        (∀ s ∈ Icc 0 (32 * Real.pi * (m₁ : ℝ) * r₁),
          IsCompact {x | riemannianEDistOf g (ν s).proj x ≤
            ENNReal.ofReal (Ω₁ ^ 2 * ω₀ * r₁ + r₁ / 2)}) →
        ∃ (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (Ψ : ℂ → M) (u : ℂ → ℝ) (α : ℝ),
          AlmostFlatMultigraph Y (surfaceCurvatureScale Y) T Ψ u
            (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α 2 (ε / 2) ∧
          (∀ w ∈ almostFlatLogRegion (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α 2,
            ∃ z ∈ almostFlatStrip (32 * Real.pi * (m₁ : ℝ) * r₁) (Ω₁ ^ 2 * ω₀ * r₁),
              Ψ w = almostFlatFermiMap g ν z) ∧
          ∃ w ∈ almostFlatLogRegion (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α 2,
            ∃ s ∈ Icc 0 (32 * Real.pi * (m₁ : ℝ) * r₁),
              riemannianEDistOf g (ν s).proj (Ψ w) < ENNReal.ofReal (2 * Ω₁ * r₁) := by
  obtain ⟨m₁, Ω₁, hm, hΩ12, core⟩ := almost_flat_sector_statement_exists (ω₀ := ω₀) (ε := ε / 2)
    hω (half_pos hε) 2 (c := 1) (Λ := 32 * Real.pi) (K₀ := 64 * Real.pi)
    (Cs := almostFlatUnconditionalStableBound) (by norm_num) (by positivity)
  refine ⟨m₁, Ω₁, hm, hΩ12, ?_⟩
  intro M _ _ _ _ _ _ _ g Y smooth isometric regular minimal nonpositive stable ν curve r₁ hr
    curvature ball compact
  exact almost_flat_unconditional_fermi_graph_of_core core hω hm (by linarith only [hΩ12]) g
    smooth isometric regular minimal nonpositive stable curve hr curvature ball compact

/-- **Unconditional weighted/local CM I Corollary II.1.23** on a Fermi sector: universal
constants `m₁ > 0`, `Ω₁ > 12` for any `ω₀ > 8`, `ε > 0`, `N > 0`, stability weight `c ≥ 1/2`,
base-length factor `Λ > 0` and turning bound `K₀ : ℝ`, requiring weighted stability only on a
set `U` containing the closed `r₁ / 8`-tube of the Fermi sector. -/
theorem almost_flat_unconditional_fermi_weighted_graph.{u} {ω₀ ε c Λ K₀ : ℝ} {N : ℕ}
    (hω : 8 < ω₀) (hε : 0 < ε) (hN : 0 < N) (hc : 1 / 2 ≤ c) (hΛ : 0 < Λ) :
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
          0 ≤ intrinsicJacobiEnergy g (fun x => -2 * c * surfaceGaussianCurvature g x) f) →
        ∀ {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M}, AlmostFlatNormalCurve g ν →
        ∀ {r₁ : ℝ}, 0 < r₁ →
        (∀ s ∈ Icc 0 (Λ * (m₁ : ℝ) * r₁),
          1 / (2 * r₁) ≤ almostFlatGeodesicCurvature Y ν s) →
        (∫ s in (0 : ℝ)..(Λ * (m₁ : ℝ) * r₁),
          almostFlatGeodesicCurvature Y ν s ≤ K₀ * (m₁ : ℝ)) →
        (∀ s ∈ Icc 0 (Λ * (m₁ : ℝ) * r₁),
          ‖coordinateToEuclidean (Y (ν s).proj)‖ ≤ 2 * r₁) →
        (∀ s ∈ Icc 0 (Λ * (m₁ : ℝ) * r₁),
          IsCompact {x | riemannianEDistOf g (ν s).proj x ≤
            ENNReal.ofReal (Ω₁ ^ 2 * ω₀ * r₁ + r₁ / 8)}) →
        (∀ z ∈ almostFlatClosedStrip (Λ * (m₁ : ℝ) * r₁) (Ω₁ ^ 2 * ω₀ * r₁),
          {x | riemannianEDistOf g (almostFlatFermiMap g ν z) x ≤ ENNReal.ofReal (r₁ / 8)} ⊆ U) →
        ∃ (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (Ψ : ℂ → M) (u : ℂ → ℝ) (α : ℝ),
          AlmostFlatMultigraph Y (surfaceCurvatureScale Y) T Ψ u
            (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α N (ε / 2) ∧
          (∀ w ∈ almostFlatLogRegion (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α N,
            ∃ z ∈ almostFlatStrip (Λ * (m₁ : ℝ) * r₁) (Ω₁ ^ 2 * ω₀ * r₁),
              Ψ w = almostFlatFermiMap g ν z) ∧
          ∃ w ∈ almostFlatLogRegion (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α N,
            ∃ s ∈ Icc 0 (Λ * (m₁ : ℝ) * r₁),
              riemannianEDistOf g (ν s).proj (Ψ w) < ENNReal.ofReal (2 * Ω₁ * r₁) := by
  obtain ⟨m₁, Ω₁, hm, hΩ12, core⟩ := almost_flat_sector_statement_exists (ω₀ := ω₀) (ε := ε / 2)
    hω (half_pos hε) N (c := c) (Λ := Λ) (K₀ := K₀)
    (Cs := almostFlatScaleHalfStableBound) hc hΛ
  refine ⟨m₁, Ω₁, hm, hΩ12, ?_⟩
  intro M _ _ _ _ _ _ _ g Y smooth isometric regular minimal nonpositive U weightedStable ν curve
    r₁ hr curvatureLower turning ball compact tube
  exact almost_flat_unconditional_fermi_weighted_graph_of_core core hω hN hc hΛ hm
    (by linarith only [hΩ12]) g smooth isometric regular minimal nonpositive weightedStable curve
    hr curvatureLower turning ball compact tube

/-- **Unconditional CM I Corollary II.1.34 (= CM II Corollary 4.2)**: given `ω₀ > 8`,
`ε > 0`, `C₀ : ℝ` and `N > 0`, there exist universal constants `m₁ > 0` and `Ω₁ > 12`
discharging the `core` hypothesis of `almost_flat_scale_half_stable_graph`. Neither
`ε / 2 < 1` nor `0 ≤ C₀` is needed. -/
theorem almost_flat_unconditional_half_stable_graph.{u} {ω₀ ε C₀ : ℝ} {N : ℕ}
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
        ∀ (y : M), Y y = 0 → ∀ {r₁ θ₁ θ₂ : ℝ}, 0 < r₁ → θ₁ < θ₂ →
        IsCompact {x | riemannianEDistOf g y x ≤ ENNReal.ofReal (2 * r₁ + Ω₁ ^ 2 * ω₀ * r₁)} →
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
          (∀ w ∈ almostFlatLogRegion (Ω₁ * r₁) (ω₀ * Ω₁ * r₁) α N,
            ∃ r ∈ Icc r₁ (r₁ + Ω₁ ^ 2 * ω₀ * r₁), ∃ θ ∈ Icc θ₁ θ₂,
              Ψ w = almostFlatScalePolarPoint g y r θ) ∧
          ∃ w ∈ almostFlatLogRegion (Ω₁ * r₁) (ω₀ * Ω₁ * r₁) α N, ∃ θ ∈ Icc θ₁ θ₂,
            riemannianEDistOf g (almostFlatScalePolarPoint g y r₁ θ) (Ψ w) <
              ENNReal.ofReal (4 * Ω₁ * r₁) := by
  obtain ⟨m₁, Ω₁, hm, hΩ12, core⟩ := almost_flat_sector_statement_exists (ω₀ := ω₀) (ε := ε / 2)
    hω (half_pos hε) N (c := 1 / 2) (Λ := 1) (K₀ := C₀)
    (Cs := almostFlatScaleHalfStableBound) le_rfl one_pos
  refine ⟨m₁, Ω₁, hm, hΩ12, ?_⟩
  intro M _ _ _ _ _ _ _ g Y smooth isometric regular minimal nonpositive U halfStable y origin
    r₁ θ₁ θ₂ positiveR₁ ordered compact length turning tube
  exact almost_flat_scale_half_stable_graph core hω hε hN (by linarith only [hΩ12]) g smooth
    isometric regular minimal nonpositive halfStable y origin positiveR₁ ordered compact length
    turning tube

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_unconditional_fermi_potential
#print axioms TwoAxisHelicoid.almost_flat_unconditional_fermi_graph_of_core
#print axioms TwoAxisHelicoid.almost_flat_unconditional_fermi_weighted_graph_of_core
#print axioms TwoAxisHelicoid.almost_flat_unconditional_subsector_graph
#print axioms TwoAxisHelicoid.almost_flat_unconditional_fermi_weighted_graph
#print axioms TwoAxisHelicoid.almost_flat_unconditional_half_stable_graph
