import TwoAxisHelicoid.AlmostFlatSubsectorTotalCurvature
import TwoAxisHelicoid.AlmostFlatSubsectorChartFermi
import TwoAxisHelicoid.StableUniversalCurvatureEstimate

/-!
# CM I Lemma II.1.1 on a stable minimal immersion, in a strip chart

`almost_flat_chart_total_curvature`: let `Y : M → ℝ³` be a smooth isometric
minimal immersion of a stable surface (the hypothesis block of
`stable_immersed_universal_curvature_estimate`, with global stability), and
let `Φ : ℂ → M` be a local diffeomorphism on an open `W` containing the closed
strip `[0, R] × [0, L]`, with pullback metric `dt² + J² ds²` (for instance the
normal exponential map of a curve, or a polar chart). If the intrinsic
`r₁`-balls about the points of the strip are compact, the base curve has
`k_g ≥ 0`, `Length ≤ 3π m r₁` and `∫ k_g ≤ K₀ m`, then CM's (II.1.2) and
(II.1.3) hold, with `Cs = 8 C²` from the curvature estimate `[Sc]`.

The total curvature `almostFlatTotalCurvature J` is `∫∫ |A|² J dt ds` over the
parameter box, i.e. the total curvature of the sector counted with
multiplicity (`almost_flat_chart_total_curvature_eq`). No injectivity of `Φ`,
embeddedness of `Y`, disk topology or auxiliary curve is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Bundle Manifold Filter Metric Topology
open scoped ContDiff Manifold Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- `|A|² ≤ Cs/r₁²` with `Cs = 8 C²`, `C` the universal constant of `[Sc]`. -/
def almostFlatStableBound : ℝ := 8 * universalStableCurvatureConstant ^ 2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

omit [SigmaCompactSpace M] [PreconnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] in
/-- The strip total curvature is the parameter integral of `|A|² = -2K`. -/
theorem almost_flat_chart_total_curvature_eq
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w) =
          g.inner p v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {Φ : ℂ → M} {W : Set ℂ} (openW : IsOpen W)
    (localΦ : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ Φ W)
    {J : ℂ → ℝ} (smoothJ : ContDiff ℝ ∞ J) (positiveJ : ∀ z, 0 < J z)
    (pullback : ∀ z ∈ W, pullbackMetricCoefficients g Φ z = polarDiagonalBilinear J z)
    {L R : ℝ} (hL : 0 ≤ L) (closed : almostFlatClosedStrip L R ⊆ W) {t₁ t₂ : ℝ}
    (h₁ : 0 ≤ t₁) (h₁₂ : t₁ ≤ t₂) (h₂ : t₂ ≤ R) :
    almostFlatTotalCurvature J t₁ t₂ 0 L =
      ∫ t in t₁..t₂, ∫ s in (0:ℝ)..L,
        -2 * surfaceGaussianCurvature g (Φ (polarParameterCLM (t, s))) *
          J (polarParameterCLM (t, s)) := by
  obtain ⟨-, curvature, -⟩ := almost_flat_chart_fermi_surface g smooth isometric regular minimal
    openW localΦ smoothJ positiveJ pullback closed
  unfold almostFlatTotalCurvature
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le h₁₂] at ht
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hL] at hs
  simp only
  rw [curvature _ (closed (polarParameterCLM_mem_closedStrip ⟨h₁.trans ht.1, ht.2.trans h₂⟩ hs))]

/-- CM I Lemma II.1.1 on a stable minimal immersion, in a strip chart. -/
theorem almost_flat_chart_total_curvature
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
    {Φ : ℂ → M} {W : Set ℂ} (openW : IsOpen W)
    (localΦ : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ Φ W)
    {J : ℂ → ℝ} (smoothJ : ContDiff ℝ ∞ J) (positiveJ : ∀ z, 0 < J z)
    (pullback : ∀ z ∈ W, pullbackMetricCoefficients g Φ z = polarDiagonalBilinear J z)
    {L R r₁ m K₀ : ℝ} (hL : 0 < L) (hr : 0 < r₁) (hm : 0 ≤ m) (hK : 0 ≤ K₀)
    (closed : almostFlatClosedStrip L R ⊆ W)
    (convex : ∀ s ∈ Icc 0 L, 0 ≤ radialPartial J (polarParameterCLM (0, s)))
    (length : almostFlatLevelLength J 0 L 0 ≤ 3 * Real.pi * m * r₁)
    (turning : almostFlatLevelCurvature J 0 L 0 ≤ K₀ * m)
    (compact : ∀ z ∈ almostFlatStrip L R,
      IsCompact {x | riemannianEDistOf g (Φ z) x ≤ ENNReal.ofReal r₁}) :
    (∀ Ω : ℝ, 4 ≤ Ω → Ω * r₁ ≤ R / (3 * Ω) →
      almostFlatTotalCurvature J (Ω * r₁) (R / (3 * Ω)) 0 L ≤
        almostFlatSideConstant almostFlatStableBound * (R / r₁) +
          almostFlatLogConstant almostFlatStableBound K₀ * (m + R / r₁) / Real.log Ω) ∧
    ∀ t ∈ Icc (2 * r₁) (R / 3),
      t * almostFlatLevelCurvature J 0 L 0 ≤ almostFlatLevelLength J 0 L t ∧
      almostFlatLevelLength J 0 L t ≤
        almostFlatLengthConstant almostFlatStableBound K₀ * (m + R / r₁) * t := by
  obtain ⟨-, -, -, scale, nonneg⟩ := almost_flat_chart_fermi_surface g smooth isometric regular
    minimal openW localΦ smoothJ positiveJ pullback closed
  have stripW : almostFlatStrip L R ⊆ W := (almostFlatStrip_subset_closedStrip L R).trans closed
  -- `[Sc]`: `|A|² ≤ 8 C² / r₁²`
  have potential : ∀ z ∈ almostFlatStrip L R,
      0 ≤ almostFlatPotential J z ∧ almostFlatPotential J z ≤ almostFlatStableBound / r₁ ^ 2 := by
    intro z hz
    refine ⟨nonneg z (stripW hz), ?_⟩
    have ball : IsCompact {x | riemannianEDistOf g (Φ z) x ≤ ENNReal.ofReal (2 * (r₁ / 2))} := by
      rw [show 2 * (r₁ / 2) = r₁ by ring]
      exact compact z hz
    have sc := stable_immersed_universal_curvature_estimate g smooth isometric regular minimal
      nonpositive stable (Φ z) (r₁ / 2) (by positivity) ball
    have κ0 := surfaceCurvatureScale_nonnegative Y (Φ z)
    have κ : surfaceCurvatureScale Y (Φ z) ≤ 2 * universalStableCurvatureConstant / r₁ := by
      rw [le_div_iff₀ hr]
      linarith
    rw [scale z (stripW hz), almostFlatStableBound]
    have sq : surfaceCurvatureScale Y (Φ z) ^ 2 ≤ (2 * universalStableCurvatureConstant / r₁) ^ 2 :=
      pow_le_pow_left₀ κ0 κ 2
    have e : 8 * universalStableCurvatureConstant ^ 2 / r₁ ^ 2 =
        2 * (2 * universalStableCurvatureConstant / r₁) ^ 2 := by
      field_simp
      ring
    rw [e]
    linarith
  -- stability of the strip, weight `1`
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
  have stableStrip := almost_flat_chart_stability g stableU openW localΦ smoothJ positiveJ pullback
    (isOpen_almostFlatStrip L R) stripW (subset_univ _)
  have bound : (0 : ℝ) ≤ almostFlatStableBound := by
    rw [almostFlatStableBound]
    positivity
  exact almost_flat_strip_total_curvature smoothJ positiveJ hL hr hm (by norm_num) bound hK
    potential convex length turning stableStrip

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_chart_total_curvature_eq
#print axioms TwoAxisHelicoid.almost_flat_chart_total_curvature
