import TwoAxisHelicoid.TubeRegularTiltGraph
import TwoAxisHelicoid.TubeSheetUpgrade

/-!
# R1′: the middle sheet of an F6 disk stays between the walls

`f6_sheet_stays_between_walls` is R1′ of study §4.12(A) in single-valued form over a bounded
convex set `K`. Its data:

* `Σ` (`Y : M → ℝ³`): a regular minimal immersion, proper over `O`.
* The F6 disk `Q` with regular locus `N` and Cartesian immersion `X`. `Σ` misses the open disk
  `Γ°` (`avoid`).
* Walls `u₁ < u₃` over `Ω ⊇ N_r(K)`: δ-Lipschitz graphs inside `Γ°`, with gap `≤ w₀`.
* A starting point `x₀ ∈ N` over `k₀ ∈ K`, strictly between the walls, with vertical tilt `≤ κ`.
* (P) Points of `Σ` on the vertical segments over `k₀` between `u₁` and the sheet, and between
  the sheet and `u₃` (`presentBelow`, `presentAbove`).
* (I)+(D) as one explicit hypothesis (`swept`): along every continuation of the sheet from
  `x₀` over a convex part of `K` between the walls, the intrinsic `2R`-balls of `N` are compact.
  This says the swept region has no branch points and stays away from `∂Γ`.

Conclusion: a continuous lift `φ : K → N` through `x₀` whose graph lies strictly between the
walls, with vertical tilt `≤ κ` everywhere.

Proof: `convex_exhaustion_lift` with
* sections from S1 (`barrier_regular_locus_horizontal_tilted_sheet`),
* the upgrade from S2 (`sheet_between_walls_on_extension`) and S3 (`sheet_slope_from_walls`),
* compactness from `swept`.

The constants are explicit hypotheses:
* `r = (R/C)(ρ/16)` is the S1 radius and `s₁ = 2K(κ, ρ)` the S1 slope.
* `s + t + ρ_H < r - 8r₁` fits the exhaustion step, the S3 segment and the Heinz disk.
* `w₀ + (s₁ + δ) r ≤ r₁/100` is R1's thinness.
* `w₀/t + 2δ + 7·3072 t/ρ_H ≤ κ` closes the induction.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Manifold Bundle MeasureTheory Topology InnerProductSpace Metric Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Topology ContDiff Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

local instance tubeSheetStaysLocallyCompact (N : TopologicalSpace.Opens ℂ) :
    LocallyCompactSpace N :=
  N.isOpen.locallyCompactSpace
local instance tubeSheetStaysSigmaCompact (N : TopologicalSpace.Opens ℂ) :
    SigmaCompactSpace N := by
  infer_instance

section Domain

variable {δ : EuclideanSpace ℝ (Fin 3) → ℝ}
  (hδ : ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ,ℝ) ∞ δ)
  (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) (hU : ∀ x,x∈U ↔ 0<δ x)

/-- **R1′ (`f6_sheet_stays_between_walls`).** -/
theorem f6_sheet_stays_between_walls
    (flat : ∃ C ρ : ℝ,0<ρ ∧ ∀ x : EuclideanSpace ℝ (Fin 3),δ x=1 →
      ∀ w : EuclideanSpace ℝ (Fin 3),‖w‖≤ρ → 1-C*‖w‖^4≤δ (x+w))
    {γU : freeLoop U} (hγ : IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU)
    {q : C(closedDisk,U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q)
    (core : ∀ z∈closedBall (0:ℂ) 1,δ (Q z)=1)
    (harmonic : ∀ z∈ball (0:ℂ) 1,HarmonicAt (fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z)
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (continuousY : Continuous Y) (regularY : ∀ y, RegularImmersionChart Y (chartAt ℂ y))
    (minimalY : ∀ y, coordinateMeanCurvature (Y ∘ (chartAt ℂ y).symm) ((chartAt ℂ y) y) = 0)
    {O : Set (Fin 3 → ℝ)} (properY : ∀ K, IsCompact K → K ⊆ O → IsCompact (Y ⁻¹' K))
    (avoid : ∀ y, ∀ a ∈ ball (0 : ℂ) 1,
      surfaceCartesianEquiv (Q a : EuclideanSpace ℝ (Fin 3)) ≠ Y y)
    {Ω : Set ℂ} {u₁ u₃ : ℂ → ℝ} (continuous₁ : ContinuousOn u₁ Ω)
    (continuous₃ : ContinuousOn u₃ Ω) {δw : ℝ} (nonnegativeδ : 0 ≤ δw)
    (lipschitz : ∀ x ρ, closedBall x ρ ⊆ Ω → ∀ z ∈ closedBall x ρ,
      |u₁ z - u₁ x| ≤ δw * ‖z - x‖ ∧ |u₃ z - u₃ x| ≤ δw * ‖z - x‖)
    (lower : ∀ z ∈ Ω, ∃ a ∈ ball (0 : ℂ) 1,
      surfaceCartesianEquiv (Q a : EuclideanSpace ℝ (Fin 3)) = wallGraphPoint u₁ z)
    (upper : ∀ z ∈ Ω, ∃ a ∈ ball (0 : ℂ) 1,
      surfaceCartesianEquiv (Q a : EuclideanSpace ℝ (Fin 3)) = wallGraphPoint u₃ z)
    {w₀ : ℝ} (gap : ∀ z ∈ Ω, u₃ z - u₁ z ≤ w₀) {r₁ : ℝ}
    (room : ∀ z ∈ Ω, ∀ P, ‖coordinateToEuclidean (P - wallMidpoint u₁ u₃ z)‖ ≤ 9 * r₁ → P ∈ O)
    {K : Set ℂ} (convexK : Convex ℝ K) (boundedK : Bornology.IsBounded K)
    {R ρ κ s t ρH : ℝ} (positiveR : 0 < R) (positiveρ : 0 < ρ) (insideρ : ρ ≤ 1 / 4096)
    (nonnegativeκ : 0 ≤ κ)
    (smallS1 : 2 * (κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ))) ≤ 1 / 1600)
    (marginK : thickening (R / universalStableCurvatureConstant * (ρ / 16)) K ⊆ Ω)
    (positiveS : 0 < s) (positiveT : 0 < t) (positiveH : 0 < ρH) (positive₁ : 0 < r₁)
    (fit : s + t + ρH < R / universalStableCurvatureConstant * (ρ / 16) - 8 * r₁)
    (small : δw ≤ 1 / 1600)
    (thin : w₀ + (2 * (κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ))) + δw) *
      (R / universalStableCurvatureConstant * (ρ / 16)) ≤ r₁ / 100)
    (slope : w₀ / t + 2 * δw + 7 * (3072 / ρH) * t ≤ κ)
    {k₀ : ℂ} (hk₀ : k₀ ∈ K) (x₀ : barrierRegularLocus Q)
    (start : spatialGraphProjection 0 1 (regularLocusCartesian Q x₀) = k₀)
    (between₀ : u₁ k₀ < regularLocusCartesian Q x₀ 2 ∧ regularLocusCartesian Q x₀ 2 < u₃ k₀)
    (tilt₀ : ChartTilt (regularLocusCartesian Q) verticalUnit κ x₀)
    (presentBelow : ∃ y, spatialGraphProjection 0 1 (Y y) = k₀ ∧ u₁ k₀ < Y y 2 ∧
      Y y 2 < regularLocusCartesian Q x₀ 2)
    (presentAbove : ∃ y, spatialGraphProjection 0 1 (Y y) = k₀ ∧
      regularLocusCartesian Q x₀ 2 < Y y 2 ∧ Y y 2 < u₃ k₀)
    (swept : ∀ (S : Set ℂ) (φ : ℂ → barrierRegularLocus Q), Convex ℝ S → S ⊆ K → k₀ ∈ S →
      ContinuousOn φ S → φ k₀ = x₀ →
      (∀ u ∈ S, spatialGraphProjection 0 1 (regularLocusCartesian Q (φ u)) = u ∧
        u₁ u < regularLocusCartesian Q (φ u) 2 ∧ regularLocusCartesian Q (φ u) 2 < u₃ u) →
      ∀ u ∈ S, IsCompact {x | riemannianEDistOf (barrierRegularMetric hQ) (φ u) x ≤
        ENNReal.ofReal (2 * R)}) :
    ∃ φ : ℂ → barrierRegularLocus Q, ContinuousOn φ K ∧ φ k₀ = x₀ ∧
      ∀ u ∈ K, spatialGraphProjection 0 1 (regularLocusCartesian Q (φ u)) = u ∧
        u₁ u < regularLocusCartesian Q (φ u) 2 ∧ regularLocusCartesian Q (φ u) 2 < u₃ u ∧
        ChartTilt (regularLocusCartesian Q) verticalUnit κ (φ u) := by
  let N := barrierRegularLocus Q
  let g := barrierRegularMetric hQ
  let X : N → Fin 3 → ℝ := regularLocusCartesian Q
  let F : ℂ → Fin 3 → ℝ := fun a => surfaceCartesianEquiv (Q a : EuclideanSpace ℝ (Fin 3))
  let pr : N → ℂ := fun y => spatialGraphProjection 0 1 (X y)
  set r := R / universalStableCurvatureConstant * (ρ / 16) with hr
  set s₁ := 2 * (κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ))) with hs₁
  have nonnegativeS₁ : 0 ≤ s₁ := by positivity
  have tiltS1 : κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ)) ≤ 1 / 2 := by
    linarith
  have transverse : s₁ < 1 := by linarith
  have margin : 8 * r₁ < r := by linarith
  have step : s < r := by linarith
  obtain ⟨_, _, regX, minimalX, _, _⟩ :=
    canonical_domain_regular_stable_immersion hδ U hU flat hq hQ core harmonic N
      (barrierRegularLocus_inside Q) (barrierRegularLocus_regular Q)
  have regularX : ∀ x : N, RegularImmersionChart X (chartAt ℂ x) := regX
  have minimalX' : ∀ x : N, coordinateMeanCurvature (X ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x) = 0 :=
    minimalX
  let Good : N → Prop := fun x =>
    (u₁ (pr x) < X x 2 ∧ X x 2 < u₃ (pr x)) ∧ ChartTilt X verticalUnit κ x ∧
      IsCompact {y | riemannianEDistOf g x y ≤ ENNReal.ofReal (2 * R)}
  have unfoldGood : ∀ x, Good x → (u₁ (pr x) < X x 2 ∧ X x 2 < u₃ (pr x)) ∧
      ChartTilt X verticalUnit κ x ∧
      IsCompact {y | riemannianEDistOf g x y ≤ ENNReal.ofReal (2 * R)} := fun _ hx => hx
  have foldGood : ∀ x, ((u₁ (pr x) < X x 2 ∧ X x 2 < u₃ (pr x)) ∧
      ChartTilt X verticalUnit κ x ∧
      IsCompact {y | riemannianEDistOf g x y ≤ ENNReal.ofReal (2 * R)}) → Good x :=
    fun _ hx => hx
  have good₀ : Good x₀ := by
    apply foldGood
    have compact := swept {k₀} (fun _ => x₀) (convex_singleton k₀)
      (singleton_subset_iff.mpr hk₀) (mem_singleton k₀) continuousOn_const rfl (by
        intro u hu
        rw [mem_singleton_iff.mp hu]
        exact ⟨start, between₀⟩) k₀ (mem_singleton k₀)
    have position : pr x₀ = k₀ := start
    rw [position]
    exact ⟨between₀, tilt₀, compact⟩
  have sectionExists : ∀ x : N, ∃ f : ℂ → N, Good x → (f (pr x) = x ∧
      ∀ z ∈ ball (pr x) r,
        riemannianEDistOf g x (f z) ≤ ENNReal.ofReal R ∧ pr (f z) = z ∧ ContinuousAt f z ∧
        ContDiffAt ℝ ∞ (fun w => X (f w)) z ∧
        (∀ v, |fderiv ℝ (fun w => X (f w) 2) z v| ≤ s₁ * ‖v‖) ∧
        ChartTilt X verticalUnit s₁ (f z) ∧ LocallyInjectiveAt pr (f z)) := by
    intro x
    by_cases hx : Good x
    · obtain ⟨-, tiltX, compactX⟩ := unfoldGood x hx
      obtain ⟨f, center, graph⟩ := barrier_regular_locus_horizontal_tilted_sheet hδ U hU flat hγ
        hq hQ core harmonic x positiveR compactX nonnegativeκ tiltX positiveρ insideρ tiltS1
        transverse
      exact ⟨f, fun _ => ⟨center, graph⟩⟩
    · exact ⟨fun _ => x, fun h => absurd h hx⟩
  choose σ hσ using sectionExists
  have upgrade : ∀ n : ℕ, ∀ ψ : ℂ → N,
      ContinuousOn ψ (thickening r (K ∩ closedBall k₀ (n * s))) →
      (∀ w ∈ thickening r (K ∩ closedBall k₀ (n * s)), pr (ψ w) = w) →
      (∀ u ∈ K ∩ closedBall k₀ (n * s), Good (ψ u)) → ψ k₀ = x₀ →
      (∀ w ∈ thickening r (K ∩ closedBall k₀ (n * s)), ∃ u ∈ K ∩ closedBall k₀ (n * s),
        dist w u < r ∧ ψ =ᶠ[𝓝 w] σ (ψ u)) →
      ∀ u ∈ K ∩ closedBall k₀ (n * s + s), Good (ψ u) := by
    intro n ψ continuousψ liftψ goodA ψ₀ germ
    set A := K ∩ closedBall k₀ (n * s) with hA
    set W := thickening r A with hW
    have convexA : Convex ℝ A := convexK.inter (convex_closedBall k₀ _)
    have nonnegativeN : (0 : ℝ) ≤ n * s := mul_nonneg (Nat.cast_nonneg n) positiveS.le
    have hk₀A : k₀ ∈ A := ⟨hk₀, mem_closedBall_self nonnegativeN⟩
    have openW : IsOpen W := isOpen_thickening
    have insideW : W ⊆ Ω := (thickening_subset_of_subset r inter_subset_left).trans marginK
    have localFacts : ∀ w ∈ W, ContinuousAt ψ w ∧ ContDiffAt ℝ ∞ (fun z => X (ψ z)) w ∧
        ∀ v, |fderiv ℝ (fun z => X (ψ z) 2) w v| ≤ s₁ * ‖v‖ := by
      intro w hw
      obtain ⟨u, hu, hd, near⟩ := germ w hw
      have center : pr (ψ u) = u := liftψ u (self_subset_thickening (by linarith) A hu)
      have inBall : w ∈ ball (pr (ψ u)) r := by
        rw [center]
        exact hd
      obtain ⟨-, -, -, smoothσ, slopeσ, -, -⟩ := (hσ (ψ u) (goodA u hu)).2 w inBall
      have smoothψ : ContDiffAt ℝ ∞ (fun z => X (ψ z)) w :=
        smoothσ.congr_of_eventuallyEq (near.fun_comp X)
      refine ⟨continuousψ.continuousAt (openW.mem_nhds hw), smoothψ, ?_⟩
      intro v
      have equal : fderiv ℝ (fun z => X (ψ z) 2) w = fderiv ℝ (fun z => X (σ (ψ u) z) 2) w :=
        (near.fun_comp (fun y => X y 2)).fderiv_eq
      rw [equal]
      exact slopeσ v
    have graphFacts := section_height_minimal_graph regularX minimalX' openW
      (fun w hw => (localFacts w hw).1) (fun w hw => (localFacts w hw).2.1) liftψ
    let v : ℂ → ℝ := fun z => X (ψ z) 2
    have smoothV : ∀ w ∈ W, ContDiffAt ℝ ∞ v w := fun w hw => (graphFacts w hw).2.1
    have minimalV : ∀ w ∈ W, MinimalGraphEquation v w := fun w hw => (graphFacts w hw).2.2
    have slopeV : ∀ w ∈ W, ∀ d, |fderiv ℝ v w d| ≤ s₁ * ‖d‖ := fun w hw => (localFacts w hw).2.2
    have lipschitzV := lipschitz_of_slope_on_convex (convexA.thickening r)
      (fun w hw => (smoothV w hw).differentiableAt (by simp)) nonnegativeS₁ slopeV
    have continuousV : ContinuousOn v W := fun w hw => (smoothV w hw).continuousAt.continuousWithinAt
    have sheet : ∀ z ∈ W, ∃ a ∈ ball (0 : ℂ) 1, F a = wallGraphPoint v z := by
      intro z hz
      refine ⟨(ψ z : ℂ), barrierRegularLocus_inside Q (ψ z).2, ?_⟩
      exact (graphFacts z hz).1
    have betweenA : ∀ u ∈ A, u₁ u < v u ∧ v u < u₃ u := by
      intro u hu
      have center : pr (ψ u) = u := liftψ u (self_subset_thickening (by linarith) A hu)
      have between := (unfoldGood _ (goodA u hu)).1
      rw [center] at between
      exact between
    have valueK : v k₀ = X x₀ 2 := by
      change X (ψ k₀) 2 = X x₀ 2
      rw [ψ₀]
    have below : ∃ y, spatialGraphProjection 0 1 (Y y) = k₀ ∧ u₁ k₀ < Y y 2 ∧ Y y 2 < v k₀ := by
      rw [valueK]
      exact presentBelow
    have above : ∃ y, spatialGraphProjection 0 1 (Y y) = k₀ ∧ v k₀ < Y y 2 ∧ Y y 2 < u₃ k₀ := by
      rw [valueK]
      exact presentAbove
    have betweenV := sheet_between_walls_on_extension continuousY regularY minimalY properY
      (F := F) avoid continuous₁ continuous₃ nonnegativeδ lipschitz lower upper gap room convexA
      insideW nonnegativeS₁ continuousV lipschitzV sheet betweenA hk₀A below above positive₁
      margin small (by linarith) thin
    have r₃positive : 0 < r - 8 * r₁ - t - ρH := by linarith
    have cover := convex_ball_step_subset_thickening convexK hk₀ nonnegativeN r₃positive
      (by linarith : s < r - 8 * r₁ - t - ρH)
    have nextW : K ∩ closedBall k₀ (n * s + s) ⊆ W :=
      cover.trans (thickening_mono (by linarith) _)
    have betweenNext : ∀ u ∈ K ∩ closedBall k₀ (n * s + s), pr (ψ u) = u ∧
        u₁ u < X (ψ u) 2 ∧ X (ψ u) 2 < u₃ u := by
      intro u hu
      have inV : u ∈ thickening (r - 8 * r₁) A := thickening_mono (by linarith) _ (cover hu)
      exact ⟨liftψ u (nextW hu), betweenV u inV⟩
    have compactNext := swept (K ∩ closedBall k₀ (n * s + s)) ψ
      (convexK.inter (convex_closedBall k₀ _)) inter_subset_left
      ⟨hk₀, mem_closedBall_self (by linarith)⟩ (continuousψ.mono nextW) ψ₀ betweenNext
    intro u hu
    obtain ⟨u', hu', hd'⟩ := mem_thickening_iff.mp (cover hu)
    have uW := nextW hu
    have balls : ∀ y ∈ closedBall u t, ball y ρH ⊆ W := by
      intro y hy z hz
      apply mem_thickening_iff.mpr
      refine ⟨u', hu', ?_⟩
      have t₁ := dist_triangle z y u'
      have t₂ := dist_triangle y u u'
      have hy' : dist y u ≤ t := hy
      have hz' : dist z y < ρH := hz
      linarith
    have betweenBall : ∀ y ∈ closedBall u t, u₁ y ≤ v y ∧ v y ≤ u₃ y := by
      intro y hy
      have inV : y ∈ thickening (r - 8 * r₁) A := by
        apply mem_thickening_iff.mpr
        refine ⟨u', hu', ?_⟩
        have t₂ := dist_triangle y u u'
        have hy' : dist y u ≤ t := hy
        linarith
      exact ⟨(betweenV y inV).1.le, (betweenV y inV).2.le⟩
    have wallsBall : closedBall u t ⊆ Ω := by
      intro y hy
      apply insideW
      apply mem_thickening_iff.mpr
      refine ⟨u', hu', ?_⟩
      have t₂ := dist_triangle y u u'
      have hy' : dist y u ≤ t := hy
      linarith
    have slopeU := sheet_slope_from_walls positiveT positiveH smoothV minimalV slopeV
      (by linarith) balls betweenBall lipschitz wallsBall (gap u (insideW uW)) slope
    have near : ∀ᶠ w in 𝓝 u, spatialGraphProjection 0 1 (X (ψ w)) = w := by
      filter_upwards [openW.mem_nhds uW] with w hw
      exact liftψ w hw
    have tiltU := chart_tilt_of_horizontal_section regularX (localFacts u uW).1
      (localFacts u uW).2.1 near nonnegativeκ slopeU
    apply foldGood
    have between := betweenNext u hu
    rw [between.1]
    exact ⟨between.2, tiltU, compactNext u hu⟩
  obtain ⟨φ, continuousφ, hφ, φ₀⟩ := convex_exhaustion_lift convexK boundedK hk₀ (show pr x₀ = k₀ from start)
    positiveS step Good good₀ σ (fun x hx => (hσ x hx).1)
    (fun x hx z hz => ((hσ x hx).2 z hz).2.2.1.continuousWithinAt)
    (fun x hx z hz => ((hσ x hx).2 z hz).2.1)
    (fun x hx z hz => ((hσ x hx).2 z hz).2.2.2.2.2.2) upgrade
  refine ⟨φ, continuousφ, φ₀, ?_⟩
  intro u hu
  obtain ⟨projection, goodU⟩ := hφ u hu
  obtain ⟨between, tiltφ, -⟩ := unfoldGood _ goodU
  rw [projection] at between
  exact ⟨projection, between.1, between.2, tiltφ⟩

end Domain

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.f6_sheet_stays_between_walls
