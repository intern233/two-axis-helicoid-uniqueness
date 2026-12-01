import TwoAxisHelicoid.TubeSheetPresence

/-!
# One-sided R1′: recovering a sheet over a known sheet (review fix P3)

CM I Lemma II.3.8 recovers the next sheet of the stable disk over the previous one (l.
1565–1570). For an immersed F6 disk, CM's "nearest point above" step can pick the wrong piece of
`Γ`. The review therefore asks for a one-sided R1′.
* **S1** as in R1′.
* **S2**: R1 on the pair (known sheet `u₁`, new sheet `v`), with `Σ` as the spacer.
* **S3′**: in place of the upper wall, a Harnack ceiling `v − u₁ ≤ w₀`. With the virtual upper
  wall `u₁ + w₀`, the two-wall slope step `sheet_slope_from_walls` then applies unchanged.

`f6_sheet_recovery` takes the ceiling as an explicit hypothesis `ceiling`: a statement about
arbitrary smooth minimal graphs `v > u₁` over an open convex set, with no F6 or `Σ` data. This
is the Harnack-chain input of fix P9, assigned to the other workflow. It is true for positive
differences of minimal graphs of small slope when `A₀` is at distance `≥ m` from the edge,
with `w₀ = C(diam/m)·w_init`.

The conclusion is a continuous lift over `K` through the initial lift, with
`u₁ < v ≤ u₁ + w₀` and tilt `≤ κ`. R1's presence for the pair `(u₁, v)` is exported at every
point at distance `≥ r₁` from the edge of `K`, which is what the next recovery step consumes.
The `|A| ≤ ε/r` bound (Schauder, fix P5) is not part of this file.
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

local instance tubeSheetRecoveryLocallyCompact (N : TopologicalSpace.Opens ℂ) :
    LocallyCompactSpace N :=
  N.isOpen.locallyCompactSpace
local instance tubeSheetRecoverySigmaCompact (N : TopologicalSpace.Opens ℂ) :
    SigmaCompactSpace N := by
  infer_instance

/-- The midpoint between a graph and a sheet over `x` is close to the graph point. -/
theorem wallMidpoint_sub_graph_norm (u₁ v : ℂ → ℝ) (x : ℂ) :
    ‖coordinateToEuclidean (wallMidpoint u₁ v x - wallGraphPoint u₁ x)‖ ≤ |v x - u₁ x| / 2 := by
  have bound := physical_norm_le_radius_add_height (wallMidpoint u₁ v x - wallGraphPoint u₁ x)
  have radius : catenoidSpatialRadius (wallMidpoint u₁ v x - wallGraphPoint u₁ x) = 0 := by
    change ‖spatialGraphProjection 0 1 (wallMidpoint u₁ v x - wallGraphPoint u₁ x)‖ = 0
    have graph : spatialGraphProjection 0 1 (wallGraphPoint u₁ x) = x := by
      change Complex.mk x.re x.im = x
      exact Complex.eta x
    rw [map_sub, spatialGraphProjection_wallMidpoint, graph, sub_self, norm_zero]
  have height : (wallMidpoint u₁ v x - wallGraphPoint u₁ x) 2 = (v x - u₁ x) / 2 := by
    rw [Pi.sub_apply, wallMidpoint_height]
    change (u₁ x + v x) / 2 - u₁ x = (v x - u₁ x) / 2
    ring
  rw [radius, height, abs_div, abs_two] at bound
  linarith

section Domain

variable {δ : EuclideanSpace ℝ (Fin 3) → ℝ}
  (hδ : ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ,ℝ) ∞ δ)
  (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) (hU : ∀ x,x∈U ↔ 0<δ x)

/-- **One-sided R1′ (`f6_sheet_recovery`).** -/
theorem f6_sheet_recovery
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
    {Ω : Set ℂ} {u₁ : ℂ → ℝ} (continuous₁ : ContinuousOn u₁ Ω) {δw : ℝ}
    (nonnegativeδ : 0 ≤ δw)
    (lipschitz₁ : ∀ x ρ, closedBall x ρ ⊆ Ω → ∀ z ∈ closedBall x ρ,
      |u₁ z - u₁ x| ≤ δw * ‖z - x‖)
    (lower : ∀ z ∈ Ω, ∃ a ∈ ball (0 : ℂ) 1,
      surfaceCartesianEquiv (Q a : EuclideanSpace ℝ (Fin 3)) = wallGraphPoint u₁ z)
    {r₁ : ℝ}
    (room : ∀ z ∈ Ω, ∀ P, ‖coordinateToEuclidean (P - wallGraphPoint u₁ z)‖ ≤ 9 * r₁ → P ∈ O)
    {K : Set ℂ} (convexK : Convex ℝ K) (boundedK : Bornology.IsBounded K)
    {R ρ κ s t ρH m w₀ winit : ℝ} (positiveR : 0 < R) (positiveρ : 0 < ρ)
    (insideρ : ρ ≤ 1 / 4096) (nonnegativeκ : 0 ≤ κ)
    (smallS1 : 2 * (κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ))) ≤ 1 / 1600)
    (marginK : thickening (R / universalStableCurvatureConstant * (ρ / 16)) K ⊆ Ω)
    (positiveS : 0 < s) (positiveT : 0 < t) (positiveH : 0 < ρH) (positive₁ : 0 < r₁)
    (positiveM : 0 < m)
    (fit : s + t + ρH + m < R / universalStableCurvatureConstant * (ρ / 16) - 8 * r₁)
    (small : δw ≤ 1 / 1600)
    (thin : w₀ + (2 * (κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ))) + δw) *
      (R / universalStableCurvatureConstant * (ρ / 16)) ≤ r₁ / 100)
    (slope : w₀ / t + 2 * δw + 7 * (3072 / ρH) * t ≤ κ)
    {k₀ : ℂ} (hk₀ : k₀ ∈ K) {ρ₀ : ℝ} (nonnegativeρ₀ : 0 ≤ ρ₀) (φ₀ : ℂ → barrierRegularLocus Q)
    (continuous₀ : ContinuousOn φ₀ (K ∩ closedBall k₀ ρ₀))
    (initial : ∀ u ∈ K ∩ closedBall k₀ ρ₀,
      spatialGraphProjection 0 1 (regularLocusCartesian Q (φ₀ u)) = u ∧
      (u₁ u < regularLocusCartesian Q (φ₀ u) 2 ∧
        regularLocusCartesian Q (φ₀ u) 2 - u₁ u ≤ winit) ∧
      ChartTilt (regularLocusCartesian Q) verticalUnit κ (φ₀ u))
    (initialBelow : winit ≤ w₀)
    (present : ∃ y, Y y ∈ trappedRegion (K ∩ closedBall k₀ ρ₀) u₁
      (fun z => regularLocusCartesian Q (φ₀ z) 2))
    (swept : ∀ (S : Set ℂ) (φ : ℂ → barrierRegularLocus Q), Convex ℝ S → S ⊆ K →
      K ∩ closedBall k₀ ρ₀ ⊆ S → ContinuousOn φ S → EqOn φ φ₀ (K ∩ closedBall k₀ ρ₀) →
      (∀ u ∈ S, spatialGraphProjection 0 1 (regularLocusCartesian Q (φ u)) = u ∧
        u₁ u < regularLocusCartesian Q (φ u) 2 ∧ regularLocusCartesian Q (φ u) 2 - u₁ u ≤ w₀) →
      ∀ u ∈ S, IsCompact {x | riemannianEDistOf (barrierRegularMetric hQ) (φ u) x ≤
        ENNReal.ofReal (2 * R)})
    (ceiling : ∀ (V : Set ℂ) (v : ℂ → ℝ), Convex ℝ V → IsOpen V →
      thickening m (K ∩ closedBall k₀ ρ₀) ⊆ V →
      V ⊆ thickening (R / universalStableCurvatureConstant * (ρ / 16)) K →
      (∀ w ∈ V, ContDiffAt ℝ ∞ v w ∧ MinimalGraphEquation v w ∧
        ∀ d, |fderiv ℝ v w d| ≤
          2 * (κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ))) * ‖d‖) →
      (∀ w ∈ V, u₁ w < v w) → (∀ w ∈ K ∩ closedBall k₀ ρ₀, v w - u₁ w ≤ winit) →
      ∀ w, closedBall w m ⊆ V → v w - u₁ w ≤ w₀) :
    ∃ φ : ℂ → barrierRegularLocus Q, ContinuousOn φ K ∧ EqOn φ φ₀ (K ∩ closedBall k₀ ρ₀) ∧
      (∀ u ∈ K, spatialGraphProjection 0 1 (regularLocusCartesian Q (φ u)) = u ∧
        u₁ u < regularLocusCartesian Q (φ u) 2 ∧ regularLocusCartesian Q (φ u) 2 - u₁ u ≤ w₀ ∧
        ChartTilt (regularLocusCartesian Q) verticalUnit κ (φ u)) ∧
      ∀ x, closedBall x r₁ ⊆ K →
        TrappedPresence Y K u₁ (fun z => regularLocusCartesian Q (φ z) 2) x r₁ := by
  let N := barrierRegularLocus Q
  let g := barrierRegularMetric hQ
  let X : N → Fin 3 → ℝ := regularLocusCartesian Q
  let F : ℂ → Fin 3 → ℝ := fun a => surfaceCartesianEquiv (Q a : EuclideanSpace ℝ (Fin 3))
  let pr : N → ℂ := fun y => spatialGraphProjection 0 1 (X y)
  set r := R / universalStableCurvatureConstant * (ρ / 16) with hr
  set s₁ := 2 * (κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ))) with hs₁
  set A₀ := K ∩ closedBall k₀ ρ₀ with hA₀
  have nonnegativeS₁ : 0 ≤ s₁ := by positivity
  have tiltS1 : κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ)) ≤ 1 / 2 := by
    linarith
  have transverse : s₁ < 1 := by linarith
  have margin : 8 * r₁ < r := by linarith
  have step : s < r := by linarith
  have positiveR' : 0 < r := by linarith
  obtain ⟨_, _, regX, minimalX, _, _⟩ :=
    canonical_domain_regular_stable_immersion hδ U hU flat hq hQ core harmonic N
      (barrierRegularLocus_inside Q) (barrierRegularLocus_regular Q)
  have regularX : ∀ x : N, RegularImmersionChart X (chartAt ℂ x) := regX
  have minimalX' : ∀ x : N,
      coordinateMeanCurvature (X ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x) = 0 := minimalX
  let Good : N → Prop := fun x =>
    (u₁ (pr x) < X x 2 ∧ X x 2 - u₁ (pr x) ≤ w₀) ∧ ChartTilt X verticalUnit κ x ∧
      IsCompact {y | riemannianEDistOf g x y ≤ ENNReal.ofReal (2 * R)}
  have unfoldGood : ∀ x, Good x → (u₁ (pr x) < X x 2 ∧ X x 2 - u₁ (pr x) ≤ w₀) ∧
      ChartTilt X verticalUnit κ x ∧
      IsCompact {y | riemannianEDistOf g x y ≤ ENNReal.ofReal (2 * R)} := fun _ hx => hx
  have foldGood : ∀ x, ((u₁ (pr x) < X x 2 ∧ X x 2 - u₁ (pr x) ≤ w₀) ∧
      ChartTilt X verticalUnit κ x ∧
      IsCompact {y | riemannianEDistOf g x y ≤ ENNReal.ofReal (2 * R)}) → Good x :=
    fun _ hx => hx
  have convexA₀ : Convex ℝ A₀ := convexK.inter (convex_closedBall k₀ _)
  have initialGood : ∀ u ∈ A₀, pr (φ₀ u) = u ∧ Good (φ₀ u) := by
    have compact := swept A₀ φ₀ convexA₀ inter_subset_left subset_rfl continuous₀
      (fun _ _ => rfl) (fun u hu => ⟨(initial u hu).1, (initial u hu).2.1.1,
        (initial u hu).2.1.2.trans initialBelow⟩)
    intro u hu
    obtain ⟨projection, ⟨above, close⟩, tiltU⟩ := initial u hu
    refine ⟨projection, foldGood _ ?_⟩
    have position : pr (φ₀ u) = u := projection
    rw [position]
    exact ⟨⟨above, close.trans initialBelow⟩, tiltU, compact u hu⟩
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
  have extend : ∀ (A : Set ℂ) (ψ : ℂ → N), Convex ℝ A →
      ContinuousOn ψ (thickening r A) → (∀ w ∈ thickening r A, pr (ψ w) = w) →
      (∀ u ∈ A, Good (ψ u)) →
      (∀ w ∈ thickening r A, ∃ u ∈ A, dist w u < r ∧ ψ =ᶠ[𝓝 w] σ (ψ u)) →
      (∀ w ∈ thickening r A, ContDiffAt ℝ ∞ (fun z => X (ψ z) 2) w ∧
        MinimalGraphEquation (fun z => X (ψ z) 2) w ∧
        ∀ d, |fderiv ℝ (fun z => X (ψ z) 2) w d| ≤ s₁ * ‖d‖) ∧
      ContinuousOn (fun z => X (ψ z) 2) (thickening r A) ∧
      (∀ x ∈ thickening r A, ∀ z ∈ thickening r A,
        |X (ψ z) 2 - X (ψ x) 2| ≤ s₁ * ‖z - x‖) ∧
      (∀ z ∈ thickening r A, ∃ a ∈ ball (0 : ℂ) 1, F a = wallGraphPoint (fun z => X (ψ z) 2) z) ∧
      (∀ w ∈ thickening r A, ContinuousAt ψ w ∧ ContDiffAt ℝ ∞ (fun z => X (ψ z)) w) := by
    intro A ψ convexA continuousψ liftψ goodA germ
    have localFacts : ∀ w ∈ thickening r A, ContinuousAt ψ w ∧
        ContDiffAt ℝ ∞ (fun z => X (ψ z)) w ∧
        ∀ v, |fderiv ℝ (fun z => X (ψ z) 2) w v| ≤ s₁ * ‖v‖ := by
      intro w hw
      obtain ⟨u, hu, hd, near⟩ := germ w hw
      have center : pr (ψ u) = u := liftψ u (self_subset_thickening positiveR' A hu)
      have inBall : w ∈ ball (pr (ψ u)) r := by
        rw [center]
        exact hd
      obtain ⟨-, -, -, smoothσ, slopeσ, -, -⟩ := (hσ (ψ u) (goodA u hu)).2 w inBall
      have smoothψ : ContDiffAt ℝ ∞ (fun z => X (ψ z)) w :=
        smoothσ.congr_of_eventuallyEq (near.fun_comp X)
      refine ⟨continuousψ.continuousAt (isOpen_thickening.mem_nhds hw), smoothψ, ?_⟩
      intro v
      have equal : fderiv ℝ (fun z => X (ψ z) 2) w = fderiv ℝ (fun z => X (σ (ψ u) z) 2) w :=
        (near.fun_comp (fun y => X y 2)).fderiv_eq
      rw [equal]
      exact slopeσ v
    obtain ⟨facts, continuousV, lipschitzV, sheet⟩ :=
      regular_extension_facts regularX minimalX' convexA nonnegativeS₁ localFacts liftψ
    exact ⟨facts, continuousV, lipschitzV, sheet, fun w hw => ⟨(localFacts w hw).1,
      (localFacts w hw).2.1⟩⟩
  have presenceTransfer : ∀ (A : Set ℂ) (ψ : ℂ → N), A₀ ⊆ A → EqOn ψ φ₀ A₀ →
      ∃ y, Y y ∈ trappedRegion A u₁ (fun z => X (ψ z) 2) := by
    intro A ψ sub agree
    obtain ⟨y₁, in₁, low₁, high₁⟩ := present
    refine ⟨y₁, sub in₁, low₁, ?_⟩
    change Y y₁ 2 < X (ψ (spatialGraphProjection 0 1 (Y y₁))) 2
    rw [agree in₁]
    exact high₁
  -- R1 for the lower pair on an extension, given goodness on `A`.
  have lowerPair : ∀ (A : Set ℂ) (ψ : ℂ → N), Convex ℝ A → A₀ ⊆ A →
      thickening r A ⊆ Ω → EqOn ψ φ₀ A₀ →
      (∀ u ∈ A, u₁ u < X (ψ u) 2 ∧ X (ψ u) 2 - u₁ u ≤ w₀) →
      ContinuousOn (fun z => X (ψ z) 2) (thickening r A) →
      (∀ x ∈ thickening r A, ∀ z ∈ thickening r A,
        |X (ψ z) 2 - X (ψ x) 2| ≤ s₁ * ‖z - x‖) →
      (∀ z ∈ thickening r A, ∃ a ∈ ball (0 : ℂ) 1,
        F a = wallGraphPoint (fun z => X (ψ z) 2) z) →
      ∀ x ∈ thickening (r - 8 * r₁) A, u₁ x < X (ψ x) 2 ∧
        TrappedPresence Y (thickening r A) u₁ (fun z => X (ψ z) 2) x r₁ := by
    intro A ψ convexA A₀A insideW ψ₀ betweenA continuousV lipschitzV sheet
    set δ' := max δw s₁ with hδ'
    have small' : δ' ≤ 1 / 1600 := max_le small (by linarith)
    have δle : δw ≤ δ' := le_max_left _ _
    have sle : s₁ ≤ δ' := le_max_right _ _
    have lipPair : ∀ x ρ', closedBall x ρ' ⊆ thickening r A → ∀ z ∈ closedBall x ρ',
        |u₁ z - u₁ x| ≤ δ' * ‖z - x‖ ∧ |X (ψ z) 2 - X (ψ x) 2| ≤ δ' * ‖z - x‖ := by
      intro x ρ' hball z hz
      have hxρ : x ∈ closedBall x ρ' := mem_closedBall_self (le_trans dist_nonneg hz)
      have wall := lipschitz₁ x ρ' (hball.trans insideW) z hz
      have sheetBound := lipschitzV x (hball hxρ) z (hball hz)
      have norm := norm_nonneg (z - x)
      exact ⟨wall.trans (mul_le_mul_of_nonneg_right δle norm),
        sheetBound.trans (mul_le_mul_of_nonneg_right sle norm)⟩
    have thinV : ∀ x ∈ thickening (r - 8 * r₁) A, |X (ψ x) 2 - u₁ x| ≤ r₁ / 100 := by
      intro x hx
      obtain ⟨u, hu, hd⟩ := mem_thickening_iff.mp hx
      have near : ‖x - u‖ < r := by
        rw [← dist_eq_norm]
        linarith
      have uW : u ∈ thickening r A := self_subset_thickening positiveR' A hu
      have xW : x ∈ thickening r A := mem_thickening_iff.mpr ⟨u, hu, by linarith⟩
      have ballΩ : closedBall u ‖x - u‖ ⊆ Ω := by
        intro y hy
        apply insideW
        apply mem_thickening_iff.mpr
        refine ⟨u, hu, ?_⟩
        have close : dist y u ≤ ‖x - u‖ := hy
        linarith
      have xmem : x ∈ closedBall u ‖x - u‖ := by
        rw [mem_closedBall, dist_eq_norm]
      have l₁ := lipschitz₁ u ‖x - u‖ ballΩ x xmem
      have sheetBound := lipschitzV u uW x xW
      obtain ⟨b₁, b₂⟩ := betweenA u hu
      have growth : (s₁ + δw) * ‖x - u‖ ≤ (s₁ + δw) * r :=
        mul_le_mul_of_nonneg_left near.le (by linarith)
      rw [abs_le] at l₁ sheetBound
      rw [abs_le]
      constructor <;> nlinarith
    have roomV : ∀ x ∈ thickening (r - 8 * r₁) A, ∀ P,
        ‖coordinateToEuclidean (P - wallMidpoint u₁ (fun z => X (ψ z) 2) x)‖ ≤ 8 * r₁ →
        P ∈ O := by
      intro x hx P hP
      have xΩ : x ∈ Ω := insideW (thickening_mono (by linarith) A hx)
      apply room x xΩ
      have split : P - wallGraphPoint u₁ x =
          (P - wallMidpoint u₁ (fun z => X (ψ z) 2) x) +
            (wallMidpoint u₁ (fun z => X (ψ z) 2) x - wallGraphPoint u₁ x) := by abel
      rw [split, map_add]
      have offset := wallMidpoint_sub_graph_norm u₁ (fun z => X (ψ z) 2) x
      have thin' := thinV x hx
      calc ‖coordinateToEuclidean (P - wallMidpoint u₁ (fun z => X (ψ z) 2) x) +
            coordinateToEuclidean (wallMidpoint u₁ (fun z => X (ψ z) 2) x - wallGraphPoint u₁ x)‖
          ≤ ‖coordinateToEuclidean (P - wallMidpoint u₁ (fun z => X (ψ z) 2) x)‖ +
            ‖coordinateToEuclidean
              (wallMidpoint u₁ (fun z => X (ψ z) 2) x - wallGraphPoint u₁ x)‖ :=
            norm_add_le _ _
        _ ≤ 8 * r₁ + |X (ψ x) 2 - u₁ x| / 2 := add_le_add hP offset
        _ ≤ 9 * r₁ := by linarith
    exact trapped_pair_on_extension continuousY regularY minimalY properY (F := F) avoid convexA
      positive₁ margin small' (continuous₁.mono insideW) continuousV lipPair
      (fun z hz => lower z (insideW hz)) sheet thinV roomV (fun u hu => (betweenA u hu).1)
      (presenceTransfer A ψ A₀A ψ₀)
  have upgrade : ∀ n : ℕ, ∀ ψ : ℂ → N,
      ContinuousOn ψ (thickening r (K ∩ closedBall k₀ (ρ₀ + n * s))) →
      (∀ w ∈ thickening r (K ∩ closedBall k₀ (ρ₀ + n * s)), pr (ψ w) = w) →
      (∀ u ∈ K ∩ closedBall k₀ (ρ₀ + n * s), Good (ψ u)) → EqOn ψ φ₀ A₀ →
      (∀ w ∈ thickening r (K ∩ closedBall k₀ (ρ₀ + n * s)),
        ∃ u ∈ K ∩ closedBall k₀ (ρ₀ + n * s), dist w u < r ∧ ψ =ᶠ[𝓝 w] σ (ψ u)) →
      ∀ u ∈ K ∩ closedBall k₀ (ρ₀ + n * s + s), Good (ψ u) := by
    intro n ψ continuousψ liftψ goodA ψ₀ germ
    set A := K ∩ closedBall k₀ (ρ₀ + n * s) with hA
    set W := thickening r A with hW
    have convexA : Convex ℝ A := convexK.inter (convex_closedBall k₀ _)
    have nonnegativeN : (0 : ℝ) ≤ ρ₀ + n * s :=
      add_nonneg nonnegativeρ₀ (mul_nonneg (Nat.cast_nonneg n) positiveS.le)
    have A₀A : A₀ ⊆ A := inter_subset_inter_right _ (closedBall_subset_closedBall
      (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) positiveS.le]))
    have openW : IsOpen W := isOpen_thickening
    have insideW : W ⊆ Ω := (thickening_subset_of_subset r inter_subset_left).trans marginK
    obtain ⟨facts, continuousV, lipschitzV, sheet, localψ⟩ :=
      extend A ψ convexA continuousψ liftψ goodA germ
    have betweenA : ∀ u ∈ A, u₁ u < X (ψ u) 2 ∧ X (ψ u) 2 - u₁ u ≤ w₀ := by
      intro u hu
      have center : pr (ψ u) = u := liftψ u (self_subset_thickening positiveR' A hu)
      have between := (unfoldGood _ (goodA u hu)).1
      rw [center] at between
      exact between
    have orderedV := lowerPair A ψ convexA A₀A insideW ψ₀ betweenA continuousV lipschitzV sheet
    set V := thickening (r - 8 * r₁) A with hV
    have convexV : Convex ℝ V := convexA.thickening _
    have openV : IsOpen V := isOpen_thickening
    have ceilingV : ∀ w, closedBall w m ⊆ V → X (ψ w) 2 - u₁ w ≤ w₀ := by
      apply ceiling V (fun z => X (ψ z) 2) convexV openV
      · exact (thickening_subset_of_subset m A₀A).trans (thickening_mono (by linarith) A)
      · exact (thickening_mono (by linarith) A).trans (thickening_subset_of_subset r
          inter_subset_left)
      · intro w hw
        exact facts w (thickening_mono (by linarith) A hw)
      · intro w hw
        exact (orderedV w hw).1
      · intro w hw
        have value : X (ψ w) 2 = X (φ₀ w) 2 := by rw [ψ₀ hw]
        show X (ψ w) 2 - u₁ w ≤ winit
        rw [value]
        exact (initial w hw).2.1.2
    have r₃positive : 0 < r - 8 * r₁ - t - ρH - m := by linarith
    have cover := convex_ball_step_subset_thickening convexK hk₀ nonnegativeN r₃positive
      (by linarith : s < r - 8 * r₁ - t - ρH - m)
    have nextW : K ∩ closedBall k₀ (ρ₀ + n * s + s) ⊆ W :=
      cover.trans (thickening_mono (by linarith) _)
    have deep : ∀ y u', dist y u' < r - 8 * r₁ - m → u' ∈ A → closedBall y m ⊆ V := by
      intro y u' hy hu' z hz
      apply mem_thickening_iff.mpr
      refine ⟨u', hu', ?_⟩
      have triangle := dist_triangle z y u'
      have hz' : dist z y ≤ m := hz
      linarith
    have betweenNext : ∀ u ∈ K ∩ closedBall k₀ (ρ₀ + n * s + s), pr (ψ u) = u ∧
        u₁ u < X (ψ u) 2 ∧ X (ψ u) 2 - u₁ u ≤ w₀ := by
      intro u hu
      obtain ⟨u', hu', hd'⟩ := mem_thickening_iff.mp (cover hu)
      have inV : u ∈ V := thickening_mono (by linarith) _ (cover hu)
      exact ⟨liftψ u (nextW hu), (orderedV u inV).1,
        ceilingV u (deep u u' (by linarith) hu')⟩
    have A₀next : A₀ ⊆ K ∩ closedBall k₀ (ρ₀ + n * s + s) :=
      A₀A.trans (inter_subset_inter_right _ (closedBall_subset_closedBall (by linarith)))
    have compactNext := swept (K ∩ closedBall k₀ (ρ₀ + n * s + s)) ψ
      (convexK.inter (convex_closedBall k₀ _)) inter_subset_left A₀next
      (continuousψ.mono nextW) ψ₀ betweenNext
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
    have betweenBall : ∀ y ∈ closedBall u t,
        u₁ y ≤ X (ψ y) 2 ∧ X (ψ y) 2 ≤ u₁ y + w₀ := by
      intro y hy
      have t₂ := dist_triangle y u u'
      have hy' : dist y u ≤ t := hy
      have inV : y ∈ V := by
        apply mem_thickening_iff.mpr
        exact ⟨u', hu', by linarith⟩
      have upperBound := ceilingV y (deep y u' (by linarith) hu')
      exact ⟨(orderedV y inV).1.le, by linarith⟩
    have wallsBall : closedBall u t ⊆ Ω := by
      intro y hy
      apply insideW
      apply mem_thickening_iff.mpr
      refine ⟨u', hu', ?_⟩
      have t₂ := dist_triangle y u u'
      have hy' : dist y u ≤ t := hy
      linarith
    have lipschitzBoth : ∀ x ρ', closedBall x ρ' ⊆ Ω → ∀ z ∈ closedBall x ρ',
        |u₁ z - u₁ x| ≤ δw * ‖z - x‖ ∧
          |(fun y => u₁ y + w₀) z - (fun y => u₁ y + w₀) x| ≤ δw * ‖z - x‖ := by
      intro x ρ' hb z hz
      have wall := lipschitz₁ x ρ' hb z hz
      refine ⟨wall, ?_⟩
      have same : (fun y => u₁ y + w₀) z - (fun y => u₁ y + w₀) x = u₁ z - u₁ x := by
        show u₁ z + w₀ - (u₁ x + w₀) = u₁ z - u₁ x
        ring
      rw [same]
      exact wall
    have slopeU := sheet_slope_from_walls (u₃ := fun y => u₁ y + w₀) positiveT positiveH
      (fun w hw => (facts w hw).1) (fun w hw => (facts w hw).2.1) (fun w hw => (facts w hw).2.2)
      (by linarith) balls betweenBall lipschitzBoth wallsBall (by simp) slope
    have near : ∀ᶠ w in 𝓝 u, spatialGraphProjection 0 1 (X (ψ w)) = w := by
      filter_upwards [openW.mem_nhds uW] with w hw
      exact liftψ w hw
    have tiltU := chart_tilt_of_horizontal_section regularX (localψ u uW).1
      (localψ u uW).2 near nonnegativeκ slopeU
    apply foldGood
    have between := betweenNext u hu
    rw [between.1]
    exact ⟨⟨between.2.1, between.2.2⟩, tiltU, compactNext u hu⟩
  obtain ⟨φ, continuousφ, hφ, φ₀eq⟩ := convex_exhaustion_lift_from (pr := pr) convexK boundedK
    hk₀ nonnegativeρ₀ positiveS step Good continuous₀ initialGood σ (fun x hx => (hσ x hx).1)
    (fun x hx z hz => ((hσ x hx).2 z hz).2.2.1.continuousWithinAt)
    (fun x hx z hz => ((hσ x hx).2 z hz).2.1)
    (fun x hx z hz => ((hσ x hx).2 z hz).2.2.2.2.2.2) upgrade
  obtain ⟨ψ, localψ, agree, continuousψ, liftψ⟩ := convex_lift_extension convexK continuousφ
    (fun u hu => (hφ u hu).1) positiveR' (fun u => σ (φ u))
    (fun u hu => by
      have center := (hσ (φ u) (hφ u hu).2).1
      rwa [(hφ u hu).1] at center)
    (fun u hu z hz => by
      have position := (hφ u hu).1
      have inBall : z ∈ ball (pr (φ u)) r := by rwa [position]
      exact ((hσ (φ u) (hφ u hu).2).2 z inBall).2.2.1.continuousWithinAt)
    (fun u hu w hw => ((hσ (φ u) (hφ u hu).2).2 w (by rwa [(hφ u hu).1])).2.1)
    (fun u hu w hw => ((hσ (φ u) (hφ u hu).2).2 w (by rwa [(hφ u hu).1])).2.2.2.2.2.2)
  have goodK : ∀ u ∈ K, Good (ψ u) := fun u hu => by
    rw [agree u hu]
    exact (hφ u hu).2
  have germK : ∀ w ∈ thickening r K, ∃ u ∈ K, dist w u < r ∧ ψ =ᶠ[𝓝 w] σ (ψ u) := by
    intro w hw
    obtain ⟨u, hu, hd⟩ := mem_thickening_iff.mp hw
    refine ⟨u, hu, hd, ?_⟩
    rw [agree u hu]
    filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr hd)] with w' hw'
    exact localψ u hu w' hw'
  obtain ⟨-, continuousVK, lipschitzVK, sheetK, -⟩ :=
    extend K ψ convexK continuousψ liftψ goodK germK
  have betweenK : ∀ u ∈ K, u₁ u < X (ψ u) 2 ∧ X (ψ u) 2 - u₁ u ≤ w₀ := by
    intro u hu
    have center : pr (ψ u) = u := liftψ u (self_subset_thickening positiveR' K hu)
    have between := (unfoldGood _ (goodK u hu)).1
    rw [center] at between
    exact between
  have ψφ₀ : EqOn ψ φ₀ A₀ := fun u hu => (agree u (inter_subset_left hu)).trans (φ₀eq hu)
  have exported := lowerPair K ψ convexK inter_subset_left marginK ψφ₀ betweenK continuousVK
    lipschitzVK sheetK
  have midpointCongr : ∀ (f h : ℂ → ℝ) (x : ℂ), f x = h x →
      wallMidpoint u₁ f x = wallMidpoint u₁ h x := by
    intro f h x hfx
    unfold wallMidpoint
    rw [hfx]
  refine ⟨φ, continuousφ, φ₀eq, ?_, ?_⟩
  · intro u hu
    obtain ⟨projection, goodU⟩ := hφ u hu
    obtain ⟨between, tiltφ, -⟩ := unfoldGood _ goodU
    rw [projection] at between
    exact ⟨projection, between.1, between.2, tiltφ⟩
  · intro x hx
    have xK : x ∈ K := hx (mem_closedBall_self positive₁.le)
    have xV : x ∈ thickening (r - 8 * r₁) K := self_subset_thickening (by linarith) K xK
    obtain ⟨-, y₁, ⟨-, low₁, high₁⟩, close₁⟩ := exported x xV
    have pK : spatialGraphProjection 0 1 (Y y₁) ∈ K := by
      apply hx
      rw [mem_closedBall, dist_eq_norm]
      have bound := horizontal_complex_projection_norm_le
        (Y y₁ - wallMidpoint u₁ (fun z => X (ψ z) 2) x)
      rw [spatialGraphProjection_sub_wallMidpoint] at bound
      linarith
    have value : X (ψ x) 2 = X (φ x) 2 := by rw [agree x xK]
    refine ⟨y₁, ⟨pK, low₁, ?_⟩, ?_⟩
    · change Y y₁ 2 < X (φ (spatialGraphProjection 0 1 (Y y₁))) 2
      rw [← agree _ pK]
      exact high₁
    · rw [← midpointCongr (fun z => X (ψ z) 2) (fun z => X (φ z) 2) x value]
      exact close₁

end Domain

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.wallMidpoint_sub_graph_norm
#print axioms TwoAxisHelicoid.f6_sheet_recovery
