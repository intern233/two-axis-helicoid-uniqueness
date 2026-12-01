import TwoAxisHelicoid.TubeTIFalseBranchBridge
import TwoAxisHelicoid.TubeInteriorAvoidancePlanar

/-!
# Closing `FalseBranchExclusion` and `NoFullyFalseBranch` for core-boundary F6 push-off disks

Assembles interior avoidance (including the planar alternative from
`TwoAxisHelicoid.TubeTIFalseBranchPlanar`) with the twin-degree bridge (`TwoAxisHelicoid.TubeTIFalseBranchBridge`)
and `IsTubeRegionBarrier.morrey_regular_locus_eq_ball` (`TwoAxisHelicoid.TubeTIMorreyImmersed`):

* `tube_ti_false_branch_core_boundary_avoid`: every core-confined harmonic Morrey disk of the
  core-boundary barrier `tubeBarrier Ω S x₀ R (3 * ℓ)` spanning a smooth embedded loop on
  `{d = 3 * ℓ}` satisfies unconditional interior avoidance (combining the non-planar contact
  dichotomy with planar open-mapping avoidance).
* `tube_ti_false_branch_core_boundary_exclusion`: discharges `IsTubeRegionBarrier.FalseBranchExclusion`
  for every such core-boundary barrier and loop.
* `tube_pushoff_stable_disk_no_false_branch`: upgrades `tube_interior_avoid_pushoff_stable_disk_planar`
  by discharging the planar alternative into unconditional interior avoidance,
  `h.FalseBranchExclusion γU`, and `NoFullyFalseBranch (surfaceCartesianEquiv ∘ fun w => (Q w : 𝔼))`.
* `tube_pushoff_stable_disk_immersed_of_osserman` and `tube_pushoff_stable_disk_immersed_of_noTame`:
  conclude `(barrierRegularLocus Q : Set ℂ) = ball (0:ℂ) 1`, leaving only `OssermanGlue` /
  `NoTameOssermanArc`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Manifold Bundle MeasureTheory Topology InnerProductSpace Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### Unconditional interior avoidance and `FalseBranchExclusion` on a core-boundary barrier -/

/-- Every core-confined harmonic Morrey disk of the core-boundary barrier
`tubeBarrier Ω S x₀ R (3 * ℓ)` spanning a smooth embedded loop at distance `3 * ℓ` from `S`
satisfies interior avoidance, whether or not the disk is planar. -/
theorem tube_ti_false_branch_core_boundary_avoid {S Ω : Set 𝔼} {x₀ : 𝔼} {R ℓ r₁ r₂ : ℝ}
    (h : IsTubeRegionBarrier S Ω x₀ R (6 * ℓ) (tubeBarrier Ω S x₀ R (3 * ℓ)))
    (hℓ : 0 < ℓ) (hr₁ : 3 * ℓ < r₁) (hr₂ : 3 * ℓ < r₂)
    (distReg : ∀ x ∈ closedBall x₀ R, 0 < infDist x S → infDist x S < r₁ →
      TubeDistanceRegularAt S x)
    (distRigid : ∀ x ∈ closedBall x₀ R, 0 < infDist x S → infDist x S < r₂ →
      tube_interior_avoid_rigid_at S x)
    {γU : freeLoop h.positive} (hγ : IsSmoothEmbeddedLoop (E := 𝔼) γU)
    (loopDist : ∀ θ, infDist (γU θ : 𝔼) S = 3 * ℓ)
    {q : C(closedDisk, h.positive)} {Q : ℂ → h.positive}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth
      h.positive h.mem_positive) γU q)
    (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    (coreQ : ∀ z ∈ closedBall (0:ℂ) 1, tubeBarrier Ω S x₀ R (3 * ℓ) (Q z) = 1)
    (harmonicQ : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z) :
    ∀ z ∈ ball (0:ℂ) 1, ∀ θ : loopCircle, (Q z : 𝔼) ≠ (γU θ : 𝔼) := by
  have L3 : 0 < 3 * ℓ := by linarith
  have hQ0 := hQ
  obtain ⟨_, N, _, inN, smoothQ⟩ := hQ0
  have smoothVal : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,𝔼) ∞ (fun w => (Q w : 𝔼)) N :=
    contMDiff_subtype_val.comp_contMDiffOn smoothQ
  have continuousX : ContinuousOn (fun w => (Q w : 𝔼)) (closedBall (0:ℂ) 1) :=
    (contMDiffOn_iff_contDiffOn.mp smoothVal).continuousOn.mono inN
  have smoothX : ∀ z ∈ ball (0:ℂ) 1, ContDiffAt ℝ 2 (fun w => (Q w : 𝔼)) z := fun z hz =>
    (harmonicQ z hz).1
  have conformalX : ∀ z ∈ ball (0:ℂ) 1,
      ⟪fderiv ℝ (fun w => (Q w : 𝔼)) z 1, fderiv ℝ (fun w => (Q w : 𝔼)) z I⟫ = 0 ∧
        ‖fderiv ℝ (fun w => (Q w : 𝔼)) z 1‖ = ‖fderiv ℝ (fun w => (Q w : 𝔼)) z I‖ := fun z hz =>
    (canonical_domain_morrey_bridge h.smooth h.positive h.mem_positive hq hQ hz).2.1
  have harmonicX : ∀ z ∈ ball (0:ℂ) 1,
      planeSecondPartial (fun w => (Q w : 𝔼)) z 1 +
        planeSecondPartial (fun w => (Q w : 𝔼)) z I = 0 := by
    intro z hz
    rw [← laplacian_eq_planeSecondPartial (harmonicQ z hz).1]
    exact (harmonicQ z hz).2.self_of_nhds
  have lowerX : ∀ z ∈ closedBall (0:ℂ) 1, 3 * ℓ ≤ infDist (Q z : 𝔼) S := fun z hz =>
    ((tube_interior_avoid_barrier_eq_one L3).mp (coreQ z hz)).2.1
  have inBall : ∀ z : ℂ, (Q z : 𝔼) ∈ ball x₀ R := fun z => (h.support (Q z).2).2
  have regularContact : ∀ z ∈ ball (0:ℂ) 1, infDist (Q z : 𝔼) S = 3 * ℓ →
      ∀ᶠ y in 𝓝 (Q z : 𝔼), TubeDistanceRegularAt S y := by
    intro z _ hc
    have cd : Continuous (fun y => infDist y S) := continuous_infDist_pt S
    have pos : (0 : ℝ) < infDist (Q z : 𝔼) S := by rw [hc]; exact L3
    have small : infDist (Q z : 𝔼) S < r₁ := by rw [hc]; exact hr₁
    filter_upwards [isOpen_ball.mem_nhds (inBall z), cd.continuousAt.eventually (lt_mem_nhds pos),
      cd.continuousAt.eventually (gt_mem_nhds small)] with y hy h0 h1
    exact distReg y (ball_subset_closedBall hy) h0 h1
  rcases tube_interior_avoid_dichotomy continuousX smoothX conformalX harmonicX lowerX
      regularContact with interior | parallel
  · intro z hz θ hEq
    have hgt := interior z hz
    rw [hEq, loopDist θ] at hgt
    exact lt_irrefl _ hgt
  · have regularX : ∀ z ∈ ball (0:ℂ) 1, TubeDistanceRegularAt S (Q z : 𝔼) := fun z hz =>
      distReg _ (ball_subset_closedBall (inBall z))
        (by rw [parallel z (ball_subset_closedBall hz)]; exact L3)
        (by rw [parallel z (ball_subset_closedBall hz)]; exact hr₁)
    have rigidX : ∀ z ∈ ball (0:ℂ) 1, tube_interior_avoid_rigid_at S (Q z : 𝔼) := fun z hz =>
      distRigid _ (ball_subset_closedBall (inBall z))
        (by rw [parallel z (ball_subset_closedBall hz)]; exact L3)
        (by rw [parallel z (ball_subset_closedBall hz)]; exact hr₂)
    obtain ⟨n₀, hn₀, a₀, planar⟩ := tube_interior_avoid_parallel_planar continuousX smoothX
      conformalX harmonicX parallel regularX rigidX
    exact tube_ti_false_branch_morrey_planar_avoid h.smooth h.positive h.mem_positive hγ hq hQ
      harmonicQ hn₀ planar

/-- **`IsTubeRegionBarrier.FalseBranchExclusion`** for a core-boundary barrier and a smooth
embedded loop at distance `3 * ℓ` from `S`. -/
theorem tube_ti_false_branch_core_boundary_exclusion {S Ω : Set 𝔼} {x₀ : 𝔼} {R ℓ r₁ r₂ : ℝ}
    (h : IsTubeRegionBarrier S Ω x₀ R (6 * ℓ) (tubeBarrier Ω S x₀ R (3 * ℓ)))
    (hℓ : 0 < ℓ) (hr₁ : 3 * ℓ < r₁) (hr₂ : 3 * ℓ < r₂)
    (distReg : ∀ x ∈ closedBall x₀ R, 0 < infDist x S → infDist x S < r₁ →
      TubeDistanceRegularAt S x)
    (distRigid : ∀ x ∈ closedBall x₀ R, 0 < infDist x S → infDist x S < r₂ →
      tube_interior_avoid_rigid_at S x)
    {γU : freeLoop h.positive} (hγ : IsSmoothEmbeddedLoop (E := 𝔼) γU)
    (loopDist : ∀ θ, infDist (γU θ : 𝔼) S = 3 * ℓ) :
    h.FalseBranchExclusion γU :=
  fun _ _ hq hQ coreQ harmonicQ =>
    tube_ti_false_branch_of_morrey_avoid h.smooth h.positive h.mem_positive hγ hq hQ harmonicQ
      (tube_ti_false_branch_core_boundary_avoid h hℓ hr₁ hr₂ distReg distRigid hγ loopDist hq hQ
        coreQ harmonicQ)

/-! ### Push-off F6 stable disks: `FalseBranchExclusion`, `NoFullyFalseBranch`, and immersion -/

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}

/-- **False-branch exclusion for core-boundary F6 push-off disks.** Upgrades
`tube_interior_avoid_pushoff_stable_disk_planar` by discharging the planar alternative into
unconditional interior avoidance, `h.FalseBranchExclusion γU`, and `NoFullyFalseBranch`. -/
theorem tube_pushoff_stable_disk_no_false_branch (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {x₀ : 𝔼} {R : ℝ} (hR : 0 < R)
    (transverse : ∀ q : M, dist (coordinateToEuclidean (Y q)) x₀ = R → ∃ p : M,
      q ∈ (chartAt ℂ p).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) (chartAt ℂ p q) v),
          x₀ - coordinateToEuclidean (Y q)⟫ ≠ 0)
    {Ω : Set 𝔼} (hΩ : IsOpen Ω) (hsub : Ω ⊆ ball x₀ R \ range (coordinateToEuclidean ∘ Y))
    (clopen : IsOpen ((ball x₀ R \ range (coordinateToEuclidean ∘ Y)) \ Ω))
    {φ n : ℂ → 𝔼} (smoothφ : ContDiff ℝ ∞ φ) (smoothn : ContDiff ℝ ∞ n)
    (surface : ∀ z ∈ closedBall (0:ℂ) 1, ∃ m : M, φ z = coordinateToEuclidean (Y m) ∧
      TubeUnitNormalAt Y m (n z))
    (inside : ∀ z ∈ closedBall (0:ℂ) 1, φ z ∈ ball x₀ R)
    (injective : InjOn φ (sphere (0:ℂ) 1))
    (immersed : ∀ w ∈ sphere (0:ℂ) 1, fderiv ℝ φ w (w * I) ≠ 0)
    (side : ∀ᶠ s in 𝓝[>] (0:ℝ), φ 0 + s • n 0 ∈ Ω) :
    ∃ ℓ₀ > 0, ∀ ℓ, 0 < ℓ → ℓ < ℓ₀ →
      ∃ h : IsTubeRegionBarrier (range (coordinateToEuclidean ∘ Y)) Ω x₀ R (6 * ℓ)
          (tubeBarrier Ω (range (coordinateToEuclidean ∘ Y)) x₀ R (3 * ℓ)),
        ∃ γU : freeLoop h.positive, IsSmoothEmbeddedLoop (E := 𝔼) γU ∧
          (∀ t : ℝ, (γU (t : loopCircle) : 𝔼) = φ (circleMap 0 1 (2 * Real.pi * t)) +
            (3 * ℓ) • n (circleMap 0 1 (2 * Real.pi * t))) ∧
          (∀ θ, infDist (γU θ : 𝔼) (range (coordinateToEuclidean ∘ Y)) = 3 * ℓ) ∧
          (∀ θ, tubeBarrier Ω (range (coordinateToEuclidean ∘ Y)) x₀ R (3 * ℓ) (γU θ) = 1) ∧
          (∀ θ, (γU θ : 𝔼) ∉ tube_interior_avoid_open_core Ω (range (coordinateToEuclidean ∘ Y))
            x₀ R (3 * ℓ)) ∧
          h.FalseBranchExclusion γU ∧
          ∃ (q : C(closedDisk, h.positive)) (Q : ℂ → h.positive),
            IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth
              h.positive h.mem_positive) γU q ∧
            ∃ _ : SmoothDiskExtension (E := 𝔼) q Q,
              (∀ z ∈ closedBall (0:ℂ) 1,
                tubeBarrier Ω (range (coordinateToEuclidean ∘ Y)) x₀ R (3 * ℓ) (Q z) = 1) ∧
              (∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z) ∧
              (∀ z ∈ closedBall (0:ℂ) 1, (Q z : 𝔼) ∈ Ω ∩ ball x₀ R) ∧
              (∀ z ∈ ball (0:ℂ) 1, 3 * ℓ < tubeBallFunction x₀ R (Q z)) ∧
              (∀ z ∈ ball (0:ℂ) 1, ∀ θ : loopCircle, (Q z : 𝔼) ≠ (γU θ : 𝔼)) ∧
              NoFullyFalseBranch (surfaceCartesianEquiv ∘ fun w => (Q w : 𝔼)) := by
  obtain ⟨ℓ₀, ℓ₀pos, main⟩ := tube_interior_avoid_pushoff_stable_disk_planar embedded regular minimal
    hR transverse hΩ hsub clopen smoothφ smoothn surface inside injective immersed side
  obtain ⟨r₁, r₁pos, distReg⟩ := tube_distance_regular_compact embedded regular minimal
    (isCompact_closedBall x₀ R)
  obtain ⟨r₂, r₂pos, distRigid⟩ := tube_interior_avoid_rigid_compact embedded regular minimal
    (isCompact_closedBall x₀ R)
  refine ⟨min ℓ₀ (min (r₁ / 3) (r₂ / 3)),
    lt_min ℓ₀pos (lt_min (by linarith) (by linarith)), fun ℓ hℓ hℓ' => ?_⟩
  have c₀ : ℓ < ℓ₀ := hℓ'.trans_le (min_le_left _ _)
  have c₁ : 3 * ℓ < r₁ := by
    have := hℓ'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have c₂ : 3 * ℓ < r₂ := by
    have := hℓ'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  obtain ⟨h, γU, loop, formula, loopDist, onCore, notCore, q, Q, hq, hQ, coreQ, harmonicQ, inΩB,
    ballPart, dichotomy⟩ := main ℓ hℓ c₀
  have hExcl : h.FalseBranchExclusion γU :=
    tube_ti_false_branch_core_boundary_exclusion h hℓ c₁ c₂ distReg distRigid loop loopDist
  have alt : (∀ z ∈ ball (0:ℂ) 1, ∀ θ : loopCircle, (Q z : 𝔼) ≠ (γU θ : 𝔼)) ∨
      (∃ n₀ : 𝔼, ‖n₀‖ = 1 ∧ ∃ a₀ : ℝ, ∀ z ∈ closedBall (0:ℂ) 1, ⟪n₀, (Q z : 𝔼)⟫ = a₀) := by
    rcases dichotomy with interior | ⟨_, planar⟩
    · exact Or.inl fun z hz => (interior z hz).2
    · exact Or.inr planar
  obtain ⟨avoid, noFalse⟩ := tube_ti_false_branch_of_morrey_avoid_or_planar h.smooth h.positive
    h.mem_positive loop hq hQ harmonicQ alt
  exact ⟨h, γU, loop, formula, loopDist, onCore, notCore, hExcl, q, Q, hq, hQ, coreQ, harmonicQ,
    inΩB, ballPart, avoid, noFalse⟩

/-- **Immersion of core-boundary F6 push-off disks modulo `OssermanGlue`.** Combines
`tube_pushoff_stable_disk_no_false_branch` with `IsTubeRegionBarrier.morrey_regular_locus_eq_ball`,
concluding `(barrierRegularLocus Q : Set ℂ) = ball (0:ℂ) 1` given only `OssermanGlue`. -/
theorem tube_pushoff_stable_disk_immersed_of_osserman (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {x₀ : 𝔼} {R : ℝ} (hR : 0 < R)
    (transverse : ∀ q : M, dist (coordinateToEuclidean (Y q)) x₀ = R → ∃ p : M,
      q ∈ (chartAt ℂ p).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) (chartAt ℂ p q) v),
          x₀ - coordinateToEuclidean (Y q)⟫ ≠ 0)
    {Ω : Set 𝔼} (hΩ : IsOpen Ω) (hsub : Ω ⊆ ball x₀ R \ range (coordinateToEuclidean ∘ Y))
    (clopen : IsOpen ((ball x₀ R \ range (coordinateToEuclidean ∘ Y)) \ Ω))
    {φ n : ℂ → 𝔼} (smoothφ : ContDiff ℝ ∞ φ) (smoothn : ContDiff ℝ ∞ n)
    (surface : ∀ z ∈ closedBall (0:ℂ) 1, ∃ m : M, φ z = coordinateToEuclidean (Y m) ∧
      TubeUnitNormalAt Y m (n z))
    (inside : ∀ z ∈ closedBall (0:ℂ) 1, φ z ∈ ball x₀ R)
    (injective : InjOn φ (sphere (0:ℂ) 1))
    (immersed : ∀ w ∈ sphere (0:ℂ) 1, fderiv ℝ φ w (w * I) ≠ 0)
    (side : ∀ᶠ s in 𝓝[>] (0:ℝ), φ 0 + s • n 0 ∈ Ω)
    (osserman : ∀ (ℓ : ℝ)
      (h : IsTubeRegionBarrier (range (coordinateToEuclidean ∘ Y)) Ω x₀ R (6 * ℓ)
        (tubeBarrier Ω (range (coordinateToEuclidean ∘ Y)) x₀ R (3 * ℓ)))
      (γU : freeLoop h.positive), IsSmoothEmbeddedLoop (E := 𝔼) γU → h.OssermanGlue γU) :
    ∃ ℓ₀ > 0, ∀ ℓ, 0 < ℓ → ℓ < ℓ₀ →
      ∃ h : IsTubeRegionBarrier (range (coordinateToEuclidean ∘ Y)) Ω x₀ R (6 * ℓ)
          (tubeBarrier Ω (range (coordinateToEuclidean ∘ Y)) x₀ R (3 * ℓ)),
        ∃ γU : freeLoop h.positive, IsSmoothEmbeddedLoop (E := 𝔼) γU ∧
          (∀ t : ℝ, (γU (t : loopCircle) : 𝔼) = φ (circleMap 0 1 (2 * Real.pi * t)) +
            (3 * ℓ) • n (circleMap 0 1 (2 * Real.pi * t))) ∧
          (∀ θ, infDist (γU θ : 𝔼) (range (coordinateToEuclidean ∘ Y)) = 3 * ℓ) ∧
          (∀ θ, tubeBarrier Ω (range (coordinateToEuclidean ∘ Y)) x₀ R (3 * ℓ) (γU θ) = 1) ∧
          (∀ θ, (γU θ : 𝔼) ∉ tube_interior_avoid_open_core Ω (range (coordinateToEuclidean ∘ Y))
            x₀ R (3 * ℓ)) ∧
          h.FalseBranchExclusion γU ∧
          ∃ (q : C(closedDisk, h.positive)) (Q : ℂ → h.positive),
            IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth
              h.positive h.mem_positive) γU q ∧
            ∃ _ : SmoothDiskExtension (E := 𝔼) q Q,
              (∀ z ∈ closedBall (0:ℂ) 1,
                tubeBarrier Ω (range (coordinateToEuclidean ∘ Y)) x₀ R (3 * ℓ) (Q z) = 1) ∧
              (∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z) ∧
              (∀ z ∈ closedBall (0:ℂ) 1, (Q z : 𝔼) ∈ Ω ∩ ball x₀ R) ∧
              (∀ z ∈ ball (0:ℂ) 1, 3 * ℓ < tubeBallFunction x₀ R (Q z)) ∧
              (∀ z ∈ ball (0:ℂ) 1, ∀ θ : loopCircle, (Q z : 𝔼) ≠ (γU θ : 𝔼)) ∧
              (barrierRegularLocus Q : Set ℂ) = ball (0:ℂ) 1 := by
  obtain ⟨ℓ₀, ℓ₀pos, main⟩ := tube_pushoff_stable_disk_no_false_branch embedded regular minimal hR
    transverse hΩ hsub clopen smoothφ smoothn surface inside injective immersed side
  refine ⟨ℓ₀, ℓ₀pos, fun ℓ hℓ hℓ₀ => ?_⟩
  obtain ⟨h, γU, loop, formula, loopDist, onCore, notCore, hExcl, q, Q, hq, hQ, coreQ, harmonicQ,
    inΩB, ballPart, avoid, noFalse⟩ := main ℓ hℓ hℓ₀
  have hReg : (barrierRegularLocus Q : Set ℂ) = ball (0:ℂ) 1 :=
    h.morrey_regular_locus_eq_ball (smooth_embedded_open_loop_nonconstant loop) hq hQ harmonicQ
      (osserman ℓ h γU loop q Q hq hQ coreQ harmonicQ) noFalse
  exact ⟨h, γU, loop, formula, loopDist, onCore, notCore, hExcl, q, Q, hq, hQ, coreQ, harmonicQ,
    inΩB, ballPart, avoid, hReg⟩

/-- **Disk-level immersion modulo `NoTameOssermanArc`.** Same push-off disk without needing a
universal `OssermanGlue` assumption: `NoTameOssermanArc` for the produced disk directly implies
`(barrierRegularLocus Q : Set ℂ) = ball (0:ℂ) 1`. -/
theorem tube_pushoff_stable_disk_immersed_of_noTame (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {x₀ : 𝔼} {R : ℝ} (hR : 0 < R)
    (transverse : ∀ q : M, dist (coordinateToEuclidean (Y q)) x₀ = R → ∃ p : M,
      q ∈ (chartAt ℂ p).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) (chartAt ℂ p q) v),
          x₀ - coordinateToEuclidean (Y q)⟫ ≠ 0)
    {Ω : Set 𝔼} (hΩ : IsOpen Ω) (hsub : Ω ⊆ ball x₀ R \ range (coordinateToEuclidean ∘ Y))
    (clopen : IsOpen ((ball x₀ R \ range (coordinateToEuclidean ∘ Y)) \ Ω))
    {φ n : ℂ → 𝔼} (smoothφ : ContDiff ℝ ∞ φ) (smoothn : ContDiff ℝ ∞ n)
    (surface : ∀ z ∈ closedBall (0:ℂ) 1, ∃ m : M, φ z = coordinateToEuclidean (Y m) ∧
      TubeUnitNormalAt Y m (n z))
    (inside : ∀ z ∈ closedBall (0:ℂ) 1, φ z ∈ ball x₀ R)
    (injective : InjOn φ (sphere (0:ℂ) 1))
    (immersed : ∀ w ∈ sphere (0:ℂ) 1, fderiv ℝ φ w (w * I) ≠ 0)
    (side : ∀ᶠ s in 𝓝[>] (0:ℝ), φ 0 + s • n 0 ∈ Ω) :
    ∃ ℓ₀ > 0, ∀ ℓ, 0 < ℓ → ℓ < ℓ₀ →
      ∃ h : IsTubeRegionBarrier (range (coordinateToEuclidean ∘ Y)) Ω x₀ R (6 * ℓ)
          (tubeBarrier Ω (range (coordinateToEuclidean ∘ Y)) x₀ R (3 * ℓ)),
        ∃ γU : freeLoop h.positive, IsSmoothEmbeddedLoop (E := 𝔼) γU ∧
          (∀ t : ℝ, (γU (t : loopCircle) : 𝔼) = φ (circleMap 0 1 (2 * Real.pi * t)) +
            (3 * ℓ) • n (circleMap 0 1 (2 * Real.pi * t))) ∧
          (∀ θ, infDist (γU θ : 𝔼) (range (coordinateToEuclidean ∘ Y)) = 3 * ℓ) ∧
          (∀ θ, tubeBarrier Ω (range (coordinateToEuclidean ∘ Y)) x₀ R (3 * ℓ) (γU θ) = 1) ∧
          (∀ θ, (γU θ : 𝔼) ∉ tube_interior_avoid_open_core Ω (range (coordinateToEuclidean ∘ Y))
            x₀ R (3 * ℓ)) ∧
          h.FalseBranchExclusion γU ∧
          ∃ (q : C(closedDisk, h.positive)) (Q : ℂ → h.positive),
            IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth
              h.positive h.mem_positive) γU q ∧
            ∃ _ : SmoothDiskExtension (E := 𝔼) q Q,
              (∀ z ∈ closedBall (0:ℂ) 1,
                tubeBarrier Ω (range (coordinateToEuclidean ∘ Y)) x₀ R (3 * ℓ) (Q z) = 1) ∧
              (∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z) ∧
              (∀ z ∈ closedBall (0:ℂ) 1, (Q z : 𝔼) ∈ Ω ∩ ball x₀ R) ∧
              (∀ z ∈ ball (0:ℂ) 1, 3 * ℓ < tubeBallFunction x₀ R (Q z)) ∧
              (∀ z ∈ ball (0:ℂ) 1, ∀ θ : loopCircle, (Q z : 𝔼) ≠ (γU θ : 𝔼)) ∧
              (NoTameOssermanArc (surfaceCartesianEquiv ∘ fun w => (Q w : 𝔼)) →
                (barrierRegularLocus Q : Set ℂ) = ball (0:ℂ) 1) := by
  obtain ⟨ℓ₀, ℓ₀pos, main⟩ := tube_pushoff_stable_disk_no_false_branch embedded regular minimal hR
    transverse hΩ hsub clopen smoothφ smoothn surface inside injective immersed side
  refine ⟨ℓ₀, ℓ₀pos, fun ℓ hℓ hℓ₀ => ?_⟩
  obtain ⟨h, γU, loop, formula, loopDist, onCore, notCore, hExcl, q, Q, hq, hQ, coreQ, harmonicQ,
    inΩB, ballPart, avoid, noFalse⟩ := main ℓ hℓ hℓ₀
  exact ⟨h, γU, loop, formula, loopDist, onCore, notCore, hExcl, q, Q, hq, hQ, coreQ, harmonicQ,
    inΩB, ballPart, avoid, fun glue =>
      h.morrey_regular_locus_eq_ball (smooth_embedded_open_loop_nonconstant loop) hq hQ harmonicQ
        glue noFalse⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_ti_false_branch_core_boundary_avoid
#print axioms TwoAxisHelicoid.tube_ti_false_branch_core_boundary_exclusion
#print axioms TwoAxisHelicoid.tube_pushoff_stable_disk_no_false_branch
#print axioms TwoAxisHelicoid.tube_pushoff_stable_disk_immersed_of_osserman
#print axioms TwoAxisHelicoid.tube_pushoff_stable_disk_immersed_of_noTame
