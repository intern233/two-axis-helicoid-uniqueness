import TwoAxisHelicoid.TubeTIFalseBranchExclusion
import TwoAxisHelicoid.TubeTIOssermanGlue

/-!
# Unconditional immersion (`T_I`) of core-boundary F6 push-off Morrey disks

Combines `TwoAxisHelicoid.TubeTIFalseBranchExclusion` (`tube_pushoff_stable_disk_immersed_of_osserman`,
discharging `FalseBranchExclusion`) with `TwoAxisHelicoid.TubeTIOssermanGlue`
(`IsTubeRegionBarrier.ossermanGlue`, discharging `OssermanGlue`), closing `T_I`
unconditionally: every sufficiently close core-boundary push-off Morrey disk has
`(barrierRegularLocus Q : Set ℂ) = ball (0:ℂ) 1` (zero interior branch points).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Manifold Bundle MeasureTheory Topology InnerProductSpace Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- **Unconditional `T_I` closure for core-boundary F6 push-off disks.**
Combines `tube_pushoff_stable_disk_immersed_of_osserman` with
`IsTubeRegionBarrier.ossermanGlue` to conclude `(barrierRegularLocus Q : Set ℂ) = ball (0:ℂ) 1`
with zero remaining branch-point or gluing hypotheses. -/
theorem tube_pushoff_stable_disk_immersed
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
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
          h.OssermanGlue γU ∧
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
  obtain ⟨ℓ₀, ℓ₀pos, main⟩ := tube_pushoff_stable_disk_immersed_of_osserman embedded regular minimal
    hR transverse hΩ hsub clopen smoothφ smoothn surface inside injective immersed side
    (fun _ h γU _ => h.ossermanGlue γU)
  refine ⟨ℓ₀, ℓ₀pos, fun ℓ hℓ hℓ₀ => ?_⟩
  obtain ⟨h, γU, loop, formula, loopDist, onCore, notCore, hExcl, q, Q, hq, hQ, coreQ, harmonicQ,
    inΩB, ballPart, avoid, hReg⟩ := main ℓ hℓ hℓ₀
  exact ⟨h, γU, loop, formula, loopDist, onCore, notCore, hExcl, h.ossermanGlue γU, q, Q, hq, hQ,
    coreQ, harmonicQ, inΩB, ballPart, avoid, hReg⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_pushoff_stable_disk_immersed
