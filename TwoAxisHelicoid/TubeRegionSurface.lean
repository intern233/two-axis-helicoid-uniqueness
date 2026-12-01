import TwoAxisHelicoid.TubeRegionSmooth
import TwoAxisHelicoid.TubeDistanceRegular
import TwoAxisHelicoid.TubeLocalSides
import TwoAxisHelicoid.TubeDistanceHelicoid
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
The region barrier for a closed embedded regular minimal surface (F6e,
separated case).

For a ball `B = ball x₀ R`, every sufficiently small `ℓ > 0` and every open
`Ω ⊆ B \ Σ` which is relatively clopen in `B \ Σ` (a union of components)
and whose `ℓ`-collar along `Σ` stays `2ℓ` away from the sphere, the product
barrier `tubeBarrier Ω Σ x₀ R ℓ` is smooth, takes values in `[0, 1]`, is
positive exactly on a subset of `Ω ∩ B` with compact closure, has nonzero
gradient and mean-convex level sets on `{0 < δ < 1}`, is quartically flat
on `{δ = 1}`, and equals `1` at every point of `Ω` at distance `≥ 2ℓ` from
`Σ` and from the sphere.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Function Metric
open scoped Topology ContDiff RealInnerProductSpace Manifold

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- The properties of a region barrier consumed by the conformal-domain
Morrey theory (`canonical_domain_barrier_morrey_stable`,
`conformal_barrier_disk_stays_in_core`). -/
structure IsTubeRegionBarrier (S Ω : Set 𝔼) (x₀ : 𝔼) (R c : ℝ) (δ : 𝔼 → ℝ) : Prop where
  smooth : ContMDiff 𝓘(ℝ,𝔼) 𝓘(ℝ,ℝ) ∞ δ
  contDiff : ContDiff ℝ ∞ δ
  nonneg : ∀ x,0≤δ x
  atMostOne : ∀ x,δ x≤1
  support : {x | 0<δ x}⊆Ω∩ball x₀ R
  compact : IsCompact (closure {x | 0<δ x})
  collar : ∀ x,0<δ x → δ x<1 → fderiv ℝ δ x≠0
  meanConvex : ∀ x,0<δ x → δ x<1 → ∀ w₁ w₂ : 𝔼,⟪w₁,w₂⟫=0 → ‖w₁‖=‖w₂‖ →
    fderiv ℝ δ x w₁=0 → fderiv ℝ δ x w₂=0 →
      fderiv ℝ (fderiv ℝ δ) x w₁ w₁+fderiv ℝ (fderiv ℝ δ) x w₂ w₂≤0
  flat : ∃ C ρ : ℝ,0<ρ ∧ ∀ x : 𝔼,δ x=1 → ∀ w : 𝔼,‖w‖≤ρ → 1-C*‖w‖^4≤δ (x+w)
  core : ∀ x∈Ω,c ≤ infDist x S → c ≤ R-‖x-x₀‖ → δ x=1

/-- The open positivity region of a region barrier, in the form used by the
conformal-domain metric. -/
theorem IsTubeRegionBarrier.opens {S Ω : Set 𝔼} {x₀ : 𝔼} {R c : ℝ} {δ : 𝔼 → ℝ}
    (h : IsTubeRegionBarrier S Ω x₀ R c δ) :
    ∃ U : TopologicalSpace.Opens 𝔼,(∀ x,x∈U ↔ 0<δ x) ∧ IsCompact (closure (U : Set 𝔼)) :=
  ⟨⟨{x | 0<δ x},isOpen_lt continuous_const h.contDiff.continuous⟩,fun _ => Iff.rfl,h.compact⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}

theorem tube_surface_local_sides (embedded : IsClosedEmbedding Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q)) :
    TubeLocalSidesProperty (range (coordinateToEuclidean ∘ Y)) := by
  rintro p ⟨m₀,rfl⟩ ρ hρ
  exact tube_local_sides embedded (regular m₀) (mem_chart_source ℂ m₀) hρ

theorem tubeDistanceRegularAt_smooth {S : Set 𝔼} {x : 𝔼} (h : TubeDistanceRegularAt S x) :
    ContDiffAt ℝ ∞ (fun y => infDist y S) x := by
  unfold TubeDistanceRegularAt at h
  exact h.1

/-- The F6e region barrier, separated case. -/
theorem tube_region_barrier (embedded : IsClosedEmbedding Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (x₀ : 𝔼) {R : ℝ} (hR : 0<R) :
    ∃ ℓ₀>0,∀ ℓ,0<ℓ → ℓ<ℓ₀ → ∀ Ω : Set 𝔼,IsOpen Ω →
      Ω⊆ball x₀ R \ range (coordinateToEuclidean ∘ Y) →
      IsOpen ((ball x₀ R \ range (coordinateToEuclidean ∘ Y)) \ Ω) →
      (∀ x∈Ω,infDist x (range (coordinateToEuclidean ∘ Y)) ≤ ℓ → 2*ℓ ≤ R-‖x-x₀‖) →
      IsTubeRegionBarrier (range (coordinateToEuclidean ∘ Y)) Ω x₀ R (2*ℓ)
        (tubeBarrier Ω (range (coordinateToEuclidean ∘ Y)) x₀ R ℓ) := by
  obtain ⟨r,rpos,hr⟩ := tube_distance_regular_compact embedded regular minimal
    (isCompact_closedBall x₀ R)
  refine ⟨min (r/2) (R/2),lt_min (half_pos rpos) (half_pos hR),?_⟩
  intro ℓ hℓ hℓ₀ Ω hΩ hsub clopen apart
  have hℓr : 2*ℓ<r := by
    have := min_le_left (r/2) (R/2)
    linarith
  have hℓR : ℓ<R/2 := lt_of_lt_of_le hℓ₀ (min_le_right _ _)
  have closed := tube_surface_isClosed embedded
  have regularNear : ∀ x∈Ω,0 < infDist x (range (coordinateToEuclidean ∘ Y)) →
      infDist x (range (coordinateToEuclidean ∘ Y))<2*ℓ →
        TubeDistanceRegularAt (range (coordinateToEuclidean ∘ Y)) x := fun x hx h0 h1 =>
    hr x (ball_subset_closedBall (hsub hx).1) h0 (by linarith)
  have sm := tubeBarrier_contDiff (x₀ := x₀) hℓ hℓR closed hΩ hsub clopen apart
    (fun x hx h0 h1 => tubeDistanceRegularAt_smooth (regularNear x hx h0 h1))
    (tube_surface_local_sides embedded regular)
  exact ⟨contMDiff_iff_contDiff.mpr sm,sm,tubeBarrier_nonneg,tubeBarrier_le_one,
    tubeBarrier_support hR hℓ,tubeBarrier_compact hR hℓ,
    fun x h0 h1 => (tubeBarrier_meanConvex hℓ hℓR hΩ apart regularNear h0 h1).1,
    fun x h0 h1 => (tubeBarrier_meanConvex hℓ hℓR hΩ apart regularNear h0 h1).2,
    tubeBarrier_flat hℓ hℓR hΩ clopen,
    fun x hx hd hb => tubeBarrier_core hℓ hℓR hx hd hb⟩

/-- The F6e region barrier for an original smooth helicoid, separated case. -/
theorem original_region_barrier (s : OriginalSmoothHelicoid) (x₀ : 𝔼) {R : ℝ} (hR : 0<R) :
    ∃ ℓ₀>0,∀ ℓ,0<ℓ → ℓ<ℓ₀ → ∀ Ω : Set 𝔼,IsOpen Ω → Ω⊆ball x₀ R \ s.image →
      IsOpen ((ball x₀ R \ s.image) \ Ω) →
      (∀ x∈Ω,infDist x s.image ≤ ℓ → 2*ℓ ≤ R-‖x-x₀‖) →
      IsTubeRegionBarrier s.image Ω x₀ R (2*ℓ) (tubeBarrier Ω s.image x₀ R ℓ) :=
  tube_region_barrier s.closedEmbedding (smooth_surface_regular_manifold_chart s.smooth s.immersion)
    s.minimal x₀ hR

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.IsTubeRegionBarrier.opens
#print axioms TwoAxisHelicoid.tube_region_barrier
#print axioms TwoAxisHelicoid.original_region_barrier
