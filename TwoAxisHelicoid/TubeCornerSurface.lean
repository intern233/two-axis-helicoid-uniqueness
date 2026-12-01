import TwoAxisHelicoid.TubeCornerConvex
import TwoAxisHelicoid.TubeCornerSmooth
import TwoAxisHelicoid.TubeDistanceTangential
import TwoAxisHelicoid.TubeRegionSurface

/-!
The F6e region barrier for a closed embedded regular minimal surface, with
corners (`Σ ∩ sphere`) allowed.

For a ball `B = ball x₀ R`, every sufficiently small `ℓ > 0`, and every open
`Ω ⊆ B \ Σ` that is relatively clopen in `B \ Σ`, the product barrier
`tubeBarrier Ω Σ x₀ R ℓ` is an `IsTubeRegionBarrier` provided the
transversality condition `Dd(x)(x - x₀) < ‖x - x₀‖` holds at the points of `Ω`
with `d ≤ ℓ` and `R - ‖x - x₀‖ ≤ 2ℓ` (the double collar). The separation
hypothesis of `tube_region_barrier` is not needed.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Topology Function Metric
open scoped Topology ContDiff RealInnerProductSpace Manifold

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}

/-- The local signed coordinate of an embedded regular surface. -/
theorem tube_surface_signed (embedded : IsClosedEmbedding Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q)) :
    ∀ p∈range (coordinateToEuclidean ∘ Y),∃ τ : 𝔼 → ℝ,∀ᶠ y in 𝓝 p,
      ContDiffAt ℝ ∞ τ y ∧ infDist y (range (coordinateToEuclidean ∘ Y))=|τ y| := by
  rintro p ⟨m₀,rfl⟩
  obtain ⟨_,τ,_,near⟩ := tube_local_normal_distance embedded (regular m₀) (mem_chart_source ℂ m₀)
  exact ⟨τ,near.mono fun y h => ⟨h.2.1,h.2.2.2.2.2.2.2.2⟩⟩

/-- The F6e region barrier with corners: transversality replaces separation. -/
theorem tube_corner_region_barrier (embedded : IsClosedEmbedding Y)
    (regular : ∀ q,RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q,coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)=0)
    (x₀ : 𝔼) {R : ℝ} (hR : 0<R) :
    ∃ ℓ₀>0,∀ ℓ,0<ℓ → ℓ<ℓ₀ → ∀ Ω : Set 𝔼,IsOpen Ω →
      Ω⊆ball x₀ R \ range (coordinateToEuclidean ∘ Y) →
      IsOpen ((ball x₀ R \ range (coordinateToEuclidean ∘ Y)) \ Ω) →
      (∀ x∈Ω,infDist x (range (coordinateToEuclidean ∘ Y)) ≤ ℓ → R-‖x-x₀‖ ≤ 2*ℓ →
        fderiv ℝ (fun y => infDist y (range (coordinateToEuclidean ∘ Y))) x (x-x₀)<‖x-x₀‖) →
      IsTubeRegionBarrier (range (coordinateToEuclidean ∘ Y)) Ω x₀ R (2*ℓ)
        (tubeBarrier Ω (range (coordinateToEuclidean ∘ Y)) x₀ R ℓ) := by
  obtain ⟨r,rpos,k,k0,strong⟩ := tube_distance_strong_compact embedded regular minimal
    (isCompact_closedBall x₀ R)
  refine ⟨min (r/2) (min (R/2) (1/(4*(k+1)))),
    lt_min (half_pos rpos) (lt_min (half_pos hR) (by positivity)),?_⟩
  intro ℓ hℓ hℓ₀ Ω hΩ hsub clopen transversal
  have hℓr : 2*ℓ<r := by
    have := min_le_left (r/2) (min (R/2) (1/(4*(k+1))))
    linarith
  have hℓR : ℓ<R/2 := lt_of_lt_of_le hℓ₀ ((min_le_right _ _).trans (min_le_left _ _))
  have hℓk : ℓ<1/(4*(k+1)) := lt_of_lt_of_le hℓ₀ ((min_le_right _ _).trans (min_le_right _ _))
  have hkℓ : k*ℓ≤1/4 := by
    have h1 : ℓ*(4*(k+1))<1 := by rwa [lt_div_iff₀ (by positivity)] at hℓk
    nlinarith
  have closed := tube_surface_isClosed embedded
  have strongΩ : ∀ x∈Ω,0 < infDist x (range (coordinateToEuclidean ∘ Y)) →
      infDist x (range (coordinateToEuclidean ∘ Y))<2*ℓ →
        TubeDistanceRegularAt (range (coordinateToEuclidean ∘ Y)) x ∧
          ∀ u : 𝔼,fderiv ℝ (fun y => infDist y (range (coordinateToEuclidean ∘ Y))) x u=0 →
            fderiv ℝ (fderiv ℝ (fun y => infDist y (range (coordinateToEuclidean ∘ Y)))) x u u≤
              k*‖u‖^2 := fun x hx h0 h1 =>
    strong x (ball_subset_closedBall (hsub hx).1) h0 (by linarith)
  have sm := tubeBarrier_contDiff_corner (x₀ := x₀) hℓ hℓR closed hΩ hsub clopen
    (fun x hx h0 h1 => tubeDistanceRegularAt_smooth (strong x hx h0 (by linarith)).1)
    (tube_surface_signed embedded regular)
  exact ⟨contMDiff_iff_contDiff.mpr sm,sm,tubeBarrier_nonneg,tubeBarrier_le_one,
    tubeBarrier_support hR hℓ,tubeBarrier_compact hR hℓ,
    fun x h0 h1 => (tubeBarrier_meanConvex_corner hℓ hℓR hΩ k0 hkℓ strongΩ transversal h0 h1).1,
    fun x h0 h1 => (tubeBarrier_meanConvex_corner hℓ hℓR hΩ k0 hkℓ strongΩ transversal h0 h1).2,
    tubeBarrier_flat hℓ hℓR hΩ clopen,
    fun x hx hd hb => tubeBarrier_core hℓ hℓR hx hd hb⟩

/-- The F6e region barrier with corners for an original smooth helicoid. -/
theorem original_corner_region_barrier (s : OriginalSmoothHelicoid) (x₀ : 𝔼) {R : ℝ}
    (hR : 0<R) :
    ∃ ℓ₀>0,∀ ℓ,0<ℓ → ℓ<ℓ₀ → ∀ Ω : Set 𝔼,IsOpen Ω → Ω⊆ball x₀ R \ s.image →
      IsOpen ((ball x₀ R \ s.image) \ Ω) →
      (∀ x∈Ω,infDist x s.image ≤ ℓ → R-‖x-x₀‖ ≤ 2*ℓ →
        fderiv ℝ (fun y => infDist y s.image) x (x-x₀)<‖x-x₀‖) →
      IsTubeRegionBarrier s.image Ω x₀ R (2*ℓ) (tubeBarrier Ω s.image x₀ R ℓ) :=
  tube_corner_region_barrier s.closedEmbedding
    (smooth_surface_regular_manifold_chart s.smooth s.immersion) s.minimal x₀ hR

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.tube_corner_region_barrier
#print axioms TwoAxisHelicoid.original_corner_region_barrier
