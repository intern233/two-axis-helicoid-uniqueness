import TwoAxisHelicoid.OriginalThinBallDisks
import TwoAxisHelicoid.OriginalThinDiskVerticalFrame
import TwoAxisHelicoid.MinimalDiskShapeNorm
import TwoAxisHelicoid.PositionalBoundedCurvatureGraph

/-!
# Two-sided thin-slab curvature estimate (TS) and original-end glue

This module fixes the thin-slab weakening of Colding--Minicozzi, Annals of Mathematics 160 (2004),
Theorem 0.2, needed to prove `HasBoundedPhysicalEndCurvature` for every surface in the original
weak-positional class `OriginalPositionallyAsymptoticHelicoid`:

* `ThinSlabEmbeddedMinimalDiskEstimate`: an embedded minimal disk `V` in `B_{2r}(c)` with
  transverse boundary on `∂B_{2r}(c)` and lying inside the two-sided slab
  `|⟪X q - c, n⟫| ≤ β₀ * r` satisfies `|A|² ≤ (K₀ / r)²` at every point within `r / 50` of `c`.
* `VerticalThinSlabEmbeddedMinimalDiskEstimate`: the same statement normalized by a rigid motion
  to `c = 0` and `n = e₃`.
* `thin_slab_estimate_of_vertical`: rigid-motion equivalence via `regular_minimal_surface_vertical_frame`.
* `positional_end_curvature_from_thin_slab_estimate` and
  `positional_end_curvature_from_vertical_thin_slab_estimate`: discharge
  `HasBoundedPhysicalEndCurvature` directly from the already strict-built exterior thin-disk
  constructions (`original_exterior_thin_closed_disks` / `original_exterior_vertical_thin_disks`).
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology
open scoped Matrix RealInnerProductSpace ContDiff Manifold

/-- Thin-slab case (TS) of Colding--Minicozzi, Ann. of Math. 160 (2004), Theorem 0.2:
an embedded minimal disk in a two-sided slab of relative half-width `β₀`, with transverse
boundary on the sphere of radius `2r`, has `|A| ≤ K₀ / r` within `r / 50` of the center. -/
def ThinSlabEmbeddedMinimalDiskEstimate : Prop :=
  ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ K₀ : ℝ, 0 ≤ K₀ ∧
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] (Y : M → Fin 3 → ℝ),
    let X := coordinateToEuclidean ∘ Y
    IsClosedEmbedding Y → (∀ p, RegularImmersionChart Y (chartAt ℂ p)) →
    (∀ p, coordinateMeanCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) = 0) →
    ∀ (V : Set M) (c n : SurfaceEuclideanSpace) (r : ℝ), 0 < r → ‖n‖ = 1 →
      IsOpen V → MapsTo X V (ball c (2*r)) →
      (∀ q ∈ frontier V, X q ∈ sphere c (2*r)) →
      (∀ q ∈ frontier V, ∃ a : M, q ∈ (chartAt ℂ a).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),
          c - X q⟫ ≠ 0) →
      (∃ H : closedBall (0:ℂ) 1 ≃ₜ closure V, ∀ z, z.1 ∈ ball (0:ℂ) 1 ↔ (H z).1 ∈ V) →
      (∀ q ∈ closure V, |⟪X q - c, n⟫| ≤ β₀ * r) →
      ∀ p ∈ V, dist (X p) c < r / 50 →
        let e := chartAt ℂ p
        let D := fderiv ℝ (Y ∘ e.symm) (e p)
        let N := fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) (e p)
        ∀ u v : ℂ, D u ⬝ᵥ D u = 1 → D v ⬝ᵥ D v = 1 → D u ⬝ᵥ D v = 0 →
          ‖N u‖ ^ 2 + ‖N v‖ ^ 2 ≤ (K₀ / r) ^ 2

/-- Vertically normalized form of `ThinSlabEmbeddedMinimalDiskEstimate`, with center `0` and slab
normal `e₃`. -/
def VerticalThinSlabEmbeddedMinimalDiskEstimate : Prop :=
  ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ K₀ : ℝ, 0 ≤ K₀ ∧
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] (Y : M → Fin 3 → ℝ),
    let X := coordinateToEuclidean ∘ Y
    IsClosedEmbedding Y → (∀ p, RegularImmersionChart Y (chartAt ℂ p)) →
    (∀ p, coordinateMeanCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) = 0) →
    ∀ (V : Set M) (r : ℝ), 0 < r →
      IsOpen V → MapsTo X V (ball 0 (2*r)) →
      (∀ q ∈ frontier V, X q ∈ sphere 0 (2*r)) →
      (∀ q ∈ frontier V, ∃ a : M, q ∈ (chartAt ℂ a).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),
          -X q⟫ ≠ 0) →
      (∃ H : closedBall (0:ℂ) 1 ≃ₜ closure V, ∀ z, z.1 ∈ ball (0:ℂ) 1 ↔ (H z).1 ∈ V) →
      (∀ q ∈ closure V, |Y q 2| ≤ β₀ * r) →
      ∀ p ∈ V, dist (X p) 0 < r / 50 →
        let e := chartAt ℂ p
        let D := fderiv ℝ (Y ∘ e.symm) (e p)
        let N := fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) (e p)
        ∀ u v : ℂ, D u ⬝ᵥ D u = 1 → D v ⬝ᵥ D v = 1 → D u ⬝ᵥ D v = 0 →
          ‖N u‖ ^ 2 + ‖N v‖ ^ 2 ≤ (K₀ / r) ^ 2

/-- Rigid-motion transport reduces the general thin-slab estimate to its vertically normalized
form at the origin. -/
theorem thin_slab_estimate_of_vertical
    (vert : VerticalThinSlabEmbeddedMinimalDiskEstimate) :
    ThinSlabEmbeddedMinimalDiskEstimate := by
  obtain ⟨β₀, hβ, K₀, hK, est⟩ := vert
  refine ⟨β₀, hβ, K₀, hK, ?_⟩
  intro M _ _ _ _ Y X emb reg min V c n r rp unit op contained edge transverse disk slab p hp near
  obtain ⟨T, ortho, cross, movedEmb, movedReg, movedMin, radius, height, radial, speed⟩ :=
    regular_minimal_surface_vertical_frame Y emb reg min c n unit
  let C := surfaceCartesianEquiv c
  let b := -T C
  let W := fun q : M => b + T (Y q)
  let Z := coordinateToEuclidean ∘ W
  have derivative (a : M) (z v : ℂ) :
      fderiv ℝ (W ∘ (chartAt ℂ a).symm) z v = T (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) z v) := by
    change fderiv ℝ (fun w => b + (T ∘ (Y ∘ (chartAt ℂ a).symm)) w) z v = _
    rw [fderiv_const_add, T.comp_fderiv]
    rfl
  have cut (q : M) (hq : q ∈ frontier V) :
      ∃ a : M, q ∈ (chartAt ℂ a).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (W ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),
          -Z q⟫ ≠ 0 := by
    obtain ⟨a, ha, v, hv⟩ := transverse q hq
    refine ⟨a, ha, v, ?_⟩
    rw [radial]
    exact hv
  have raw := est M W movedEmb movedReg movedMin V r rp op
    (fun q hq => mem_ball.mpr ((radius q).trans_lt (contained hq)))
    (fun q hq => mem_sphere.mpr ((radius q).trans (edge q hq)))
    cut disk
    (fun q hq => by
      change |(fun q => -T (surfaceCartesianEquiv c) + T (Y q)) q 2| ≤ β₀ * r
      rw [height q]
      exact slab q hq)
    p hp ((radius p).trans_lt near)
  intro e D N u v uu vv uv
  have hs := raw u v (by simpa only [derivative, ortho] using uu)
    (by simpa only [derivative, ortho] using vv)
    (by simpa only [derivative, ortho] using uv)
  change ‖fderiv ℝ (euclideanUnitChartNormal (W ∘ (chartAt ℂ p).symm)) ((chartAt ℂ p) p) u‖ ^ 2 +
    ‖fderiv ℝ (euclideanUnitChartNormal (W ∘ (chartAt ℂ p).symm)) ((chartAt ℂ p) p) v‖ ^ 2 ≤
      (K₀ / r) ^ 2 at hs
  rw [speed, speed] at hs
  exact hs

/-- The two-sided thin-slab minimal disk estimate directly yields a uniform physical end curvature
bound for every surface in the original weak-positional class. -/
theorem positional_end_curvature_from_thin_slab_estimate
    (ts : ThinSlabEmbeddedMinimalDiskEstimate) (s : OriginalPositionallyAsymptoticHelicoid) :
    HasBoundedPhysicalEndCurvature s.toOriginalSmoothHelicoid := by
  obtain ⟨β₀, hβ, K₀, hK, est⟩ := ts
  let R := centeredHelicoidNormalization s.axes.pitch_ne
  let Y := R ∘ s.position
  let X := coordinateToEuclidean ∘ Y
  obtain ⟨emb, regular, minimal⟩ := physical_frame_regular_minimal s.toOriginalSmoothHelicoid
  have proper : IsProperMap X :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph.isClosedEmbedding.comp
      emb).isProperMap
  obtain ⟨r, B, rp, _, disks⟩ := original_exterior_thin_closed_disks s hβ
  let K := X ⁻¹' closedBall 0 B
  refine ⟨K, K₀ / r, proper.isCompact_preimage (isCompact_closedBall _ _), div_nonneg hK rp.le, ?_⟩
  intro p away v
  have far : B ≤ ‖X p‖ := (lt_of_not_ge (fun h => away (mem_closedBall_zero_iff.mpr h))).le
  obtain ⟨c, _, n, _, unit, _, _, veryNear, _, transverse, openV, insideV, _, contained,
    edge, slab, disk⟩ := disks p far
  have hs := est s.carrier Y emb regular minimal _ c n r rp unit openV contained edge
    (fun q hq => transverse q (mem_sphere.mp (edge q hq))) disk
    (fun q hq => (slab q hq).1) p insideV veryNear
  exact minimal_disk_shape_operator_bound (regular p)
    ((chartAt ℂ p).map_source (mem_chart_source ℂ p)) (minimal p) (div_nonneg hK rp.le) hs v

/-- Direct consumption of the vertically normalized thin-slab estimate via
`original_exterior_vertical_thin_disks`. -/
theorem positional_end_curvature_from_vertical_thin_slab_estimate
    (vert : VerticalThinSlabEmbeddedMinimalDiskEstimate)
    (s : OriginalPositionallyAsymptoticHelicoid) :
    HasBoundedPhysicalEndCurvature s.toOriginalSmoothHelicoid :=
  positional_end_curvature_from_thin_slab_estimate (thin_slab_estimate_of_vertical vert) s

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thin_slab_estimate_of_vertical
#print axioms TwoAxisHelicoid.positional_end_curvature_from_thin_slab_estimate
#print axioms TwoAxisHelicoid.positional_end_curvature_from_vertical_thin_slab_estimate
