import TwoAxisHelicoid.TubeStableTiltGraph
import TwoAxisHelicoid.TubeChartTilt
import TwoAxisHelicoid.TubeLiftContinuation
import TwoAxisHelicoid.ConformalDomainRegularLocus

/-!
# R1′ step S1 on the F6 regular locus

At a point `p` of the regular locus of an F6 disk whose intrinsic `2R`-ball is compact and
whose tangent plane has vertical tilt `≤ κ`, the disk contains a horizontal graph over the
disk of radius `(R/C)·(ρ/16)` about the horizontal position of `p`. Its height has slope
`≤ 2K(κ, ρ)`. This is `stable_immersed_tilted_graph` applied to the stable minimal immersion
of the regular locus (`canonical_domain_regular_stable_immersion`), read in horizontal
coordinates (`horizontalComplexReference`). No slab, no embedding and no convex hull bound
are used.

`barrier_regular_locus_horizontal_tilted_sheet` adds what unique continuation needs at the
points of the section: vertical tilt `≤ 2K` and local injectivity of the horizontal
projection (when `2K < 1`).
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

local instance tubeRegularTiltLocallyCompact (N : TopologicalSpace.Opens ℂ) :
    LocallyCompactSpace N :=
  N.isOpen.locallyCompactSpace
local instance tubeRegularTiltSigmaCompact (N : TopologicalSpace.Opens ℂ) :
    SigmaCompactSpace N := by
  infer_instance

/-- The Cartesian immersion of the regular locus of a disk extension. -/
abbrev regularLocusCartesian {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (Q : ℂ → U) : barrierRegularLocus Q → Fin 3 → ℝ :=
  fun x => surfaceCartesianEquiv (Q x : EuclideanSpace ℝ (Fin 3))

section Domain

variable {δ : EuclideanSpace ℝ (Fin 3) → ℝ}
  (hδ : ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ,ℝ) ∞ δ)
  (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) (hU : ∀ x,x∈U ↔ 0<δ x)

/-- **R1′, S1 on the F6 regular locus (horizontal form).** -/
theorem barrier_regular_locus_horizontal_tilted_graph
    (flat : ∃ C ρ : ℝ,0<ρ ∧ ∀ x : EuclideanSpace ℝ (Fin 3),δ x=1 →
      ∀ w : EuclideanSpace ℝ (Fin 3),‖w‖≤ρ → 1-C*‖w‖^4≤δ (x+w))
    {γU : freeLoop U} (hγ : IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU)
    {q : C(closedDisk,U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q)
    (core : ∀ z∈closedBall (0:ℂ) 1,δ (Q z)=1)
    (harmonic : ∀ z∈ball (0:ℂ) 1,HarmonicAt (fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z)
    (p : barrierRegularLocus Q) {R : ℝ} (positive : 0<R)
    (compact : IsCompact {x : barrierRegularLocus Q |
      riemannianEDistOf (barrierRegularMetric hQ) p x≤ENNReal.ofReal (2*R)})
    {κ ρ : ℝ} (nonnegativeκ : 0 ≤ κ)
    (tiltP : ChartTilt (regularLocusCartesian Q) verticalUnit κ p)
    (positiveρ : 0 < ρ) (inside : ρ ≤ 1 / 4096)
    (tilt : κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ)) ≤ 1 / 2) :
    ∃ f : ℂ → barrierRegularLocus Q,
      f (spatialGraphProjection 0 1 (regularLocusCartesian Q p)) = p ∧
      ∀ z ∈ ball (spatialGraphProjection 0 1 (regularLocusCartesian Q p))
          (R / universalStableCurvatureConstant * (ρ / 16)),
        riemannianEDistOf (barrierRegularMetric hQ) p (f z) ≤ ENNReal.ofReal R ∧
        spatialGraphProjection 0 1 (regularLocusCartesian Q (f z)) = z ∧
        ContinuousAt f z ∧
        ContDiffAt ℝ ∞ (fun w => regularLocusCartesian Q (f w)) z ∧
        ∀ v, |fderiv ℝ (fun w => regularLocusCartesian Q (f w) 2) z v| ≤
          2 * (κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ))) * ‖v‖ := by
  have _ := (barrier_regular_locus_data hδ U hU hγ hq hQ harmonic).2.1
  let N := barrierRegularLocus Q
  let g := barrierRegularMetric hQ
  let Y : N → Fin 3 → ℝ := regularLocusCartesian Q
  obtain ⟨smooth,isometric,reg,minimal,nonpositive,stable⟩ :=
    canonical_domain_regular_stable_immersion hδ U hU flat hq hQ core harmonic N
      (barrierRegularLocus_inside Q) (barrierRegularLocus_regular Q)
  have smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y := smooth
  have isometricY (x : N) (a b : TangentSpace 𝓘(ℝ,ℂ) x) :
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x a)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x b)=
        g.inner x a b := isometric x a b
  have regY : ∀ x,RegularImmersionChart Y (chartAt ℂ x) := reg
  have minimalY : ∀ x,coordinateMeanCurvature (Y ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x)=0 :=
    minimal
  obtain ⟨f', center, graph⟩ := stable_immersed_tilted_graph g smoothY isometricY regY minimalY
    nonpositive stable p positive compact cartesian_vertical_physical_unit nonnegativeκ tiltP
    positiveρ inside tilt
  let H := horizontalComplexReference
  set c := spatialGraphProjection 0 1 (Y p) with hc
  let T : ℂ → normalReferencePlane verticalUnit := fun w => H (w - c)
  refine ⟨fun w => f' (T w), ?_, ?_⟩
  · change f' (H (c - c)) = p
    rw [sub_self, map_zero]
    exact center
  intro z hz
  have hu : T z ∈ ball (0 : normalReferencePlane verticalUnit)
      (R / universalStableCurvatureConstant * (ρ / 16)) := by
    rw [mem_ball_zero_iff]
    change ‖H (z - c)‖ < _
    rw [H.norm_map, ← dist_eq_norm]
    exact hz
  obtain ⟨distance, right, smoothSection, smoothGraph, -, slope⟩ := graph (T z) hu
  have projected : spatialGraphProjection 0 1 (Y (f' (T z))) = z := by
    have equal := (horizontal_reference_projection_eq (Y (f' (T z)) - Y p)).symm.trans right
    have injected : spatialGraphProjection 0 1 (Y (f' (T z)) - Y p) = z - c :=
      H.injective equal
    rw [map_sub] at injected
    linear_combination injected + hc
  have continuousT : Continuous T := H.continuous.comp (continuous_sub_right c)
  have smoothT : ContDiffAt ℝ ∞ T z :=
    (H.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
  have composite : ContDiffAt ℝ ∞ (fun w => coordinateToEuclidean (Y (f' (T w)))) z :=
    smoothGraph.comp z smoothT
  have back : (fun w => Y (f' (T w))) =
      fun w => surfaceCartesianEquiv (coordinateToEuclidean (Y (f' (T w)))) := by
    funext w
    rw [surfaceCartesian_toEuclidean]
  refine ⟨distance, projected,
    ContinuousAt.comp (g := f') (f := T) smoothSection.continuousAt continuousT.continuousAt,
    ?_, ?_⟩
  · change ContDiffAt ℝ ∞ (fun w => Y (f' (T w))) z
    rw [back]
    exact surfaceCartesianEquiv.contDiff.contDiffAt.comp z composite
  · let G := fun w => coordinateToEuclidean (Y (f' w))
    let proj2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2
    let S : SurfaceEuclideanSpace →L[ℝ] (Fin 3 → ℝ) := surfaceCartesianEquiv.toContinuousLinearMap
    have heightEq : (fun w => Y (f' (T w)) 2) = fun w => proj2 (S (G (T w))) := by
      funext w
      change Y (f' (T w)) 2 = (surfaceCartesianEquiv (coordinateToEuclidean (Y (f' (T w))))) 2
      rw [surfaceCartesian_toEuclidean]
    have hT : HasFDerivAt T H.toContinuousLinearMap z := by
      have base := H.toContinuousLinearMap.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const c)
      rw [ContinuousLinearMap.comp_id] at base
      exact base
    have hG : HasFDerivAt G (fderiv ℝ G (T z)) (T z) :=
      (smoothGraph.differentiableAt (by simp)).hasFDerivAt
    have hAll : HasFDerivAt (fun w => proj2 (S (G (T w))))
        ((proj2.comp S).comp ((fderiv ℝ G (T z)).comp H.toContinuousLinearMap)) z :=
      (proj2.comp S).hasFDerivAt.comp z (hG.comp z hT)
    intro v
    change |fderiv ℝ (fun w => Y (f' (T w)) 2) z v| ≤ _
    rw [heightEq, hAll.fderiv]
    have value : ((proj2.comp S).comp ((fderiv ℝ G (T z)).comp H.toContinuousLinearMap)) v =
        ⟪fderiv ℝ G (T z) (H v), verticalUnit⟫ := by
      change (surfaceCartesianEquiv (fderiv ℝ G (T z) (H v))) 2 = _
      rw [← cartesian_vertical_physical_inner (surfaceCartesianEquiv (fderiv ℝ G (T z) (H v))),
        surfaceEuclidean_toCartesian]
    rw [value]
    have bound := slope (H v)
    rwa [H.norm_map] at bound

/-- **R1′, S1 on the F6 regular locus, with the data for unique continuation.** -/
theorem barrier_regular_locus_horizontal_tilted_sheet
    (flat : ∃ C ρ : ℝ,0<ρ ∧ ∀ x : EuclideanSpace ℝ (Fin 3),δ x=1 →
      ∀ w : EuclideanSpace ℝ (Fin 3),‖w‖≤ρ → 1-C*‖w‖^4≤δ (x+w))
    {γU : freeLoop U} (hγ : IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γU)
    {q : C(closedDisk,U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric
      (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q)
    (core : ∀ z∈closedBall (0:ℂ) 1,δ (Q z)=1)
    (harmonic : ∀ z∈ball (0:ℂ) 1,HarmonicAt (fun w => (Q w : EuclideanSpace ℝ (Fin 3))) z)
    (p : barrierRegularLocus Q) {R : ℝ} (positive : 0<R)
    (compact : IsCompact {x : barrierRegularLocus Q |
      riemannianEDistOf (barrierRegularMetric hQ) p x≤ENNReal.ofReal (2*R)})
    {κ ρ : ℝ} (nonnegativeκ : 0 ≤ κ)
    (tiltP : ChartTilt (regularLocusCartesian Q) verticalUnit κ p)
    (positiveρ : 0 < ρ) (inside : ρ ≤ 1 / 4096)
    (tilt : κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ)) ≤ 1 / 2)
    (transverse : 2 * (κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ))) < 1) :
    ∃ f : ℂ → barrierRegularLocus Q,
      f (spatialGraphProjection 0 1 (regularLocusCartesian Q p)) = p ∧
      ∀ z ∈ ball (spatialGraphProjection 0 1 (regularLocusCartesian Q p))
          (R / universalStableCurvatureConstant * (ρ / 16)),
        riemannianEDistOf (barrierRegularMetric hQ) p (f z) ≤ ENNReal.ofReal R ∧
        spatialGraphProjection 0 1 (regularLocusCartesian Q (f z)) = z ∧
        ContinuousAt f z ∧
        ContDiffAt ℝ ∞ (fun w => regularLocusCartesian Q (f w)) z ∧
        (∀ v, |fderiv ℝ (fun w => regularLocusCartesian Q (f w) 2) z v| ≤
          2 * (κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ))) * ‖v‖) ∧
        ChartTilt (regularLocusCartesian Q) verticalUnit
          (2 * (κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ)))) (f z) ∧
        LocallyInjectiveAt (fun y => spatialGraphProjection 0 1 (regularLocusCartesian Q y))
          (f z) := by
  obtain ⟨f, center, graph⟩ := barrier_regular_locus_horizontal_tilted_graph hδ U hU flat hγ hq
    hQ core harmonic p positive compact nonnegativeκ tiltP positiveρ inside tilt
  refine ⟨f, center, ?_⟩
  intro z hz
  obtain ⟨distance, projected, continuousF, smoothF, slope⟩ := graph z hz
  obtain ⟨_, _, reg, _, _, _⟩ :=
    canonical_domain_regular_stable_immersion hδ U hU flat hq hQ core harmonic
      (barrierRegularLocus Q) (barrierRegularLocus_inside Q) (barrierRegularLocus_regular Q)
  have regY : ∀ x, RegularImmersionChart (regularLocusCartesian Q) (chartAt ℂ x) := reg
  have nonnegativeK : 0 ≤ 2 * (κ * (1 + 6 ^ 2) + 2 * ((2 * 6 + 1) * (2 * 6 / (1 / 4096) * ρ))) := by
    positivity
  have near : ∀ᶠ w in 𝓝 z, spatialGraphProjection 0 1 (regularLocusCartesian Q (f w)) = w := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (graph w hw).2.1
  have tiltZ := chart_tilt_of_horizontal_section regY continuousF smoothF near nonnegativeK slope
  exact ⟨distance, projected, continuousF, smoothF, slope, tiltZ,
    horizontal_locally_injective_of_chart_tilt regY transverse tiltZ⟩

end Domain

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.barrier_regular_locus_horizontal_tilted_graph
#print axioms TwoAxisHelicoid.barrier_regular_locus_horizontal_tilted_sheet
