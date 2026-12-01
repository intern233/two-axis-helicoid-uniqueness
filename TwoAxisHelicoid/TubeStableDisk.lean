import TwoAxisHelicoid.TubeCornerSurface
import TwoAxisHelicoid.ConformalDomainIntrinsicStability
import TwoAxisHelicoid.ConformalDomainRegularLocus
import TwoAxisHelicoid.ConformalDomainCompetitor

/-!
The F6 application interface: a region barrier, a smooth embedded loop in its
flat core and a smooth spanning disk in its positivity region give a stable
Morrey disk of the conformal domain metric lying in the core (hence in
`Ω ∩ B`), harmonic and conformal inside, with the thin-slab graph conclusion
when the loop lies in a slab.

This composes `IsTubeRegionBarrier` (`TubeRegionSurface`, `TubeCornerSurface`)
with `canonical_domain_barrier_intrinsic_stable_disk`
(`ConformalDomainIntrinsicStability`), `barrier_regular_locus_thin_component_graph`
(`ConformalDomainRegularLocus`) and `spanningDiskCompetitors_nonempty_of_smoothDiskExtension`
(`ConformalDomainCompetitor`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Manifold Bundle MeasureTheory Topology InnerProductSpace Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Topology ContDiff Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

variable {S Ω : Set 𝔼} {x₀ : 𝔼} {R c : ℝ} {δ : 𝔼 → ℝ}

/-- The positivity region of a region barrier. -/
def IsTubeRegionBarrier.positive (h : IsTubeRegionBarrier S Ω x₀ R c δ) :
    TopologicalSpace.Opens 𝔼 :=
  ⟨{x | 0<δ x},isOpen_lt continuous_const h.contDiff.continuous⟩

theorem IsTubeRegionBarrier.mem_positive (h : IsTubeRegionBarrier S Ω x₀ R c δ) (x : 𝔼) :
    x∈h.positive ↔ 0<δ x := Iff.rfl

/-- A stable Morrey disk spanning a smooth embedded loop in the flat core. -/
theorem IsTubeRegionBarrier.stable_disk (h : IsTubeRegionBarrier S Ω x₀ R c δ)
    (γU : freeLoop h.positive) (hγ : IsSmoothEmbeddedLoop (E := 𝔼) γU)
    (onCore : ∀ θ,δ (γU θ)=1) {v : C(closedDisk,h.positive)} {V : ℂ → h.positive}
    (extension : SmoothDiskExtension (E := 𝔼) v V) (trace : diskTrace v=γU) :
    ∃ (q : C(closedDisk,h.positive)) (Q : ℂ → h.positive),
      IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth h.positive
        h.mem_positive) γU q ∧
      ∃ _ : SmoothDiskExtension (E := 𝔼) q Q,
        (∀ z∈closedBall (0:ℂ) 1,δ (Q z)=1) ∧
        (∀ z∈ball (0:ℂ) 1,HarmonicAt (fun w => (Q w : 𝔼)) z) ∧
        ∀ z∈closedBall (0:ℂ) 1,(Q z : 𝔼)∈Ω∩ball x₀ R := by
  obtain ⟨q,Q,hq,hQ,core,harmonic,_,_⟩ := canonical_domain_barrier_intrinsic_stable_disk
    h.smooth h.positive h.mem_positive h.compact h.atMostOne h.collar h.meanConvex h.flat γU hγ
    onCore (spanningDiskCompetitors_nonempty_of_smoothDiskExtension _ extension trace)
  refine ⟨q,Q,hq,hQ,core,harmonic,fun z hz => h.support ?_⟩
  show 0<δ (Q z)
  rw [core z hz]
  exact one_pos

/-- The thin-slab graph conclusion for the stable disk of a loop in a slab. -/
theorem IsTubeRegionBarrier.stable_disk_thin_graph (h : IsTubeRegionBarrier S Ω x₀ R c δ)
    (γU : freeLoop h.positive) (hγ : IsSmoothEmbeddedLoop (E := 𝔼) γU)
    (onCore : ∀ θ,δ (γU θ)=1) {v : C(closedDisk,h.positive)} {V : ℂ → h.positive}
    (extension : SmoothDiskExtension (E := 𝔼) v V) (trace : diskTrace v=γU)
    {N : SurfaceEuclideanSpace} (unit : ‖N‖=1) (o : 𝔼) {t : ℝ} (positiveT : 0<t)
    (boundary : ∀ θ,|⟪N,(γU θ : 𝔼)-o⟫| ≤ t) :
    ∃ (q : C(closedDisk,h.positive)) (Q : ℂ → h.positive)
      (_ : IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth
        h.positive h.mem_positive) γU q) (hQ : SmoothDiskExtension (E := 𝔼) q Q),
      (∀ z∈closedBall (0:ℂ) 1,(Q z : 𝔼)∈Ω∩ball x₀ R) ∧
      ∀ (p : barrierRegularLocus Q) {ρ : ℝ},0<ρ →
        IsCompact {x : barrierRegularLocus Q |
          riemannianEDistOf (barrierRegularMetric hQ) p x≤ENNReal.ofReal (2*ρ)} →
        2*t ≤ ρ/(393216*universalStableCurvatureConstant) →
        ∃ f : normalReferencePlane N → barrierRegularLocus Q,f 0=p ∧
          IsEmbedding (fun w : ball (0:normalReferencePlane N)
              (ρ/(131072*universalStableCurvatureConstant)) => (Q (f w) : 𝔼)) ∧
          connectedComponentIn {x : barrierRegularLocus Q | dist (Q x : 𝔼)
              (Q p : 𝔼)<ρ/(524288*universalStableCurvatureConstant)} p ⊆
            f '' ball (0:normalReferencePlane N) (ρ/(262144*universalStableCurvatureConstant)) := by
  obtain ⟨q,Q,hq,hQ,core,harmonic,_,_⟩ := canonical_domain_barrier_intrinsic_stable_disk
    h.smooth h.positive h.mem_positive h.compact h.atMostOne h.collar h.meanConvex h.flat γU hγ
    onCore (spanningDiskCompetitors_nonempty_of_smoothDiskExtension _ extension trace)
  refine ⟨q,Q,hq,hQ,fun z hz => h.support (by show 0<δ (Q z); rw [core z hz]; exact one_pos),?_⟩
  intro p ρ positive compact thin
  exact barrier_regular_locus_thin_component_graph h.smooth h.positive h.mem_positive h.flat hγ hq
    hQ core harmonic p positive compact unit o positiveT boundary thin

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.IsTubeRegionBarrier.stable_disk
#print axioms TwoAxisHelicoid.IsTubeRegionBarrier.stable_disk_thin_graph
