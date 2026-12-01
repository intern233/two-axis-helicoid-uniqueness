import TwoAxisHelicoid.FiniteOneEndGeometricPublication
import TwoAxisHelicoid.ExteriorOnePointPoleModel
import TwoAxisHelicoid.PlacedHelicoidFrame

namespace TwoAxisHelicoid
open Complex Set Filter Matrix Topology
open scoped Topology Manifold ContDiff

/-- The preconditions in Proposition 2.1, on the original real surface.
Completeness refers to the length metric induced by the given immersion. -/
structure CompleteOneEndMinimalEmbedding where
  carrier : Type
  [topology : TopologicalSpace carrier]
  [separated : T3Space carrier]
  [connected : ConnectedSpace carrier]
  [atlas : ChartedSpace ℂ carrier]
  [manifold : IsManifold 𝓘(ℝ,ℂ) ∞ carrier]
  position : carrier → Fin 3 → ℝ
  embedded : IsEmbedding position
  smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ position
  immersion : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) position x)
  finiteOneEnd : HasSinglePuncturedSurfaceTopology carrier
  nonplanar : ∀ (T : ℂ →L[ℝ] (Fin 3 → ℝ)), Function.Injective T → ∀ o, ¬range position ⊆ range (fun w => o+T w)
  minimal : ∀ x, coordinateMeanCurvature (position ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x)=0
  complete : ∃ (hs : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) 1 (coordinateToEuclidean ∘ position))
    (di : ∀ x, Function.Injective (mvfderiv 𝓘(ℝ,ℂ) (coordinateToEuclidean ∘ position) x)),
    letI := euclideanImmersionEMetricSpace (coordinateToEuclidean ∘ position) hs di
    CompleteSpace carrier

attribute [instance] CompleteOneEndMinimalEmbedding.topology CompleteOneEndMinimalEmbedding.separated
  CompleteOneEndMinimalEmbedding.connected CompleteOneEndMinimalEmbedding.atlas CompleteOneEndMinimalEmbedding.manifold

/-- The properness conclusion of Colding–Minicozzi, Corollary 0.13. -/
def FiniteOneEndProperness : Prop := ∀ s : CompleteOneEndMinimalEmbedding, IsProperMap s.position

/-- The nonplanar alternative of Meeks–Rosenberg, Theorem 0.1. -/
def FiniteOneEndDiskImage : Prop :=
  ∀ s : CompleteOneEndMinimalEmbedding, IsProperMap s.position → SimplyConnectedSpace s.carrier →
    ∃ (F : HelicoidSpatialFrame) (α : ℝ), α≠0 ∧ range (F.homeo ∘ s.position)=range (axisRuledHelicoid I α 0)

/-- Normalized exterior data in a rigid frame, on the isothermal atlas of
the given original surface. -/
def FiniteOneEndNormalizedExterior (s : CompleteOneEndMinimalEmbedding) : Prop :=
  ∃ S : ChartedSpace ℂ s.carrier, let _ := S
        IsManifold 𝓘(ℂ,ℂ) ω s.carrier ∧
        (∀ e∈atlas ℂ s.carrier, InducedIsothermalChart s.position e ∧ HarmonicImmersionChart s.position e) ∧
        ∃ (F : HelicoidSpatialFrame) (D : GeometricExteriorCoordinate (F.homeo ∘ s.position)), D.correction 0=0

/-- Both measured double poles and the regular form (2.4), on the
reciprocal of the same genuine height coordinate, after an actual
origin-fixing rotation. -/
def FiniteOneEndRotatedPoleFormula (s : CompleteOneEndMinimalEmbedding) : Prop :=
    IsClosedEmbedding s.position ∧
    ∃ S : ChartedSpace ℂ s.carrier, let _ := S
      IsManifold 𝓘(ℂ,ℂ) ω s.carrier ∧
      (∀ e∈atlas ℂ s.carrier, InducedIsothermalChart s.position e ∧ HarmonicImmersionChart s.position e) ∧
      ∃ L : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ), (∀ v w, L v ⬝ᵥ L w=v ⬝ᵥ w) ∧ LinearMap.det L.toLinearMap=1 ∧
        let X := fun x => L (s.position x)
        ∃ (D : GeometricExteriorCoordinate X) (P : GeometricDoublePoleEnd X), D.correction 0=0 ∧
          (∀ x, P.endChart.coord x=(D.chart x)⁻¹) ∧
          (let _ := compactifiedEndAtlas P.endChart
           IsManifold 𝓘(ℂ,ℂ) ω (OnePoint s.carrier) ∧
            ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some : s.carrier → OnePoint s.carrier)) ∧
          AnalyticAt ℂ (deriv D.correction) 0 ∧
          ∀ᶠ z in 𝓝[≠] (0:ℂ), immersionGaussLogDerivative (X ∘ P.endChart.coord.symm) z -
            I*(D.pitch:ℂ)*immersionComplexCoefficient (X ∘ P.endChart.coord.symm) z 2=deriv D.correction z

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.FiniteOneEndProperness
#print axioms TwoAxisHelicoid.FiniteOneEndRotatedPoleFormula
