/- Local adaptation, 2026-11-27: Apache-2.0 source from
qinz1yang/differential-geometry at 13c41a632efb8fbf93101c8a20f2a9214ab33240.
Imports are relocated and autoImplicit=false is explicit. Mathematical
namespaces and theorem statements are retained. See SOURCE_MAP.json
and MODIFICATIONS.md in TwoAxisHelicoid/Vendor/Plateau. -/
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Connection.LeviCivita.Defs
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Connection.LeviCivita.Characterization.Torsion

set_option autoImplicit false


namespace DifferentialGeometry
namespace Geometry
namespace Connection

open Bundle Manifold Set
open scoped Manifold Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem leviCivitaConnectionOfMetric_apply_eq_leviCivita
    (g : SmoothRiemannianMetric I M)
    {σ : Π x : M, TangentSpace I x} {x : M} (hσ : MDiffAt (T% σ) x)
    (v : TangentSpace I x) :
    (leviCivitaConnectionOfMetric (I := I) g).toFun σ x v
      = (LeviCivita (I := I) g).toFun σ x v := by
  refine LeviCivita_unique g (leviCivitaConnectionOfMetric (I := I) g) ?_ ?_ hσ v
  · funext y
    exact (leviCivitaConnectionOfMetric_isLeviCivita (I := I) g).2 y
  · exact leviCivitaConnectionOfMetric_isMetricCompatible (I := I) g

end Connection
end Geometry
end DifferentialGeometry
