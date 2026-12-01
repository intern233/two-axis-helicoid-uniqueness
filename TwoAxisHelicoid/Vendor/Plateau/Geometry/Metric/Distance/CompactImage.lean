/- Local adaptation, 2026-11-27: copied under Apache-2.0 from
qinz1yang/differential-geometry at 13c41a632efb8fbf93101c8a20f2a9214ab33240.
Import paths are relocated and autoImplicit=false is made explicit,
matching the upstream lakefile; mathematical namespaces and theorem
statements are retained. See SOURCE_MAP.json and
MODIFICATIONS.md at TwoAxisHelicoid/Vendor/Plateau. -/
import TwoAxisHelicoid.Vendor.Plateau.Topology.EMetricSpace.CompactImage
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.Distance.Basic
import TwoAxisHelicoid.Vendor.Plateau.External.CanonicalTopology.Topology.LoopSpace.Basic
import Mathlib.Geometry.Manifold.Riemannian.Basic

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open Set
open scoped ENNReal Manifold ContDiff

namespace DifferentialGeometry

open Bundle
open scoped Bundle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [RegularSpace M]

theorem exists_uniform_riemannianEDistOf_bound_of_compact_preconnected
    {A : Type*} [TopologicalSpace A] [CompactSpace A] [PreconnectedSpace A]
    (g : SmoothRiemannianMetric I M) (f : C(A, M)) (a : A) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ b : A,
      riemannianEDistOf g (f b) (f a) ≤ ENNReal.ofReal R := by
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := ∞)
    (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  exact EMetric.exists_uniform_edist_bound_of_compact_preconnected f.continuous a

theorem exists_uniform_riemannianEDistOf_bound_on_loop
    (g : SmoothRiemannianMetric I M) (γ : Topology.freeLoop M) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ θ : Topology.loopCircle,
      riemannianEDistOf g (γ θ) (γ 0) ≤ ENNReal.ofReal R :=
  exists_uniform_riemannianEDistOf_bound_of_compact_preconnected g γ 0

end DifferentialGeometry

end

end
