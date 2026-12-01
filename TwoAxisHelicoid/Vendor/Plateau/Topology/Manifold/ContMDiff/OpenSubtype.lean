/- Local adaptation, 2026-11-27: copied under Apache-2.0 from
qinz1yang/differential-geometry at 13c41a632efb8fbf93101c8a20f2a9214ab33240.
Import paths are relocated and autoImplicit=false is made explicit,
matching the upstream lakefile; mathematical namespaces and theorem
statements are retained. See SOURCE_MAP.json and
MODIFICATIONS.md at TwoAxisHelicoid/Vendor/Plateau. -/
import Mathlib.Geometry.Manifold.ContMDiff.Basic

set_option autoImplicit false

open Set Function Manifold TopologicalSpace
open scoped ContDiff
set_option autoImplicit false
namespace DifferentialGeometry.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {F G N : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace G] [TopologicalSpace N] [ChartedSpace G N]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G} {n : ℕ∞ω}


theorem contMDiffWithinAt_subtypeVal_comp_iff (U : Opens N) (f : M → U) (s : Set M) (x : M) :
    ContMDiffWithinAt I J n (Subtype.val ∘ f) s x ↔ ContMDiffWithinAt I J n f s x :=
  ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..


theorem contMDiffAt_subtypeVal_comp_iff (U : Opens N) (f : M → U) (x : M) :
    ContMDiffAt I J n (Subtype.val ∘ f) x ↔ ContMDiffAt I J n f x :=
  contMDiffWithinAt_subtypeVal_comp_iff U f univ x


theorem contMDiffOn_subtypeVal_comp_iff (U : Opens N) (f : M → U) (s : Set M) :
    ContMDiffOn I J n (Subtype.val ∘ f) s ↔ ContMDiffOn I J n f s := by
  simp only [ContMDiffOn, contMDiffWithinAt_subtypeVal_comp_iff]


theorem contMDiff_subtypeVal_comp_iff (U : Opens N) (f : M → U) :
    ContMDiff I J n (Subtype.val ∘ f) ↔ ContMDiff I J n f := by
  simp only [ContMDiff, contMDiffAt_subtypeVal_comp_iff]

end DifferentialGeometry.Manifold
