/- Local adaptation, 2026-11-27: copied under Apache-2.0 from
qinz1yang/differential-geometry at 13c41a632efb8fbf93101c8a20f2a9214ab33240.
Import paths are relocated and autoImplicit=false is made explicit,
matching the upstream lakefile; mathematical namespaces and theorem
statements are retained. See SOURCE_MAP.json and
MODIFICATIONS.md at TwoAxisHelicoid/Vendor/Plateau. -/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Lipschitz

set_option autoImplicit false

noncomputable section

open Set

open scoped NNReal

namespace LipschitzOnWith

variable {X F : Type*} [PseudoMetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

theorem exists_lipschitz_extension {f : X → F} {s : Set X} {K : ℝ≥0}
    (hf : LipschitzOnWith K f s) :
    ∃ (g : X → F) (L : ℝ≥0), LipschitzWith L g ∧ EqOn f g s := by
  let e : F ≃L[ℝ] (Fin (Module.finrank ℝ F) → ℝ) := (Module.finBasis ℝ F).equivFunL
  obtain ⟨g, hg, hfg⟩ :=
    (e.toContinuousLinearMap.lipschitzWith.comp_lipschitzOnWith hf).extend_pi
  refine ⟨e.symm ∘ g, _, e.symm.toContinuousLinearMap.lipschitzWith.comp hg, ?_⟩
  intro x hx
  exact (e.symm_apply_apply (f x)).symm.trans (congrArg e.symm (hfg hx))

end LipschitzOnWith

end
