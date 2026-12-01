/- Local adaptation, 2026-11-27: copied under Apache-2.0 from
qinz1yang/differential-geometry at 13c41a632efb8fbf93101c8a20f2a9214ab33240.
Import paths are relocated and autoImplicit=false is made explicit,
matching the upstream lakefile; mathematical namespaces and theorem
statements are retained. See SOURCE_MAP.json and
MODIFICATIONS.md at TwoAxisHelicoid/Vendor/Plateau. -/
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Metric.NeighborhoodRetraction
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Calculus.Compactness.Lipschitz
import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.AddCircle.Circle
import TwoAxisHelicoid.Vendor.Plateau.Topology.LoopSpace.CircleMetric
import Mathlib.Topology.MetricSpace.Antilipschitz

set_option autoImplicit false

noncomputable section

open Manifold Set
open scoped Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry.Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_antilipschitzWith_of_smooth_loop_embedding [FiniteDimensional ℝ F]
    {Γ : loopCircle → F} (hΓ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ Γ)
    (hemb : _root_.Topology.IsEmbedding Γ)
    (himm : ∀ θ, Function.Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) Γ θ)) :
    ∃ L : ℝ≥0, AntilipschitzWith L Γ := by
  obtain ⟨r, U, hU, hΓU, hr, hleft⟩ :=
    DifferentialGeometry.Geometry.exists_smooth_neighborhood_retraction hΓ hemb himm
  let e : loopCircle → ℂ := fun θ => (AddCircle.diffeomorphCircle θ : ℂ)
  have he : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ e := by
    let : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
    exact (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp
      AddCircle.diffeomorphCircle.contMDiff
  have hc : ContDiffOn ℝ 1 (e ∘ r) U :=
    (he.comp_contMDiffOn hr).contDiffOn.of_le (by simp)
  obtain ⟨L, hL⟩ := hc.exists_lipschitzOnWith_of_isCompact hU
    (isCompact_range hΓ.continuous) hΓU
  have hparam (x y : loopCircle) : dist x y ≤ dist (e x) (e y) := by
    have h := circle_parameter_lipschitz.dist_le_mul
      (AddCircle.diffeomorphCircle x) (AddCircle.diffeomorphCircle y)
    have hi (θ : loopCircle) :
        (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm
          (AddCircle.diffeomorphCircle θ) = θ :=
      (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm_apply_apply θ
    have hd : dist (AddCircle.diffeomorphCircle x) (AddCircle.diffeomorphCircle y) =
        dist (e x) (e y) := rfl
    simpa only [hi, NNReal.coe_one, one_mul, hd] using h
  refine ⟨L, AntilipschitzWith.of_le_mul_dist fun x y => ?_⟩
  apply (hparam x y).trans
  have h := hL.dist_le_mul (Γ x) (mem_range_self x) (Γ y) (mem_range_self y)
  simpa only [Function.comp_apply, hleft] using h

end DifferentialGeometry.Topology

end
