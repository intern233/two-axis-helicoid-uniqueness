/- Local adaptation, 2026-11-27: copied under Apache-2.0 from
qinz1yang/differential-geometry at 13c41a632efb8fbf93101c8a20f2a9214ab33240.
Import paths are relocated and autoImplicit=false is made explicit,
matching the upstream lakefile; mathematical namespaces and theorem
statements are retained. See SOURCE_MAP.json and
MODIFICATIONS.md at TwoAxisHelicoid/Vendor/Plateau. -/
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Integration.PolarAnnulus
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.MeasureTheory.Group.Measure

set_option autoImplicit false

noncomputable section

open Set MeasureTheory

namespace DifferentialGeometry.Analysis

theorem integral_annulus_eq_circleMap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) (c : ℂ) {r R : ℝ} (hr : 0 < r) :
    (∫ z in {z : ℂ | dist z c ∈ Icc r R}, f z) =
      ∫ p in Icc (r, -Real.pi) (R, Real.pi), p.1 • f (circleMap c p.1 p.2) := by
  calc
    _ = ∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, f (c + z) := by
      have h := (measurePreserving_add_left (volume : Measure ℂ) c).setIntegral_preimage_emb
        (MeasurableEquiv.addLeft c).measurableEmbedding f {z : ℂ | dist z c ∈ Icc r R}
      simpa only [preimage_ofPred_eq, dist_eq_norm, add_sub_cancel_left] using h.symm
    _ = ∫ p in Icc (r, -Real.pi) (R, Real.pi),
        p.1 • f (c + Complex.polarCoord.symm p) := integral_annulus_eq_polar _ hr
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro p hp
      simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]

end DifferentialGeometry.Analysis

end
