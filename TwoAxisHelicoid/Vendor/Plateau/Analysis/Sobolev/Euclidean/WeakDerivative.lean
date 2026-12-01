/- Local adaptation, 2026-11-27: copied under Apache-2.0 from
qinz1yang/differential-geometry at 13c41a632efb8fbf93101c8a20f2a9214ab33240.
Import paths are relocated and autoImplicit=false is made explicit,
matching the upstream lakefile; mathematical namespaces and theorem
statements are retained. See SOURCE_MAP.json and
MODIFICATIONS.md at TwoAxisHelicoid/Vendor/Plateau. -/
import TwoAxisHelicoid.Vendor.Plateau.External.DeGiorgi.SobolevSpace.WeakDerivatives
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Integration.Integral.LocalIntegrationByParts

set_option autoImplicit false

noncomputable section

open MeasureTheory Set

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem hasWeakPartialDeriv_of_contDiffOn
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ}
    (hf : ContDiffOn ℝ 1 f Ω) (i : Fin d) :
    DeGiorgi.HasWeakPartialDeriv i
      (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) f Ω := by
  intro φ hφ hφc hφs
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_contDiffOn hΩ hf
    (hφ.of_le (by simp)) hφc hφs (EuclideanSpace.single i 1)

end DifferentialGeometry.Analysis.Sobolev.Euclidean
