/- Local adaptation, 2026-11-27: copied under Apache-2.0 from
qinz1yang/differential-geometry at 13c41a632efb8fbf93101c8a20f2a9214ab33240.
Import paths are relocated and autoImplicit=false is made explicit,
matching the upstream lakefile; mathematical namespaces and theorem
statements are retained. See SOURCE_MAP.json and
MODIFICATIONS.md at TwoAxisHelicoid/Vendor/Plateau. -/
-- Modified 2026-04-28: updated internal import paths for project namespace
-- Modified 2026-05-16: style-warning cleanup
import TwoAxisHelicoid.Vendor.Plateau.External.DeGiorgi.BallExtension.SmoothApproximation

set_option autoImplicit false

/-!
# Chapter 02: Ball Extension

This file collects the main extension estimates built from the core, geometry,
rough-input, and smooth-approximation layers.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

-- === Main extension estimates ===
-- Pre-compiled in the geometry file where PiLp instance synthesis is already resolved.


end DeGiorgi
