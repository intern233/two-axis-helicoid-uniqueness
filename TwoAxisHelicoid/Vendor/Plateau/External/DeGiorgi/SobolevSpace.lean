/- Local adaptation, 2026-11-27: copied under Apache-2.0 from
qinz1yang/differential-geometry at 13c41a632efb8fbf93101c8a20f2a9214ab33240.
Import paths are relocated and autoImplicit=false is made explicit,
matching the upstream lakefile; mathematical namespaces and theorem
statements are retained. See SOURCE_MAP.json and
MODIFICATIONS.md at TwoAxisHelicoid/Vendor/Plateau. -/
-- Modified 2026-04-28: updated internal import paths for project namespace
import TwoAxisHelicoid.Vendor.Plateau.External.DeGiorgi.SobolevSpace.WeakDerivatives
import TwoAxisHelicoid.Vendor.Plateau.External.DeGiorgi.SobolevSpace.Witnesses
import TwoAxisHelicoid.Vendor.Plateau.External.DeGiorgi.SobolevSpace.Approximation
import TwoAxisHelicoid.Vendor.Plateau.External.DeGiorgi.SobolevSpace.PositivePartPrelude

set_option autoImplicit false

/-!
# Chapter 02: Sobolev Infrastructure

Public facade for the Sobolev weak-derivative, witness, and approximation
layers.
-/
