/- Local adaptation, 2026-11-27: copied under Apache-2.0 from
qinz1yang/differential-geometry at 13c41a632efb8fbf93101c8a20f2a9214ab33240.
Import paths are relocated and autoImplicit=false is made explicit,
matching the upstream lakefile; mathematical namespaces and theorem
statements are retained. See SOURCE_MAP.json and
MODIFICATIONS.md at TwoAxisHelicoid/Vendor/Plateau. -/
import TwoAxisHelicoid.Vendor.Plateau.External.DeGiorgi.SobolevSpace.Witnesses
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Sobolev.Euclidean.WeakDerivative.Basic

set_option autoImplicit false

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace DeGiorgi

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

def MemW1pWitness.congr
    {p : ℝ≥0∞} {Ω : Set V} {u v : V → ℝ}
    (hu : MemW1pWitness p u Ω) (huv : u =ᵐ[volume.restrict Ω] v) :
    MemW1pWitness p v Ω where
  memLp := MemLp.ae_eq huv hu.memLp
  weakGrad := hu.weakGrad
  weakGrad_component_memLp := hu.weakGrad_component_memLp
  isWeakGrad := fun j => (hu.isWeakGrad j).congr_ae huv Filter.EventuallyEq.rfl

theorem MemW1pWitness.congr_weakGrad
    {p : ℝ≥0∞} {Ω : Set V} {u v : V → ℝ}
    (hu : MemW1pWitness p u Ω) (huv : u =ᵐ[volume.restrict Ω] v) :
    (hu.congr huv).weakGrad = hu.weakGrad := rfl

end DeGiorgi
