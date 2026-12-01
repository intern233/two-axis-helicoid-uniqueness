/- Local adaptation, 2026-11-27: copied under Apache-2.0 from
qinz1yang/differential-geometry at 13c41a632efb8fbf93101c8a20f2a9214ab33240.
Import paths are relocated and autoImplicit=false is made explicit,
matching the upstream lakefile; mathematical namespaces and theorem
statements are retained. See SOURCE_MAP.json and
MODIFICATIONS.md at TwoAxisHelicoid/Vendor/Plateau. -/
import TwoAxisHelicoid.Vendor.Plateau.Analysis.Sobolev.Euclidean.WitnessCongruence
import TwoAxisHelicoid.Vendor.Plateau.External.DeGiorgi.BallExtension.RoughInput

set_option autoImplicit false

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} [NeZero d] {ι : Type*}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "F" => EuclideanSpace ℝ ι

theorem exists_weak_extension_of_memW01p_sub
    {Ω U : Set E} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {w q : E → F} (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) Ω)
    (hqw : ∀ i, DeGiorgi.MemW01p 2 (fun x => q x i - w x i) U) :
    ∃ (v : E → F), Nonempty (∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) Ω) ∧
      EqOn v q U ∧ EqOn v w Uᶜ := by
  classical
  have hz (i : ι) : DeGiorgi.MemW01p 2 (U.indicator (fun x => q x i - w x i)) univ := by
    simpa only [ENNReal.ofReal_ofNat] using
      DeGiorgi.zeroExtend_memW01p_p hU (by norm_num : (1 : ℝ) < 2)
        (by simpa only [ENNReal.ofReal_ofNat] using hqw i)
  let hd (i : ι) := DeGiorgi.MemW1p.someWitness (hz i).memW1p
  let v : E → F := fun x => WithLp.toLp 2 fun i =>
    w x i + U.indicator (fun y => q y i - w y i) x
  let hv (i : ι) : DeGiorgi.MemW1pWitness 2 (fun x => v x i) Ω :=
    (hw i).add (DeGiorgi.MemW1pWitness.restrict hΩ (subset_univ _) (hd i))
  refine ⟨v, ⟨hv⟩, ?_, ?_⟩
  · intro x hx
    ext i
    change w x i + U.indicator (fun y => q y i - w y i) x = q x i
    rw [indicator_of_mem hx]
    ring
  · intro x hx
    ext i
    change w x i + U.indicator (fun y => q y i - w y i) x = w x i
    rw [indicator_of_notMem hx, add_zero]

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end
