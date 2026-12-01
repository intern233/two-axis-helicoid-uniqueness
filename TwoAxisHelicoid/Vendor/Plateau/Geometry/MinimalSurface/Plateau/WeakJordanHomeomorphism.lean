/- Local adaptation, 2026-11-27: copied under Apache-2.0 from
qinz1yang/differential-geometry at 13c41a632efb8fbf93101c8a20f2a9214ab33240.
Import paths are relocated and autoImplicit=false is made explicit,
matching the upstream lakefile; mathematical namespaces and theorem
statements are retained. See SOURCE_MAP.json and
MODIFICATIONS.md at TwoAxisHelicoid/Vendor/Plateau. -/
import TwoAxisHelicoid.Vendor.Plateau.Geometry.MinimalSurface.Plateau.MorreyDisk
import TwoAxisHelicoid.Vendor.Plateau.Topology.LoopSpace.HomeomorphismOrientation

set_option autoImplicit false

section

noncomputable section

open DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry

theorem isWeaklyMonotoneOnce_homeomorph (e : loopCircle ≃ₜ loopCircle) :
    IsWeaklyMonotoneOnce (⟨e, e.continuous⟩ : C(loopCircle, loopCircle)) := by
  rcases circleHomeomorph_affineLift_or_neg e with ⟨F, hp, hm, he⟩ | ⟨F, hp, hm, he⟩
  · refine ⟨F, F.continuous, ?_, Or.inl ⟨hm.monotone, hp⟩⟩
    intro t
    exact (he (t : loopCircle)).symm
  · refine ⟨fun t => -F t, F.continuous.neg, ?_, Or.inr ⟨hm.monotone.neg, ?_⟩⟩
    · intro t
      change ((-F t : ℝ) : loopCircle) = e (t : loopCircle)
      rw [QuotientAddGroup.mk_neg, he, affineCircleMap_coe]
    · intro t
      change -F (t + 1) = -F t - 1
      rw [hp]
      ring

end DifferentialGeometry.Geometry

end

end
