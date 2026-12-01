import TwoAxisHelicoid.CatenoidSublevelSpatialBound
import TwoAxisHelicoid.ContinuousSlabCatenoidLevel
import TwoAxisHelicoid.Vendor.Schoenflies.Curve
import Mathlib.Topology.Compactness.Compact

namespace TwoAxisHelicoid
open Complex Set Topology

/-- A compact patch whose boundary is outside a physical ball has a
compact inverse image of that ball in a plane parametrization of its
interior. No properness of the full open plane parametrization is
assumed. -/
theorem compact_plane_patch_inner_preimage {M : Type*}
    [TopologicalSpace M] [T2Space M] {K : Set M} (compactK : IsCompact K)
    {χ : Schoenflies.Plane → M} (parameter : IsOpenEmbedding χ)
    (image : range χ=interior K) {d : M → ℝ} (continuousD : Continuous d)
    {R : ℝ} (edge : ∀ q∈frontier K, R<d q) :
    IsCompact {q : Schoenflies.Plane | d (χ q)≤R} := by
  let L := K∩{q | d q≤R}
  have compactL : IsCompact L := compactK.of_isClosed_subset
    (compactK.isClosed.inter (isClosed_le continuousD continuous_const)) inter_subset_left
  have inImage : L⊆range χ := by
    intro q hq
    rw [image]
    by_contra outside
    exact (edge q ⟨subset_closure hq.1,outside⟩).not_ge hq.2
  have imageEq : χ '' {q : Schoenflies.Plane | d (χ q)≤R}=L := by
    ext q
    constructor
    · rintro ⟨w,hw,rfl⟩
      have interior : χ w∈interior K := image ▸ mem_range_self w
      exact ⟨interior_subset interior,hw⟩
    · intro hq
      obtain ⟨w,rfl⟩ := inImage hq
      exact ⟨w,hq.2,rfl⟩
  apply parameter.isEmbedding.isCompact_iff.mpr
  rwa [imageEq]

/-- Every relevant catenoid sublevel component in a plane-parametrized
compact patch has compact closure. This discharges the compactness
input in the catenoid inner-ball comparison. -/
theorem compact_catenoid_sublevel_component {M : Type*}
    [TopologicalSpace M] [T2Space M] {Y : M → Fin 3 → ℝ}
    (continuousY : Continuous Y) {K : Set M} (compactK : IsCompact K)
    {χ : Schoenflies.Plane → M} (parameter : IsOpenEmbedding χ)
    (image : range χ=interior K) {c : Fin 3 → ℝ} {r B : ℝ}
    (positive : 0<r) (gap : r<B)
    (thin : ∀ q, |(Y (χ q)-c) 2|≤r/100)
    (edge : ∀ q∈frontier K, 4*B<‖coordinateToEuclidean (Y q-c)‖)
    (p : Schoenflies.Plane) :
    IsCompact (closure (connectedComponentIn
      {q : Schoenflies.Plane | catenoidLeafScale (Y (χ q)-c)<B} p)) := by
  let d := fun q : M => ‖coordinateToEuclidean (Y q-c)‖
  have continuousD : Continuous d :=
    (coordinateToEuclidean.continuous.comp (continuousY.sub continuous_const)).norm
  have compactBall := compact_plane_patch_inner_preimage compactK parameter image continuousD edge
  let C := connectedComponentIn
    {q : Schoenflies.Plane | catenoidLeafScale (Y (χ q)-c)<B} p
  have spatial : C⊆{q : Schoenflies.Plane | d (χ q)≤4*B} := by
    intro q hq
    exact (thin_slab_catenoid_sublevel_spatial_bound positive gap (thin q)
      (connectedComponentIn_subset _ p hq).le).le
  exact compactBall.of_isClosed_subset isClosed_closure
    (closure_minimal spatial compactBall.isClosed)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.compact_catenoid_sublevel_component
