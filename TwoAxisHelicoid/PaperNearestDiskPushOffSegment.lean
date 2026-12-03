import TwoAxisHelicoid.TubePushOffDistance
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Tactic

namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Function Topology
open scoped Topology RealInnerProductSpace
noncomputable section

/-- A push-off along the nearest-sheet normal can intersect the connector
to the other sheet only over the nearest foot. This argument controls the
entire pushed disk, including possible distant folds. -/
theorem nearest_disk_pushoff_segment_foot {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X N : P→E} {D : Set P}
    {p z : P} {q : E} {t : ℝ} (hp : p∈D) (hz : z∈D) (tp : 0≤t)
    (unit : ‖N z‖=1) (nearest : ∀ u∈D,dist q (X p)≤dist q (X u))
    (uniqueFoot : ∀ u∈D,dist (X z+t • N z) (X u)≤t → u=z)
    (onSegment : X z+t • N z∈segment ℝ (X p) q) : z=p := by
  let y:=X z+t • N z
  have line : dist (X p) y+dist y q=dist (X p) q := dist_add_dist_of_mem_segment onSegment
  have step : dist y (X z)=t := by simp [y,dist_eq_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg tp,unit]
  have minimal:=nearest z hz
  have tri:=dist_triangle q y (X z)
  rw [dist_comm q (X p)] at minimal
  rw [dist_comm q y,step] at tri
  have short : dist y (X p)≤t := by rw [dist_comm];linarith
  exact (uniqueFoot p hp short).symm

/-- The intersection count for linking is exactly one when the normal at the
foot points along the connector and the push-off is smaller than its length. -/
theorem nearest_disk_pushoff_segment_singleton {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X N : P→E} {D : Set P}
    {p : P} {q : E} {t d : ℝ} (hp : p∈D) (dp : 0<d) (tp : 0≤t) (td:t≤d)
    (direction : q=X p+d • N p) (unit : ∀ z∈D,‖N z‖=1)
    (nearest : ∀ u∈D,dist q (X p)≤dist q (X u))
    (foot : ∀ z∈D,∀ u∈D,dist (X z+t • N z) (X u)≤t → u=z) :
    ∀ z∈D,X z+t • N z∈segment ℝ (X p) q ↔ z=p := by
  intro z hz
  constructor
  · exact nearest_disk_pushoff_segment_foot hp hz tp (unit z hz) nearest (foot z hz)
  · rintro rfl
    rw [direction]
    refine ⟨1-t/d,t/d,sub_nonneg.mpr ((div_le_one dp).mpr td),div_nonneg tp dp.le,by ring,?_⟩
    rw [smul_add,←add_assoc,←add_smul,sub_add_cancel,one_smul,smul_smul,div_mul_cancel₀ _ dp.ne']
end
end TwoAxisHelicoid.Paper
