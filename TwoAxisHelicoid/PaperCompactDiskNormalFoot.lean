import TwoAxisHelicoid.PaperNearestDiskPushOffTransverse
import TwoAxisHelicoid.TubePushOffDistance
import Mathlib.Tactic
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Function Topology
open scoped Topology RealInnerProductSpace
local notation "E3" => EuclideanSpace ℝ (Fin 3)
noncomputable section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}

/-- One radius works on the entire closed parametrized disk, for either orientation
of the surface normal. The base point of its push-off is the unique point of the
disk within pushing distance, and the push-off misses the whole ambient surface. -/
theorem compact_disk_uniform_normal_foot (emb : IsClosedEmbedding Y)
    (reg : ∀ p,RegularImmersionChart Y (chartAt ℂ p)) {φ N : ℂ → E3}
    (cont : Continuous φ) (inj : InjOn φ (closedBall 0 1))
    (surf : ∀ z∈closedBall (0:ℂ) 1, ∃ m,φ z=coordinateToEuclidean (Y m) ∧ TubeUnitNormalAt Y m (N z)) :
    ∃ r>0, ∀ t,0<t → t<r → ∀ z∈closedBall (0:ℂ) 1,
      φ z+t • N z∉range (coordinateToEuclidean ∘ Y) ∧
      ∀ u∈closedBall (0:ℂ) 1,dist (φ z+t • N z) (φ u)≤t → u=z := by
  let X := coordinateToEuclidean ∘ Y
  let D := closedBall (0:ℂ) 1
  let K := X ⁻¹' (φ '' D)
  have cov : φ '' D ⊆ range X := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨m,hm,_⟩ := surf z hz
    exact ⟨m,hm.symm⟩
  have hK : IsCompact K :=
    ((tube_surface_isEmbedding emb).isInducing.isCompact_preimage_iff cov).mpr ((isCompact_closedBall _ _).image cont)
  obtain ⟨r,rp,br⟩ := tube_pushoff_compact emb reg hK
  refine ⟨r,rp,?_⟩
  intro t tp tr z hz
  obtain ⟨m,hm,unit⟩ := surf z hz
  have mk : m∈K := ⟨z,hz,hm⟩
  obtain ⟨h1,h2⟩ := br m mk (N z) unit t (by rwa [abs_of_pos tp])
  rw [abs_of_pos tp,←hm] at h1 h2
  refine ⟨?_,?_⟩
  · intro hy
    rw [infDist_zero_of_mem hy] at h1
    linarith
  · intro u hu hd
    obtain ⟨k,hk,_⟩ := surf u hu
    rw [hk] at hd
    have eq := h2 k hd
    exact inj hu hz (hk.trans (eq ▸ hm.symm))

omit [ChartedSpace ℂ M] in
theorem tube_unit_normal_neg {m : M} {ν : E3} (h : TubeUnitNormalAt Y m ν) :
    TubeUnitNormalAt Y m (-ν) := by
  obtain ⟨unit,e,reg,hm,orth⟩ := h
  exact ⟨by simpa using unit,e,reg,hm,fun v => by rw [inner_neg_left,orth,neg_zero]⟩
end
end TwoAxisHelicoid.Paper
