import TwoAxisHelicoid.HeightProjectionLocalChart
import Mathlib.Topology.Connected.Clopen

namespace TwoAxisHelicoid
open Set Metric Filter Topology

/-- An open continuous projection section traps the entire connected
component in a smaller spatial ball. Compactness of the closed parameter
disk makes its image relatively closed; the projection lower bound keeps
its boundary outside the smaller ball. No global graph is presumed. -/
theorem compact_projection_section_component {M E F : Type*}
    [TopologicalSpace M] [T2Space M] [PseudoMetricSpace E]
    [NormedAddCommGroup F] [ProperSpace F]
    {X : M → E} {f : F → M} {p : M} {r ρ : ℝ}
    (positive : 0<ρ) (room : ρ<r) (center : f 0=p)
    (continuous : ContinuousOn f (closedBall 0 r))
    (openImage : IsOpen (f '' ball 0 r))
    (lower : ∀ u∈closedBall 0 r, ‖u‖≤dist (X (f u)) (X p)) :
    connectedComponentIn {q | dist (X q) (X p)<ρ} p ⊆ f '' ball 0 r := by
  let U := {q | dist (X q) (X p)<ρ}
  let C := f '' closedBall 0 r
  let B := f '' ball 0 r
  have origin : p∈U := by simpa only [U,mem_ofPred_eq,dist_self] using positive
  have compact : IsCompact C := (isCompact_closedBall (0:F) r).image_of_continuousOn continuous
  have same : (Subtype.val : U → M) ⁻¹' C=(Subtype.val : U → M) ⁻¹' B := by
    ext q
    constructor
    · rintro ⟨u,hu,equal⟩
      refine ⟨u,?_,equal⟩
      rw [mem_ball_zero_iff]
      have h := lower u hu
      rw [equal] at h
      exact h.trans_lt (q.property.trans room)
    · rintro ⟨u,hu,equal⟩
      exact ⟨u,ball_subset_closedBall hu,equal⟩
  have clopen : IsClopen ((Subtype.val : U → M) ⁻¹' C) := by
    refine ⟨compact.isClosed.preimage continuous_subtype_val,?_⟩
    rw [same]
    exact openImage.preimage continuous_subtype_val
  have initial : (⟨p,origin⟩ : U)∈(Subtype.val : U → M) ⁻¹' C :=
    ⟨0,mem_closedBall_self (positive.trans room).le,center⟩
  intro q hq
  change q∈connectedComponentIn U p at hq
  rw [connectedComponentIn_eq_image origin] at hq
  obtain ⟨w,hw,equal⟩ := hq
  have hc := clopen.connectedComponent_subset initial hw
  rw [same] at hc
  exact equal ▸ hc

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.compact_projection_section_component
