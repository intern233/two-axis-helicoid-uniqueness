import TwoAxisHelicoid.PaperIntrinsicSeparatorBoundaryDistance

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric Manifold Bundle
open scoped Topology Manifold ContDiff ENNReal
open DifferentialGeometry
local notation "E3" => EuclideanSpace ℝ (Fin 3)
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- A spatially trapped intrinsic closed disk is compact whenever its actual boundary image avoids the trapping compact set. -/
theorem compact_intrinsic_subdisk_of_physical_trapping
    (D:TopologicalSpace.Opens ℂ) (hD:(D:Set ℂ)=ball (0:ℂ) 1)
    (Q:C(closedBall (0:ℂ) 1,E3)) (g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) D) (X:D→E3)
    (extend:∀ w:D,∀ hw:(w:ℂ)∈closedBall 0 1,X w=Q ⟨w,hw⟩)
    (p:D) {r:ℝ} (rp:0≤r) {K:Set E3} (closed:IsClosed K)
    (trapped:∀ x:D,riemannianEDistOf g p x≤ENNReal.ofReal r → X x∈K)
    (boundary:∀ w:closedBall (0:ℂ) 1,(w:ℂ)∈sphere 0 1 → Q w∉K) :
    IsCompact {x:D | riemannianEDistOf g p x≤ENNReal.ofReal r} := by
  let _ : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp (hD ▸ (convex_ball (0:ℂ) 1).isPreconnected)
  let A := Q ⁻¹' K
  let C := (Subtype.val:closedBall (0:ℂ) 1→ℂ) '' A
  have compact : IsCompact C := ((closed.preimage Q.continuous).isCompact).image continuous_subtype_val
  have sub : C ⊆ (D:Set ℂ) := by
    rw [hD]
    rintro z ⟨w,hw,rfl⟩
    by_contra bad
    exact boundary w (le_antisymm w.2 (not_lt.mp bad)) hw
  have hC : IsCompact ((Subtype.val:D→ℂ) ⁻¹' C) :=
    (IsInducing.subtypeVal.isCompact_preimage_iff (by rw [Subtype.range_coe]; exact sub)).mpr compact
  apply hC.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g p rp)
  intro x hx
  have hxd:(x:ℂ)∈closedBall 0 1:=ball_subset_closedBall (by rw [←hD]; exact x.2)
  refine ⟨⟨x,hxd⟩,?_,rfl⟩
  change Q ⟨x,hxd⟩∈K
  rw [←extend x hxd]
  exact trapped _ hx
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_intrinsic_subdisk_of_physical_trapping
