import TwoAxisHelicoid.PaperStatements
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Properness in the open halfspace gives compact slices uniformly separated
from its boundary, even when the whole boundary plane is a limit set. -/
theorem open_halfspace_compact_closed_slices {M:Type*} [TopologicalSpace M]
    {X:M→E3} (m:E3) (pos:∀ q,0<⟪X q,m⟫_ℝ)
    (proper:IsProperMap (({v:E3|0<⟪v,m⟫_ℝ}:Set E3).codRestrict X pos))
    {δ:ℝ} (dp:0<δ) {K:Set E3} (kc:IsCompact K) :
    IsCompact {q:M | δ≤⟪X q,m⟫_ℝ ∧ X q∈K} := by
  let S := {v:E3|0<⟪v,m⟫_ℝ}
  let C := {v:E3|δ≤⟪v,m⟫_ℝ} ∩ K
  have cc : IsCompact C := kc.inter_left (isClosed_le continuous_const (continuous_id.inner continuous_const))
  have inside : C ⊆ S := fun v hv => dp.trans_le hv.1
  have lifted : IsCompact ((Subtype.val:S→E3) ⁻¹' C) := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    simpa only [Subtype.image_preimage_coe,inter_eq_right.mpr inside] using cc
  exact proper.isCompact_preimage lifted

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.open_halfspace_compact_closed_slices
