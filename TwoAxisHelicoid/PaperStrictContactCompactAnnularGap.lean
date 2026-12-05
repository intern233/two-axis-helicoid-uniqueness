import TwoAxisHelicoid.PaperCompactClusterStrictTraceTest
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Metric
/-- Strict upper contact yields a single subcritical threshold on the entire
closed transition annulus, also when the annulus contains no labelled point. -/
theorem strict_contact_compact_annular_gap {Z:Set E3} (closed:IsClosed Z) {p:E3}
    (F:E3→ℝ) (cont:Continuous F) {ρ δ:ℝ} (dp:0<δ) (rad:2*δ<ρ)
    (strict:∀y∈Z∩ball p ρ,y≠p→F y<F p):
    ∃m:ℝ,m<F p ∧ ∀y∈Z,δ≤dist y p→dist y p≤2*δ→F y<m:=by
  let K:=closedBall p (2*δ) ∩ (Z ∩ (ball p δ)ᶜ)
  have comp:IsCompact K:=(isCompact_closedBall _ _).inter_right (closed.inter isOpen_ball.isClosed_compl)
  by_cases ne:K.Nonempty
  · obtain ⟨z,zk,top⟩:=comp.exists_isMaxOn ne cont.continuousOn
    have lower:δ≤dist z p:=le_of_not_gt zk.2.2
    have upper:dist z p≤2*δ:=zk.1
    have low:F z<F p:=strict z ⟨zk.2.1,upper.trans_lt rad⟩ (by rintro rfl;simp at lower;linarith)
    refine ⟨(F z+F p)/2,by linarith,?_⟩
    intro y yz d₁ d₂
    have t:F y≤F z:=top (show y∈K from ⟨d₂,yz,not_lt_of_ge d₁⟩)
    linarith
  · exact ⟨F p-1,by linarith,fun y yz d₁ d₂=>False.elim (ne ⟨y,d₂,yz,not_lt_of_ge d₁⟩)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.strict_contact_compact_annular_gap
