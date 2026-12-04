import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Topology unitInterval

/-- Reverse the subarc ending at the first zero. Its initial point is a
zero and every other point has strictly positive height. -/
theorem reparametrize_first_zero_of_nonnegative_path (h:C(unitInterval,ℝ))
    (start:0<h 0) (all:∀ t,0≤h t) (finish:h 1=0) :
    ∃ ρ:C(unitInterval,unitInterval),h (ρ 0)=0 ∧ ∀ t:unitInterval,0<t → 0<h (ρ t) := by
  let K:=h ⁻¹' {0}
  have compact:IsCompact K:=(isClosed_singleton.preimage h.continuous).isCompact
  have one:1∈K:=finish
  obtain ⟨b,bk,low⟩:=compact.exists_isMinOn ⟨1,one⟩ (continuous_id (X:=unitInterval)).continuousOn
  have b0:0<b:=bot_lt_iff_ne_bot.mpr (by intro e;have atb:h b=0:=bk;rw [e] at atb;exact start.ne' atb)
  let ρ:C(unitInterval,unitInterval):=⟨fun t=>b*unitInterval.symm t,continuous_const.mul unitInterval.continuous_symm⟩
  refine ⟨ρ,?_,?_⟩
  · change h (b*unitInterval.symm 0)=0
    simpa using (show h b=0 from bk)
  · intro t pos
    apply lt_of_le_of_ne (all _) 
    intro z
    have rz:ρ t∈K:=z.symm
    have bound:b≤ρ t:=low rz
    change (b:ℝ) ≤ (b:ℝ)*(1-(t:ℝ)) at bound
    have bp:0<(b:ℝ):=b0
    have tp:0<(t:ℝ):=pos
    nlinarith [mul_pos bp tp]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.reparametrize_first_zero_of_nonnegative_path
