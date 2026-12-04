import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Topology
open scoped Topology

theorem bounded_connected_open_real_interval {T : Set ℝ} (openT : IsOpen T) (conn : IsConnected T)
    (below : BddBelow T) (above : BddAbove T) :
    sInf T < sSup T ∧ T = Ioo (sInf T) (sSup T) := by
  have sub : T ⊆ Ioo (sInf T) (sSup T) := by
    intro t ht
    obtain ⟨r,rp,ball⟩ := Metric.mem_nhds_iff.mp (openT.mem_nhds ht)
    have half := half_pos rp
    have ls : t-r/2 ∈ T := ball (by rw [Metric.mem_ball,Real.dist_eq,sub_sub_cancel_left,abs_neg,abs_of_pos half]; exact half_lt_self rp)
    have hs : t+r/2 ∈ T := ball (by rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos half]; exact half_lt_self rp)
    exact ⟨(csInf_le below ls).trans_lt (sub_lt_self _ half), (lt_add_of_pos_right _ half).trans_le (le_csSup above hs)⟩
  obtain ⟨x,hx⟩ := conn.nonempty
  exact ⟨(sub hx).1.trans (sub hx).2,subset_antisymm sub (conn.Ioo_csInf_csSup_subset below above)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.bounded_connected_open_real_interval
