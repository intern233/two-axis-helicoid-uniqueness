import TwoAxisHelicoid.CompactRealCurveCircle
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.LocallyFinite
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology TopologicalSpace Metric
open scoped Topology
/-- Arbitrary specified integer-time samples in a path-connected space
can be interpolated continuously, without any metrizability assumption. -/
theorem continuous_real_interpolation {Y:Type*} [TopologicalSpace Y] [PathConnectedSpace Y] (p:ℤ→Y) :
    ∃f:ℝ→Y,Continuous f ∧ ∀n:ℤ,f n=p n := by
  classical
  let δ (n:ℤ) := (PathConnectedSpace.joined (p n) (p (n+1))).somePath
  let f (t:ℝ) := (δ ⌊t⌋).extend (t-(⌊t⌋:ℝ))
  have val (n:ℤ) : f n=p n := by simp [f,δ]
  refine ⟨f,?_,val⟩
  let A (n:ℤ) := Icc (n:ℝ) ((n:ℝ)+1)
  have loc:LocallyFinite A := locallyFinite_Icc_of_tendsto tendsto_intCast_atTop_atTop
    (by
      have h:Tendsto (fun n:ℤ=>(n:ℝ)) atBot atBot := tendsto_intCast_atBot_iff.mpr tendsto_id
      apply tendsto_atBot.mpr
      intro b
      filter_upwards [h.eventually_le_atBot (b-1)] with n hn
      change (n:ℝ)+1≤b
      linarith)
  apply loc.continuous
  · exact eq_univ_of_forall (fun t=>mem_iUnion.mpr ⟨⌊t⌋,Int.floor_le _,(Int.lt_floor_add_one t).le⟩)
  · exact fun _=>isClosed_Icc
  · intro n
    apply ((δ n).continuous_extend.comp (continuous_id.sub (continuous_const (y:=(n:ℝ))))).continuousOn.congr
    intro t ht
    rcases ht.2.lt_or_eq with h|h
    · have nf:⌊t⌋=n := Int.floor_eq_iff.mpr ⟨ht.1,h⟩
      change (δ ⌊t⌋).extend (t-(⌊t⌋:ℝ)) = (δ n).extend (t-(n:ℝ))
      rw [nf]
    · have atRight:t=((n+1:ℤ):ℝ) := by push_cast; exact h
      rw [atRight,val]
      change p (n+1) = (δ n).extend (((n+1:ℤ):ℝ)-(n:ℝ))
      simp [δ]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.continuous_real_interpolation

