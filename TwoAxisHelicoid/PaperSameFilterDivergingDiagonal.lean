import Mathlib.Data.Nat.Find
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

namespace TwoAxisHelicoid.Paper
open Filter
/-- Choose increasingly stringent requirements along the original filter
without passing to a subsequence that might lose its limit charts. -/
theorem diverging_diagonal_of_eventually_each {l:Filter ℕ} (infinity:l≤atTop)
    (P:ℕ→ℕ→Prop) (each:∀ k,∀ᶠ j in l,P k j) :
    ∃ k:ℕ→ℕ,Tendsto k l atTop ∧ ∀ᶠ j in l,P (k j) j := by
  classical
  let Q:=fun k j=>∀ m≤k,P m j
  have together (k:ℕ):∀ᶠ j in l,Q k j:=by
    induction k with
    | zero=>filter_upwards [each 0] with j large m hm;simpa only [Nat.le_zero.mp hm] using large
    | succ k ih=>
      filter_upwards [ih,each (k+1)] with j old new m hm
      rcases Nat.lt_or_eq_of_le hm with lt|eq
      · exact old _ (Nat.le_of_lt_succ lt)
      · exact eq ▸ new
  let pick:=fun j=>Nat.findGreatest (fun k=>Q k j) j
  refine ⟨pick,tendsto_atTop.mpr (fun n=>?_),?_⟩
  · filter_upwards [infinity (eventually_ge_atTop n),together n] with j high ok
    exact Nat.le_findGreatest high ok
  · filter_upwards [together 0] with j ok
    have good:Q (pick j) j:=Nat.findGreatest_spec (P:=fun n=>Q n j) (Nat.zero_le j) ok
    exact good _ le_rfl
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.diverging_diagonal_of_eventually_each
