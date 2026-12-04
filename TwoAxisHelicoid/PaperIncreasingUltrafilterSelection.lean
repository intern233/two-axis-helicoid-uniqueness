import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Monotone.Basic

namespace TwoAxisHelicoid.Paper
open Filter

/-- Choose an increasing subsequence from a countable sequence of
requirements, each holding on its own set of an ultrafilter at infinity. -/
theorem strictly_increasing_selection_from_large_sets {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (P:ℕ→ℕ→Prop) (large:∀ n,∀ᶠ j in (l:Filter ℕ),P n j) :
    ∃ i:ℕ→ℕ,StrictMono i ∧ ∀ n,P n (i n) := by
  have available(n k:ℕ):∃ j,P n j ∧ k<j:=((large n).and (finer (eventually_gt_atTop k))).exists
  choose pick chooseP later using available
  let i:ℕ→ℕ:=Nat.rec (pick 0 0) (fun n v=>pick (n+1) v)
  refine ⟨i,strictMono_nat_of_lt_succ (fun n=>later (n+1) (i n)),?_⟩
  intro n
  cases n with
  | zero=>exact chooseP 0 0
  | succ n=>exact chooseP (n+1) (i n)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.strictly_increasing_selection_from_large_sets
