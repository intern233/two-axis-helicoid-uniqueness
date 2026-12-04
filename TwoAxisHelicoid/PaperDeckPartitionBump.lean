import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Real Filter Topology
open scoped Topology ContDiff

/-- A compactly supported smooth function whose squared integer translates
form a partition of unity on a logarithm deck coordinate. -/
def deckSquareBump (x:ℝ) : ℝ :=
  Real.cos (Real.pi/2 * Real.smoothTransition x) *
    Real.sin (Real.pi/2 * Real.smoothTransition (x+1))

theorem deckSquareBump_smooth : ContDiff ℝ ∞ deckSquareBump := by unfold deckSquareBump;fun_prop

theorem deckSquareBump_outside {x:ℝ} (hx:x≤ -1 ∨ 1≤x):deckSquareBump x=0 := by
  rcases hx with lo|hi
  · simp [deckSquareBump,Real.smoothTransition.zero_of_nonpos (show x+1≤0 by linarith)]
  · simp [deckSquareBump,Real.smoothTransition.one_of_one_le hi]

theorem deckSquareBump_pair {x:ℝ} (hx:x∈Icc 0 1) :
    deckSquareBump x ^2 +deckSquareBump (x-1)^2=1 := by
  have plus:1≤x+1:=by linarith only [hx.1]
  have minus:x-1≤0:=by linarith only [hx.2]
  simp only [deckSquareBump,Real.smoothTransition.one_of_one_le plus,Real.smoothTransition.zero_of_nonpos minus,
    mul_one,mul_zero,Real.sin_pi_div_two,Real.cos_zero,one_mul,sub_add_cancel]
  exact Real.cos_sq_add_sin_sq _

theorem deckSquareBump_compact : HasCompactSupport deckSquareBump := by
  apply HasCompactSupport.intro (isCompact_Icc (α:=ℝ) (a:=-1) (b:=1))
  intro x hx
  apply deckSquareBump_outside
  by_contra! h
  exact hx ⟨h.1.le,h.2.le⟩

theorem deckSquareBump_integer_partition (x:ℝ) : ∑' k:ℤ,deckSquareBump (x+k)^2=1 := by
  classical
  let m:ℤ:=-⌊x⌋
  have a:Int.floor x≤x:=Int.floor_le x
  have b:x<(⌊x⌋:ℝ)+1:=Int.lt_floor_add_one x
  have xm: x+(m:ℝ)∈Icc 0 1:=by dsimp [m];push_cast;constructor <;> linarith
  have eq : x+((m-1:ℤ):ℝ)=x+(m:ℝ)-1:=by push_cast;ring
  rw [tsum_eq_sum (s:={m,m-1})]
  · rw [Finset.sum_insert (by simp only [Finset.mem_singleton]; omega : m∉({m-1}:Finset ℤ)),Finset.sum_singleton,eq]
    exact deckSquareBump_pair xm
  · intro i ni
    have h:i≠m ∧ i≠m-1:=by simpa [not_or] using ni
    have which:i ≤ m-2 ∨ m+1 ≤ i :=by omega
    have out:x+(i:ℝ)≤ -1 ∨ 1≤x+(i:ℝ):=by
      rcases which with lo|hi
      · left
        have l:(i:ℝ)≤(m:ℝ)-2:=by exact_mod_cast lo
        linarith only [l,xm.2]
      · right
        have h':(m:ℝ)+1≤(i:ℝ):=by exact_mod_cast hi
        linarith only [h',xm.1]
    simp [deckSquareBump_outside out]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.deckSquareBump_integer_partition
#print axioms TwoAxisHelicoid.Paper.deckSquareBump_compact
