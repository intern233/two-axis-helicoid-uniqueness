import TwoAxisHelicoid.PaperDeckWindowDirichlet
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Support

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Real Filter Topology
open scoped Topology ContDiff

theorem finite_support_on_integer_fiber {f:ℝ→ℝ} (hs:HasCompactSupport f) (x:ℝ) :
    (support (fun k:ℤ=>f (x+k))).Finite := by
  have a:HasCompactSupport (fun t:ℝ=>f (x+t)):=hs.comp_homeomorph (Homeomorph.addLeft x)
  have b:HasCompactSupport (fun k:ℤ=>f (x+k)):=a.comp_isClosedEmbedding Real.isClosedEmbedding_intCast
  exact b.finite_of_discrete.subset (subset_tsupport _)

theorem finite_deck_tensor_tsum {ι:Type*} [Fintype ι] (f:ι→ℤ→ℝ)
    (finite:∀ i,(support (f i)).Finite) :
    ∑' k:ι→ℤ,∏ i,f i (k i)=∏ i,∑' a:ℤ,f i a := by
  classical
  let S:=fun i=>(finite i).toFinset
  have off (i:ι) (k:ℤ) (nk:k∉S i):f i k=0:=by simpa [S] using nk
  rw [tsum_eq_sum (s:=Fintype.piFinset S)]
  · simp_rw [tsum_eq_sum (off _)]
    exact (Finset.prod_univ_sum S f).symm
  · intro k nk
    obtain ⟨i,ni⟩:=not_forall.mp (mt Fintype.mem_piFinset.mpr nk)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (off i (k i) ni)

theorem deckWindowWeight_compact (n:ℕ) [NeZero n] : HasCompactSupport (deckWindowWeight n) := by
  have nz:(n:ℝ)≠0:=by exact_mod_cast NeZero.ne n
  have w:=deckSquareBump_compact.comp_homeomorph (Homeomorph.mulRight₀ ((n:ℝ)⁻¹) (inv_ne_zero nz))
  change HasCompactSupport (fun t:ℝ=>deckSquareBump (t/n)/Real.sqrt n)
  simpa only [div_eq_mul_inv,Function.comp_def,Homeomorph.coe_mulRight₀] using
    w.comp_left (g:=fun t:ℝ=>t*(Real.sqrt n)⁻¹) (by simp)

def deckTensorWeight {ι:Type*} [Fintype ι] (n:ℕ) (x:ι→ℝ) (k:ι→ℤ) : ℝ :=
  ∏ i,deckWindowWeight n (x i+k i)

theorem deckTensorWeight_integer_partition {ι:Type*} [Fintype ι] (n:ℕ) [NeZero n] (x:ι→ℝ) :
    ∑' k:ι→ℤ,(deckTensorWeight n x k)^2=1 := by
  have hc:HasCompactSupport (fun t:ℝ=>deckWindowWeight n t ^2):=
    (deckWindowWeight_compact n).comp_left (g:=fun u:ℝ=>u^2) (by norm_num)
  simp only [deckTensorWeight,← Finset.prod_pow]
  rw [finite_deck_tensor_tsum (fun i k=>deckWindowWeight n (x i+k)^2)
    (fun i=>finite_support_on_integer_fiber hc (x i))]
  simp [deckWindowWeight_integer_partition]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_deck_tensor_tsum
#print axioms TwoAxisHelicoid.Paper.deckTensorWeight_integer_partition
