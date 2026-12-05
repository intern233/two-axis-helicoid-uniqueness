import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology BigOperators
/-- The negative imaginary part of the right half-plane Herglotz kernel. -/
def rightPlaneOddCauchyKernel (x t:ℝ):ℝ:=t/(x^2+t^2)
/-- The natural discrete logarithmic normalization on a unit-spaced column. -/
def turnHarmonicSum (N:ℕ):ℝ:=∑i∈Finset.range N,1/((i:ℝ)+1)

theorem rightPlaneOddCauchyKernel_abs_bound {x t:ℝ}(xp:0<x):
    |rightPlaneOddCauchyKernel x t|≤2/(x+|t|):=by
  have den:0<x^2+t^2:=by positivity
  have top:0<x+|t|:=by positivity
  rw [rightPlaneOddCauchyKernel,abs_div,abs_of_pos den]
  apply (div_le_div_iff₀ den top).mpr
  nlinarith only [sq_nonneg (x-|t|),sq_abs t,sq_nonneg x,sq_nonneg t]

theorem turnHarmonicSum_nonneg (N:ℕ):0≤turnHarmonicSum N:=Finset.sum_nonneg (by intro i _;positivity)

theorem turnHarmonicSum_mono:Monotone turnHarmonicSum:=by
  intro i j ij
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ij) (fun k _ _=>by positivity)

/-- The negative deficit in the sum for any real pole is uniformly at worst logarithmic in the number of samples. The columns may move horizontally and the vertical samples do not have to be equally spaced. -/
theorem on_a_uniformly_right_and_vertically_separated_sampling_line_the_negative_deficit_of_the_odd_cauchy_kernel_is_bounded_by_one_common_harmonic_sum
    (x y:ℕ→ℝ){ε d:ℝ}(ep:0<ε)(dp:0<d)(wall:∀k,ε≤x k)
    (space:∀i j:ℕ,i≤j→d*((j-i:ℕ):ℝ)≤y j-y i)(N:ℕ)(s:ℝ):
    -(2/min ε d)*turnHarmonicSum N≤∑i∈Finset.range N,rightPlaneOddCauchyKernel (x i) (y i-s):=by
  classical
  let b:=min ε d
  have bp:0<b:=lt_min ep dp
  let S:=(Finset.range N).filter (fun i=>y i≤s)
  have neg:-(2/b)≤0:=neg_nonpos.mpr (div_nonneg (by norm_num) bp.le)
  by_cases ex:S.Nonempty
  · let m:=S.max' ex
    have sm:m∈S:=Finset.max'_mem _ _
    have mn:m<N:=(Finset.mem_range.mp (Finset.mem_filter.mp sm).1)
    have ym:y m≤s:=(Finset.mem_filter.mp sm).2
    have eq(k:ℕ)(hk:k∈Finset.range (m+1)):
        -(2/b)*(1/(((m-k:ℕ):ℝ)+1))≤rightPlaneOddCauchyKernel (x k) (y k-s):=by
      have km:k≤m:=by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hk
      have step:=space k m km
      have xx:=wall k
      have xp:=ep.trans_le xx
      have nn:0≤((m-k:ℕ):ℝ):=by positivity
      let t:=((m-k:ℕ):ℝ)+1
      have tp:0<t:=by dsimp only [t];positivity
      have den:b*t≤x k+|y k-s|:=by
        dsimp only [t]
        have left:=mul_le_mul_of_nonneg_right (min_le_right ε d) nn
        have bt:b≤x k:=(min_le_left ε d).trans xx
        have dist:=neg_le_abs (y k-s)
        linarith only [step,ym,left,bt,dist]
      have base:=rightPlaneOddCauchyKernel_abs_bound (t:=y k-s) xp
      have inv:=div_le_div_of_nonneg_left (by norm_num:0≤(2:ℝ)) (mul_pos bp tp) den
      have id:-(2/b)*(1/t)= -(2/(b*t)):=by field_simp
      exact id.le.trans ((neg_le_neg inv).trans (abs_le.mp base).1)
    have first:=Finset.sum_le_sum eq
    have reflected:(∑k∈Finset.range (m+1),1/(((m-k:ℕ):ℝ)+1))=turnHarmonicSum (m+1):=by
      simpa only [Nat.add_sub_cancel,turnHarmonicSum] using Finset.sum_range_reflect (fun i:ℕ=>1/((i:ℝ)+1)) (m+1)
    rw [←Finset.mul_sum,reflected] at first
    have cont:(∑i∈Finset.range (m+1),rightPlaneOddCauchyKernel (x i) (y i-s))≤∑i∈Finset.range N,rightPlaneOddCauchyKernel (x i) (y i-s):=by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono mn)
      intro k hi miss
      have ht:s<y k:=by
        by_contra! low
        have km:k≤m:=Finset.le_max' S k (Finset.mem_filter.mpr ⟨hi,low⟩)
        exact miss (Finset.mem_range.mpr (Nat.lt_succ_of_le km))
      exact div_nonneg (sub_nonneg.mpr ht.le) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    exact (mul_le_mul_of_nonpos_left (turnHarmonicSum_mono mn) neg).trans (first.trans cont)
  · apply le_trans (mul_nonpos_of_nonpos_of_nonneg neg (turnHarmonicSum_nonneg N))
    apply Finset.sum_nonneg
    intro k hk
    have gt:s<y k:=by
      by_contra! fail
      exact ex ⟨k,Finset.mem_filter.mpr ⟨hk,fail⟩⟩
    exact div_nonneg (sub_nonneg.mpr gt.le) (add_nonneg (sq_nonneg _) (sq_nonneg _))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_a_uniformly_right_and_vertically_separated_sampling_line_the_negative_deficit_of_the_odd_cauchy_kernel_is_bounded_by_one_common_harmonic_sum
