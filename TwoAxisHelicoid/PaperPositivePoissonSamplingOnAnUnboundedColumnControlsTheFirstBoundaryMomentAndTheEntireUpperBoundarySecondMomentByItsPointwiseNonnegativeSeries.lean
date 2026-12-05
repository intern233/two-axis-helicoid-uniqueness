import TwoAxisHelicoid.PaperEveryPositiveHolomorphicFunctionOnTheRightHalfPlaneHasARealBoundaryMeasureAndANonnegativeAffineAtomWithTheExactNormalizedCauchyIntegralFormula
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex MeasureTheory InnerProductSpace
open scoped Topology ENNReal BigOperators Nat
def columnNormalizedPoisson(x y s:ℝ):ℝ:=(1+s^2)*x/(x^2+(y-s)^2)
theorem columnNormalizedPoisson_nonneg {x:ℝ}(hp:0<x)(y s:ℝ):0≤columnNormalizedPoisson x y s:=by unfold columnNormalizedPoisson; positivity
/-- The sampled positive kernel at one bounded-height-distance point controls the whole quadratic density on the exposed boundary ray. -/
theorem a_column_with_bounded_vertical_steps_controls_the_full_quadratic_boundary_weight_on_the_upper_ray
    (x y:ℕ→ℝ){e M B:ℝ}(ep:0<e)(bp:0<B)(wall:∀k,e≤x k ∧ x k≤M)(step:∀k,y (k+1)≤y k+B)(unbounded:Tendsto y atTop atTop){s:ℝ}(hs:y 0≤s):
    ∃k:ℕ, (1+s^2)*e/(M^2+B^2)≤columnNormalizedPoisson (x k) (y k) s:=by
  classical
  have above:∃n,s≤y n:=(unbounded.eventually_ge_atTop s).exists
  let k:=Nat.find above
  have first:s≤y k:=Nat.find_spec above
  have close:y k-s≤B:=by
    cases h:k with
    | zero=>linarith
    | succ j=>
      have prev:¬s≤y j:=Nat.find_min above (show j<k by omega)
      linarith [step j]
  refine ⟨k,?_⟩
  have a:=wall k
  have p:0<(x k)^2+(y k-s)^2:=by nlinarith [sq_nonneg (y k-s),sq_pos_of_pos (ep.trans_le a.1)]
  have l:(x k)^2+(y k-s)^2≤M^2+B^2:=by
    exact add_le_add (pow_le_pow_left₀ (ep.trans_le a.1).le a.2 _) (pow_le_pow_left₀ (sub_nonneg.mpr first) close _)
  unfold columnNormalizedPoisson
  calc
    _≤(1+s^2)*e/((x k)^2+(y k-s)^2):=div_le_div_of_nonneg_left (by positivity) p l
    _≤_:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left a.1 (by positivity)) p.le
/-- Linear growth of the sampling heights gives a first absolute moment bound on the entire real boundary line, even far on the unexposed lower ray. The number of useful terms depends on the true boundary point. -/
theorem a_linearly_growing_column_controls_the_first_absolute_boundary_moment_pointwise_by_a_finite_partial_sum_of_its_normalized_poisson_kernels
    (x y:ℕ→ℝ){e M B:ℝ}(ep:0<e)(bp:0<B)(wall:∀k,e≤x k ∧ x k≤M)(reach:∀k,|y k|≤B*(k+1))(s:ℝ):
    ∃n:ℕ, |s|-1≤(2*(M^2+(B+1)^2)/e)*(∑k∈Finset.range n,columnNormalizedPoisson (x k) (y k) s):=by
  let n:ℕ:=⌈1+|s|⌉₊
  have lo:1+|s|≤(n:ℝ):=Nat.le_ceil _
  have hi:(n:ℝ)<2+|s|:=by
    have :=Nat.ceil_lt_add_one (show 0≤1+|s| by positivity)
    linarith
  have np:0<(n:ℝ):=by linarith [abs_nonneg s]
  have Mpos:=ep.trans_le ((wall 0).1.trans (wall 0).2)
  let D:=M^2+(B+1)^2
  have dp:0<D:=by dsimp only [D]; positivity
  have each(k:ℕ)(hk:k∈Finset.range n):(1+s^2)*e/(D*(n:ℝ)^2)≤columnNormalizedPoisson (x k) (y k) s:=by
    have kn:(k:ℝ)+1≤n:=by exact_mod_cast Finset.mem_range.mp hk
    have yy:|y k - s|≤(B+1)*n:=by
      calc
        |y k-s|≤|y k|+|s|:=abs_sub _ _
        _≤(B+1)*n:=by nlinarith [reach k,mul_le_mul_of_nonneg_left kn bp.le]
    have xi:=wall k
    have d0:0<(x k)^2+(y k-s)^2:=by nlinarith [sq_nonneg (y k-s),sq_pos_of_pos (ep.trans_le xi.1)]
    have ys:(y k-s)^2≤((B+1)*(n:ℝ))^2:=by nlinarith [sq_abs (y k-s),sq_le_sq' (by linarith [abs_nonneg (y k-s)] : -((B+1)*(n:ℝ))≤|y k-s|) yy]
    have xs:(x k)^2≤(M*(n:ℝ))^2:=by
      have xn:x k≤M*(n:ℝ):=by nlinarith [xi.2,mul_le_mul_of_nonneg_left (show 1≤(n:ℝ) by linarith [abs_nonneg s]) Mpos.le]
      exact pow_le_pow_left₀ (ep.trans_le xi.1).le xn _
    have dd:(x k)^2+(y k-s)^2≤D*(n:ℝ)^2:=by dsimp only [D];nlinarith
    unfold columnNormalizedPoisson
    calc
      _≤(1+s^2)*e/((x k)^2+(y k-s)^2):=div_le_div_of_nonneg_left (by positivity) d0 dd
      _≤_:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left xi.1 (by positivity)) d0.le
  have all:=Finset.sum_le_sum each
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at all
  have pos:0<2*D/e:=by positivity
  have calc1:(2*D/e)*((n:ℝ)*((1+s^2)*e/(D*(n:ℝ)^2)))=2*(1+s^2)/(n:ℝ):=by field_simp
  refine ⟨n,?_⟩
  change |s|-1≤(2*D/e)*_
  apply le_trans _ (mul_le_mul_of_nonneg_left all pos.le)
  rw [calc1,le_div_iff₀ np]
  by_cases sm:|s|≤1
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr sm) np.le,sq_nonneg s]
  · have bound:=mul_le_mul_of_nonneg_left hi.le (show 0≤|s|-1 by linarith)
    nlinarith [sq_abs s,sq_nonneg (|s|-1)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_column_with_bounded_vertical_steps_controls_the_full_quadratic_boundary_weight_on_the_upper_ray
#print axioms TwoAxisHelicoid.Paper.a_linearly_growing_column_controls_the_first_absolute_boundary_moment_pointwise_by_a_finite_partial_sum_of_its_normalized_poisson_kernels
