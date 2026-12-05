import TwoAxisHelicoid.PaperOnEveryUniformlySeparatedIncreasingSamplingLineTheNegativePartOfEachPartialSumOfTheOddHalfPlaneCauchyKernelIsBoundedByOneUniversalHarmonicSum
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
open scoped Topology BigOperators

theorem turnHarmonicSum_tendsto_atTop:Tendsto turnHarmonicSum atTop atTop:=by
  have nat:Tendsto (fun n:ℕ=>((n+1:ℕ):ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp (strictMono_nat_of_lt_succ (fun n=>by omega)).tendsto_atTop
  apply tendsto_atTop_mono (f:=fun n:ℕ=>Real.log ((n+1:ℕ):ℝ)) ?_ (Real.tendsto_log_atTop.comp nat)
  intro n
  have eq:(harmonic n:ℝ)=turnHarmonicSum n:=by simp [harmonic,turnHarmonicSum,one_div]
  exact (log_add_one_le_harmonic n).trans_eq eq

/-- Each fixed real pole eventually makes a positive contribution comparable from below to one harmonic sum. The positive constant is independent of the pole, while the time at which its contribution dominates may depend on the pole. -/
theorem every_fixed_pole_has_one_uniform_eventual_positive_logarithmic_drift_in_the_odd_halfplane_cauchy_sums_on_any_unbounded_column_with_at_most_linear_vertical_speed
    (x y:ℕ→ℝ){E D:ℝ}(Dp:0<D)(bounded:∀k,|x k|≤E)(rise:Tendsto y atTop atTop)(speed:∀k,y k≤D*((k:ℝ)+1))(s:ℝ):
    ∀ᶠ N in atTop,(1/(8*D))*(1+turnHarmonicSum N)≤∑i∈Finset.range N,rightPlaneOddCauchyKernel (x i) (y i-s):=by
  let c:ℝ:=1/(4*D)
  have cp:0<c:=by dsimp [c];positivity
  have rn:Tendsto (fun k:ℕ=>D*((k:ℝ)+1)) atTop atTop:=(tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(1:ℝ)))).const_mul_atTop Dp
  have lower:∀ᶠ k:ℕ in atTop,c*(1/((k:ℝ)+1))≤rightPlaneOddCauchyKernel (x k) (y k-s):=by
    filter_upwards [rise (Ioi_mem_atTop (s+max 1 E)),rn (Ici_mem_atTop |s|)] with k hy hs
    have tpos:0<y k-s:=by change s+max 1 E<y k at hy;linarith only [hy,le_max_left (1:ℝ) E]
    have xt:|x k|≤y k-s:=by change s+max 1 E<y k at hy;linarith only [hy,bounded k,le_max_right (1:ℝ) E]
    have nn:0≤(x k)^2:=sq_nonneg _
    have sq:(x k)^2≤(y k-s)^2:=by nlinarith only [sq_abs (x k),mul_self_le_mul_self (abs_nonneg _) xt]
    have upper:y k-s≤2*D*((k:ℝ)+1):=by change |s|≤D*((k:ℝ)+1) at hs;linarith only [speed k,hs,neg_le_abs s]
    have denom:0<(x k)^2+(y k-s)^2:=by positivity
    have half:1/(2*(y k-s))≤rightPlaneOddCauchyKernel (x k) (y k-s):=by
      unfold rightPlaneOddCauchyKernel
      apply (div_le_div_iff₀ (by positivity) denom).mpr
      nlinarith only [sq]
    have eq:c*(1/((k:ℝ)+1))=1/(4*D*((k:ℝ)+1)):=by dsimp [c]; field_simp
    rw [eq]
    exact (one_div_le_one_div_of_le (by positivity) (by linarith only [upper])).trans half
  obtain ⟨M,fromM⟩:=eventually_atTop.mp lower
  let total(n:ℕ):ℝ:=∑i∈Finset.range n,rightPlaneOddCauchyKernel (x i) (y i-s)
  have grow(N:ℕ)(hN:M≤N):total M-c*turnHarmonicSum M≤total N-c*turnHarmonicSum N:=by
    induction N,hN using Nat.le_induction with
    | base=>exact le_rfl
    | succ n hn ih=>
      have step:=fromM n hn
      have sum:total (n+1)=total n+rightPlaneOddCauchyKernel (x n) (y n-s):=Finset.sum_range_succ _ _
      have hsum:turnHarmonicSum (n+1)=turnHarmonicSum n+1/((n:ℝ)+1):=Finset.sum_range_succ _ _
      rw [sum,hsum]
      linarith only [ih,step]
  let offset:=total M-c*turnHarmonicSum M
  have fit:∀ᶠ N in atTop,c/2-offset≤c/2*turnHarmonicSum N:= (turnHarmonicSum_tendsto_atTop.const_mul_atTop (half_pos cp)) (Ici_mem_atTop _)
  filter_upwards [fit,Ici_mem_atTop M] with N hn large
  have start:=grow N large
  have eq:1/(8*D)=c/2:=by dsimp only [c];ring
  change c/2-(total M-c*turnHarmonicSum M)≤c/2*turnHarmonicSum N at hn
  rw [eq]
  change c/2*(1+turnHarmonicSum N)≤total N
  linarith only [hn,start]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.turnHarmonicSum_tendsto_atTop
#print axioms TwoAxisHelicoid.Paper.every_fixed_pole_has_one_uniform_eventual_positive_logarithmic_drift_in_the_odd_halfplane_cauchy_sums_on_any_unbounded_column_with_at_most_linear_vertical_speed
