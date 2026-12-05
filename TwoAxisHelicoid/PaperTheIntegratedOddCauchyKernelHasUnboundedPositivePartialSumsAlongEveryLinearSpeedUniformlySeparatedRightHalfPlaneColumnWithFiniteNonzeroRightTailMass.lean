import TwoAxisHelicoid.PaperEveryFixedRealSourceAddsAPositiveLogarithmicDriftOfOneUniformSizeToTheOddCauchyKernelSumsAlongAnUnboundedRightHalfPlaneColumnWithAtMostLinearSpeed
import TwoAxisHelicoid.PaperFiniteRightHandMassAndPositiveDriftOnEveryFixedWindowForceLogarithmicEscapeOfARealPotentialEvenWithUnlimitedMassOnTheOppositeHalfLine
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology MeasureTheory
open scoped Topology ENNReal BigOperators
/-- The half-plane Herglotz kernel forces escape of the partial sums of its odd component on every separated sampling column of bounded horizontal width and at most linear vertical speed. Infinite mass below the chosen right tail is allowed. -/
theorem the_integrated_odd_cauchy_kernel_on_a_coarsely_linear_right_halfplane_sampling_column_has_positive_divergent_partial_sums_from_any_nonzero_finite_right_tail
    (μ:Measure ℝ)(x y:ℕ→ℝ){l ε d E D:ℝ}(ep:0<ε)(dp:0<d)(Dp:0<D)
    (wall:∀k,ε≤x k)(bounded:∀k,|x k|≤E)(foot:l≤y 0)(space:∀i j:ℕ,i≤j→d*((j-i:ℕ):ℝ)≤y j-y i)
    (speed:∀k,y k≤D*((k:ℝ)+1))(finite:μ (Ici l)≠⊤)(mass:μ (Ici l)≠0)
    (integrable:∀k,Integrable (fun s=>rightPlaneOddCauchyKernel (x k) (y k-s)) μ):
    Tendsto (fun N:ℕ=>∑k∈Finset.range N,∫s,rightPlaneOddCauchyKernel (x k) (y k-s) ∂μ) atTop atTop:=by
  let U(N:ℕ)(s:ℝ):ℝ:=∑k∈Finset.range N,rightPlaneOddCauchyKernel (x k) (y k-s)
  let w(N:ℕ):ℝ:=1+turnHarmonicSum N
  have wp(N:ℕ):0<w N:=by dsimp [w];linarith only [turnHarmonicSum_nonneg N]
  have up:Tendsto w atTop atTop:=tendsto_atTop_mono (f:=turnHarmonicSum) (fun N=>by dsimp [w];linarith) turnHarmonicSum_tendsto_atTop
  have ui(N:ℕ):Integrable (U N) μ:=by simpa only [U] using integrable_finsetSum (Finset.range N) (fun i _=>integrable i)
  have floors(k:ℕ):y 0+d*(k:ℝ)≤y k:=by
    have step:=space 0 k (Nat.zero_le _)
    rw [Nat.sub_zero] at step
    linarith only [step]
  have rise:Tendsto y atTop atTop:=tendsto_atTop_mono floors (tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop dp))
  have eqN(N:ℕ):(∫s,U N s ∂μ)=∑k∈Finset.range N,∫s,rightPlaneOddCauchyKernel (x k) (y k-s) ∂μ:=integral_finsetSum (Finset.range N) (fun k _=>integrable k)
  have all:Tendsto (fun N=>∫s,U N s ∂μ) atTop atTop:=by
    apply a_finite_nonzero_measure_window_with_uniformly_bounded_negative_logarithmic_deficit_and_eventual_pointwise_positive_drift_forces_the_full_potential_to_escape μ measurableSet_Ici finite mass w wp up U ui (c:=1/(8*D)) (C:=2/min ε d) (by positivity) (div_nonneg (by norm_num) (lt_min ep dp).le)
    · intro N s hs
      apply Finset.sum_nonneg
      intro k _
      have below:s<l:=lt_of_not_ge hs
      have yk:=floors k
      have bound:=mul_nonneg dp.le (Nat.cast_nonneg k (α:=ℝ))
      exact div_nonneg (by linarith only [below,foot,yk,bound]) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    · intro N s _
      apply (le_div_iff₀ (wp N)).mpr
      have q:=on_a_uniformly_right_and_vertically_separated_sampling_line_the_negative_deficit_of_the_odd_cauchy_kernel_is_bounded_by_one_common_harmonic_sum x y ep dp wall space N s
      change -(2/min ε d)*(1+turnHarmonicSum N)≤U N s
      exact le_trans (mul_le_mul_of_nonpos_left (by linarith : turnHarmonicSum N≤1+turnHarmonicSum N) (neg_nonpos.mpr (div_nonneg (by norm_num) (lt_min ep dp).le))) q
    · intro s _
      filter_upwards [every_fixed_pole_has_one_uniform_eventual_positive_logarithmic_drift_in_the_odd_halfplane_cauchy_sums_on_any_unbounded_column_with_at_most_linear_vertical_speed x y Dp bounded rise speed s] with N bound
      exact (le_div_iff₀ (wp N)).mpr bound
  exact all.congr eqN
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_integrated_odd_cauchy_kernel_on_a_coarsely_linear_right_halfplane_sampling_column_has_positive_divergent_partial_sums_from_any_nonzero_finite_right_tail
