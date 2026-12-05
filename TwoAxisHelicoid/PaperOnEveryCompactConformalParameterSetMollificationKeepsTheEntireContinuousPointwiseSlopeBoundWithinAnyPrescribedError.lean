import TwoAxisHelicoid.PaperPositiveEuclideanMollificationPreservesEachAvailableLocalLipschitzBoundAwayFromTheBoundary
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff Convolution NNReal

/-- A single sufficiently small smoothing radius controls every gradient on a
fixed compact set, even when the available Lipschitz constants and chart radii
depend on the point. -/
theorem mollification_respects_a_continuous_local_slope_bound_uniformly_on_each_compact_set
    {f : ℂ → ℝ} (cf : Continuous f) {T : Set ℂ} (compact : IsCompact T)
    {L : ℂ → ℝ} (cl : ContinuousOn L T) (nonneg : ∀ z ∈ T, 0 ≤ L z)
    (localBound : ∀ z ∈ T, ∀ ε > 0, ∃ r > 0, LipschitzOnWith (Real.toNNReal (L z+ε)) f (ball z r))
    {ε : ℝ} (ep : 0 < ε) :
    ∃ δ > 0, ∀ φ : ContDiffBump (0:ℂ), φ.rOut < δ →
      ∀ z ∈ T, ‖fderiv ℝ (φ.normed volume ⋆[lsmul ℝ ℝ,volume] f) z‖ ≤ L z + ε := by
  by_contra! missing
  let b (j:ℕ) := 1 / ((j:ℝ)+1)
  have bp (j:ℕ) : 0 < b j := by dsimp [b]; positivity
  choose φ near q mem bad using fun j => missing (b j) (bp j)
  obtain ⟨x,hx,k,inc,cv⟩ := compact.tendsto_subseq mem
  have small : Tendsto (b ∘ k) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp inc.tendsto_atTop
  obtain ⟨r,rp,ctl⟩ := localBound x hx (ε/2) (half_pos ep)
  have range : Tendsto (q ∘ k) atTop (𝓝[T] x) := tendsto_nhdsWithin_iff.mpr
    ⟨cv,Eventually.of_forall fun j => mem (k j)⟩
  have lips := (cl x hx).tendsto.comp range
  have lo : L x - ε/2 < L x := by linarith
  obtain ⟨j,⟨radius,close⟩,lower⟩ := (((small.eventually_lt_const (half_pos rp)).and
    (cv.eventually (ball_mem_nhds x (half_pos rp)))).and (lips.eventually_const_lt lo)).exists
  have inner : q (k j) ∈ ball x (r - (φ (k j)).rOut) := by
    apply mem_ball.mpr
    have hb : b (k j) < r/2 := radius
    have hd : dist (q (k j)) x < r/2 := close
    linarith [near (k j)]
  have bound := norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds inner)
    (a_positive_compactly_supported_mollifier_preserves_the_local_lipschitz_constant_on_each_interior_ball (φ (k j)) cf ctl)
  rw [Real.coe_toNNReal _ (add_nonneg (nonneg x hx) (half_pos ep).le)] at bound
  have change : L x-ε/2 < L (q (k j)) := lower
  exact (bad (k j)).not_ge (bound.trans (by linarith))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.mollification_respects_a_continuous_local_slope_bound_uniformly_on_each_compact_set
