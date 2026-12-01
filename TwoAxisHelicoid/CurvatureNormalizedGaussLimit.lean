import TwoAxisHelicoid.BoundedHolomorphicFamilyLimit

namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology
open scoped Topology

/-- The curvature-one jet relation survives a bounded holomorphic
limit. In particular the limiting Gauss map is not constant near the
center. The geometric derivation of the jet relation is separate. -/
theorem curvature_normalized_gauss_limit {ι : Type*} (l : Ultrafilter ι)
    (G : ι → ℂ → ℂ) {U : Set ℂ} (openU : IsOpen U) {B : ℝ} (Bp : 0<B)
    (analytic : ∀ i, AnalyticOnNhd ℂ (G i) U)
    (bounded : ∀ i z, z ∈ U → ‖G i z‖ ≤ B) {a : ℂ} (ha : a∈U)
    (normalized : ∀ i, 4*‖deriv (G i) a‖ = (1+normSq (G i a))^2) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ (∀ z∈U, ‖g z‖≤B) ∧
      TendstoLocallyUniformlyOn G g (l : Filter ι) U ∧
      TendstoLocallyUniformlyOn (fun i => deriv (G i)) (deriv g) (l : Filter ι) U ∧
      4*‖deriv g a‖ = (1+normSq (g a))^2 ∧ deriv g a ≠ 0 := by
  obtain ⟨g, ag, bg, cg, cd⟩ := bounded_holomorphic_family_derivative_limit l G openU Bp
    (fun i => (analytic i).differentiableOn) bounded
  have values := cg.tendsto_at ha
  have derivatives := cd.tendsto_at ha
  have left := derivatives.norm.const_mul (4 : ℝ)
  have right : Tendsto (fun i => (1+normSq (G i a))^2) (l : Filter ι)
      (𝓝 ((1+normSq (g a))^2)) :=
    (tendsto_const_nhds.add (Complex.continuous_normSq.tendsto (g a) |>.comp values)).pow 2
  have equation : 4*‖deriv g a‖ = (1+normSq (g a))^2 :=
    tendsto_nhds_unique left (right.congr' (Eventually.of_forall fun i => (normalized i).symm))
  refine ⟨g, ag, bg, cg, cd, equation, ?_⟩
  intro zero
  rw [zero, norm_zero, mul_zero] at equation
  nlinarith [normSq_nonneg (g a)]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.curvature_normalized_gauss_limit
