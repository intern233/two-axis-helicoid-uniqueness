import TwoAxisHelicoid.PaperThePhysicalHeightAndItsConjugateWithRelativeGradientControlObeyAUniformSeedHeightBoundForAllFiniteRadialAndFractionalTurnDisplacementsInEitherLogarithmicQuadrant
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Metric Topology
open scoped Topology
theorem the_same_finite_marked_turn_conjugate_cluster_persists_under_every_bounded_radial_and_fractional_turn_displacement_if_the_heights_on_that_subsequence_vanish
    (h v:ℂ→ℝ)(ch:Continuous h)(cv:Continuous v){k K:ℝ}(kn:k≠0)(kp:0≤K)
    (field:∀z:ℂ,0<z.re → 0<z.im/k → 0≤h z ∧ DifferentiableAt ℝ h z ∧ DifferentiableAt ℝ v z ∧
      ∀d:ℂ,|fderiv ℝ h z d|≤K*h z*‖d‖ ∧ |fderiv ℝ v z d|≤K*h z*‖d‖)
    (j:ℕ→ℕ)(inc:StrictMono j){b:ℝ}
    (mn:∀ᶠ i:ℕ in atTop,0≤h ⟨0,k*(j i:ℝ)⟩)
    (null:Tendsto (fun i=>h ⟨0,k*(j i:ℝ)⟩) atTop (𝓝 0))
    (cluster:Tendsto (fun i=>v ⟨0,k*(j i:ℝ)⟩) atTop (𝓝 b)):
    ∀{M:ℝ}(u t:ℕ→ℝ),(∀i,0<u i ∧ u i≤M ∧ t i∈Icc (0:ℝ) 1)→
    Tendsto (fun i=>v ⟨u (j i),k*((j i:ℝ)+t (j i))⟩) atTop (𝓝 b):=by
  intro M u t bounds
  let C:=K*(M+|k|)*Real.exp (K*(M+|k|))
  have lim:Tendsto (fun i=>C*h ⟨0,k*(j i:ℝ)⟩) atTop (𝓝 0):=by simpa using null.const_mul C
  have diff:Tendsto (fun i=>v ⟨u (j i),k*((j i:ℝ)+t (j i))⟩-v ⟨0,k*(j i:ℝ)⟩) atTop (𝓝 0):=by
    apply squeeze_zero_norm' _ lim
    filter_upwards [mn,inc.tendsto_atTop.eventually_gt_atTop 0] with i h0 pos
    exact every_finite_radial_and_fractional_turn_displacement_of_a_true_quadrant_conjugate_is_bounded_by_a_fixed_multiple_of_its_height_at_that_exact_marked_turn h v ch cv kn kp field (bounds _).1 (bounds _).2.1 (bounds _).2.2.1 (bounds _).2.2.2 (j i) pos h0
  simpa using diff.add cluster
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_same_finite_marked_turn_conjugate_cluster_persists_under_every_bounded_radial_and_fractional_turn_displacement_if_the_heights_on_that_subsequence_vanish
