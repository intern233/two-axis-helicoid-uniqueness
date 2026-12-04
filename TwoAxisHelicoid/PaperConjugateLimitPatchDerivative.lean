import TwoAxisHelicoid.PaperJointConjugateOperator
import TwoAxisHelicoid.PaperJointSpatialSeedConvergence
noncomputable section
namespace TwoAxisHelicoid.Paper
open Matrix Set Filter Function Topology Metric InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- The derivative of the normalized global limiting end companion is exactly
the physical conormal on any actual convergent patch, even if the approximating
parameters are not conformal and the physical seeds vary with the parameter. -/
theorem actual_companion_limit_has_conormal_derivative
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {L : Set E3} {x : E3}
    (Q : ActualRegularLimitPatch s a l L x) {z : ℂ} (hz : z ∈ ball 0 (1/4096))
    (small : Tendsto a (l:Filter ℕ) (𝓝 0)) (positive : ∀ j, 0 < a j)
    (origin : coordinateToEuclidean (Q.position z) ≠ 0)
    (K : Set s.carrier) (ck : IsCompact K) (Y R : s.carrier → Fin 3 → ℝ)
    (companion : ∀ (p : ℂ → s.carrier) (z : ℂ), p z ∉ K → DifferentiableAt ℝ (s.position ∘ p) z →
      DifferentiableAt ℝ (Y ∘ p) z ∧ ∀ v : ℂ,
        fderiv ℝ (Y ∘ p) z v = -(R (p z) ⨯₃ fderiv ℝ (s.position ∘ p) z v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) z v)‖ = ‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) z v)‖)
    (n : E3) (normal : ∀ ε > 0, ∃ ρ > 0, ∀ᶠ j in (l:Filter ℕ), ∀ q : s.carrier,
      dist (a j • coordinateToEuclidean (s.position q)) (coordinateToEuclidean (Q.position z)) < ρ →
        dist (coordinateToEuclidean (R q)) n < ε)
    (b : ℕ → s.carrier) (F : ℂ → RawSpatialCoordinates)
    (lim : ∀ᶠ w in 𝓝 z, Tendsto (fun j => a j • Y (Q.parameter j w) - a j • Y (b j)) (l:Filter ℕ) (𝓝 (F w))) :
    HasFDerivAt F (-((rawCrossContinuous (surfaceCartesianEquiv n)).comp (fderiv ℝ Q.position z))) z := by
  let P := fun j w => a j • s.position (Q.parameter j w)
  let G := fun j w => a j • Y (Q.parameter j w)
  let dP := fun j w => fderiv ℝ (P j) w
  let prodF := (l:Filter ℕ) ×ˢ 𝓝 z
  have jointP : Tendsto (fun k : ℕ × ℂ => P k.1 k.2) prodF (𝓝 (Q.position z)) :=
    locally_uniform_joint_at_regular_point isOpen_ball Q.values hz (Q.analytic z hz).continuousAt
  have jointX : Tendsto (fun k : ℕ × ℂ => a k.1 • coordinateToEuclidean (s.position (Q.parameter k.1 k.2)))
      prodF (𝓝 (coordinateToEuclidean (Q.position z))) := by
    simpa only [P,Function.comp_def,map_smul] using coordinateToEuclidean.continuous.continuousAt.tendsto.comp jointP
  have jointR := signed_normal_on_joint_parameters normal Q.parameter jointX
  have rc : Tendsto (fun k : ℕ × ℂ => rawCrossContinuous (R (Q.parameter k.1 k.2))) prodF
      (𝓝 (rawCrossContinuous (surfaceCartesianEquiv n))) :=
    (rawCrossContinuous.continuous.continuousAt.tendsto.comp (surfaceCartesianEquiv.continuous.continuousAt.tendsto.comp jointR))
  have dpc := locally_uniform_joint_at_regular_point isOpen_ball Q.derivatives hz
    (((Q.analytic z hz).contDiffAt (n:=2)).continuousAt_fderiv (by norm_num))
  let D := fun j w => -((rawCrossContinuous (R (Q.parameter j w))).comp (dP j w))
  have dj : Tendsto (fun k : ℕ × ℂ => D k.1 k.2) prodF
      (𝓝 (-((rawCrossContinuous (surfaceCartesianEquiv n)).comp (fderiv ℝ Q.position z)))) :=
    ((ContinuousLinearMap.compL ℝ ℂ RawSpatialCoordinates RawSpatialCoordinates).continuous₂.continuousAt.tendsto.comp
      (rc.prodMk_nhds dpc)).neg
  have escape := joint_physical_seeds_escape_compact (coordinateToEuclidean.continuous.comp s.closedEmbedding.continuous) ck small origin Q.parameter jointX
  have dom : ∀ᶠ k : ℕ × ℂ in prodF, k.2 ∈ ball 0 (1/4096:ℝ) :=
    tendsto_snd.eventually (isOpen_ball.mem_nhds hz)
  apply hasFDerivAt_of_joint_parameter_limit (Y := fun j w => G j w - a j • Y (b j)) _ dj lim
  filter_upwards [escape,dom] with k escaped inside
  obtain ⟨diff,form⟩ := raw_rescaled_end_conjugate_derivative s.position Y R K companion
    (positive k.1).ne' (Q.parameter k.1) escaped (Q.differentiable k.1 k.2 inside)
  have eq : fderiv ℝ (G k.1) k.2 = D k.1 k.2 := by
    ext1 v
    exact (form v).1
  exact (eq ▸ diff.hasFDerivAt).sub_const (a k.1 • Y (b k.1))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_companion_limit_has_conormal_derivative
