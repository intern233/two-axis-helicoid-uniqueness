import TwoAxisHelicoid.PaperAtEveryRemoteSecondaryZoomOfAnOriginalPuncturedTorusAllOfItsBoundedPhysicalWindowsEventuallyAvoidEachPrescribedCompactSetOfOriginalMaterial
import TwoAxisHelicoid.PaperConjugateLimitPatchDerivative
import TwoAxisHelicoid.PaperJointSpatialSeedConvergence
noncomputable section
namespace TwoAxisHelicoid.Paper
open Matrix Set Filter Function Topology Metric InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-- The derivative of the normalized global limiting end companion is exactly
the physical conormal on any actual convergent patch, even if the approximating
parameters are not conformal and the physical seeds vary with the parameter. -/
theorem CenteredOriginalLimitDisk.a_limit_of_the_true_original_end_companion_has_the_exact_conormal_derivative_under_moving_recentering
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{centers:ℕ→s.carrier}
    (Q:CenteredOriginalLimitDisk s centers a l){z:ℂ}(hz:z∈ball (0:ℂ) Q.radius)
    (positive:∀i,0<a i) (K:Set s.carrier) (Y R : s.carrier → Fin 3 → ℝ)
    (companion : ∀ (p : ℂ → s.carrier) (z : ℂ), p z ∉ K → DifferentiableAt ℝ (s.position ∘ p) z →
      DifferentiableAt ℝ (Y ∘ p) z ∧ ∀ v : ℂ,
        fderiv ℝ (Y ∘ p) z v = -(R (p z) ⨯₃ fderiv ℝ (s.position ∘ p) z v) ∧
        ‖coordinateToEuclidean (fderiv ℝ (Y ∘ p) z v)‖ = ‖coordinateToEuclidean (fderiv ℝ (s.position ∘ p) z v)‖)
    (n : E3) (normal : ∀ ε > 0, ∃ ρ > 0, ∀ᶠ j in (l:Filter ℕ), ∀ q : s.carrier,
      dist (coordinateToEuclidean (centeredCurvatureDilation s.position (centers j) (a j) q)) (coordinateToEuclidean (Q.position z)) < ρ →
        dist (coordinateToEuclidean (R q)) n < ε)
    (outside:∀x:E3,∀r:ℝ,∀ᶠ i in (l:Filter ℕ),∀v:s.carrier,
      dist (coordinateToEuclidean (centeredCurvatureDilation s.position (centers i) (a i) v)) x<r → v∉K)
    (b : ℕ → s.carrier) (F : ℂ → RawSpatialCoordinates)
    (lim : ∀ᶠ w in 𝓝 z, Tendsto (fun j => a j • Y (Q.parameter j w) - a j • Y (b j)) (l:Filter ℕ) (𝓝 (F w))) :
    HasFDerivAt F (-((rawCrossContinuous (surfaceCartesianEquiv n)).comp (fderiv ℝ Q.position z))) z := by
  let P := fun j w => centeredCurvatureDilation s.position (centers j) (a j) (Q.parameter j w)
  let G := fun j w => a j • Y (Q.parameter j w)
  let dP := fun j w => fderiv ℝ (P j) w
  let prodF := (l:Filter ℕ) ×ˢ 𝓝 z
  have jointP : Tendsto (fun k : ℕ × ℂ => P k.1 k.2) prodF (𝓝 (Q.position z)) :=
    locally_uniform_joint_at_regular_point isOpen_ball Q.values hz (Q.analytic z hz).continuousAt
  have jointX : Tendsto (fun k : ℕ × ℂ => coordinateToEuclidean (centeredCurvatureDilation s.position (centers k.1) (a k.1) (Q.parameter k.1 k.2)))
      prodF (𝓝 (coordinateToEuclidean (Q.position z))) := by
    exact coordinateToEuclidean.continuous.continuousAt.tendsto.comp jointP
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
  have escape:∀ᶠ k : ℕ × ℂ in prodF,Q.parameter k.1 k.2∉K:=by
    filter_upwards [tendsto_fst.eventually (outside (coordinateToEuclidean (Q.position z)) 1),jointX (ball_mem_nhds _ zero_lt_one)] with k out near
    exact out _ near
  have dom : ∀ᶠ k : ℕ × ℂ in prodF, k.2 ∈ ball 0 Q.radius :=
    tendsto_snd.eventually (isOpen_ball.mem_nhds hz)
  apply hasFDerivAt_of_joint_parameter_limit (Y := fun j w => G j w - a j • Y (b j)) _ dj lim
  filter_upwards [escape,dom] with k escaped inside
  let T:=fun w=>a k.1 • s.position (Q.parameter k.1 w)
  have shift:T=fun w=>P k.1 w+a k.1 • s.position (centers k.1):=by
    funext w;dsimp only [T,P,centeredCurvatureDilation];rw [smul_sub,sub_add_cancel]
  have dx:DifferentiableAt ℝ (P k.1) k.2:=Q.differentiable k.1 k.2 inside
  have raw:DifferentiableAt ℝ T k.2:=shift ▸ dx.add_const _
  have dt:fderiv ℝ T k.2=dP k.1 k.2:=by rw [shift];exact (dx.hasFDerivAt.add_const _).fderiv
  obtain ⟨diff,form⟩ := raw_rescaled_end_conjugate_derivative s.position Y R K companion
    (positive k.1).ne' (Q.parameter k.1) escaped raw
  have eq : fderiv ℝ (G k.1) k.2 = D k.1 k.2 := by
    ext1 v
    have e:= (form v).1
    change fderiv ℝ (G k.1) k.2 v= -(R (Q.parameter k.1 k.2) ⨯₃ fderiv ℝ T k.2 v) at e
    rw [dt] at e
    exact e
  exact (eq ▸ diff.hasFDerivAt).sub_const (a k.1 • Y (b k.1))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.CenteredOriginalLimitDisk.a_limit_of_the_true_original_end_companion_has_the_exact_conormal_derivative_under_moving_recentering
