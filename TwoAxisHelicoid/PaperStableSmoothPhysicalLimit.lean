import TwoAxisHelicoid.PaperActualPhysicalMetricJetLimit
import TwoAxisHelicoid.PaperExhaustingPhysicalJacobiStability
import TwoAxisHelicoid.CoefficientCurvatureGerm
import TwoAxisHelicoid.FiniteExponentialMetricMass

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Manifold Topology Bundle
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal TwoAxisHelicoid.PlateauOperators
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
private local instance (N:TopologicalSpace.Opens ℂ) : LocallyCompactSpace N:=N.isOpen.locallyCompactSpace
private local instance (N:TopologicalSpace.Opens ℂ) : SigmaCompactSpace N:=by infer_instance
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2500000

theorem physical_jacobi_energy_of_local_parametrization
    {T:E3→L[ℝ]ℝ} (Y:PhysicalStableHeightDisk T) {F:ℂ→cm1OpenDisk 1}
    {R:ℝ} (rp:0<R) (loc:IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F (ball (0:ℂ) (3*R)))
    {u:ℂ→ℝ} (su:ContDiff ℝ ∞ u) (supp:HasCompactSupport u) (inside:tsupport u⊆ball (0:ℂ) R) :
    let b:=separatorInducedCoefficients (fun z=>Y.X (F z))
    0≤planarMetricJacobiEnergy b (fun z=> -2*coefficientSectional b z 1 I) u := by
  let b:=separatorInducedCoefficients (fun z=>Y.X (F z))
  let c:=pullbackMetricCoefficients Y.ordinaryMetric F
  have eq(y:ℂ)(hy:y∈ball (0:ℂ) (3*R)):c y=b y:=
    Y.ordinary_pullback_matches_physical_differential (loc ⟨y,hy⟩).contMDiffAt
  have sub:tsupport u⊆ball (0:ℂ) (3*R):=inside.trans (ball_subset_ball (by linarith))
  have equal: planarMetricJacobiEnergy c (fun z=> -2*coefficientSectional c z 1 I) u=
      planarMetricJacobiEnergy b (fun z=> -2*coefficientSectional b z 1 I) u:=by
    apply planarMetricJacobiEnergy_congr_on_support (fun z hz=>eq z (sub hz))
    intro z hz
    rw [coefficientSectional_germ (isOpen_ball.eventually_mem (sub hz) |>.mono (fun _ hh=>eq _ hh)) 1 I]
  exact (intrinsic_gaussian_stability_local_parametrization Y.ordinaryMetric Y.stable rp loc su supp inside).trans_eq equal

/-- Actual regular planar limits of stable minimal disks retain their full
ordinary Gaussian Jacobi inequality. The stage coordinate maps need only
be local diffeomorphisms on each fixed disk eventually. -/
theorem regular_smooth_limit_of_physical_stable_disks_is_stable
    {ι:Type*} (l:Filter ι) [l.NeBot] {T:E3→L[ℝ]ℝ} (Y:ι→PhysicalStableHeightDisk T)
    (F:ι→ℂ→cm1OpenDisk 1)
    (loc:∀ R:ℝ, 0<R → ∀ᶠ j in l, IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (F j) (ball (0:ℂ) R))
    {W:ℂ→E3} (sm:ContDiff ℝ ∞ W) (reg:∀ z,Injective (fderiv ℝ W z))
    (conv:∀ K:Set ℂ,IsCompact K→∀ n:ℕ,TendstoUniformlyOn
      (fun j=>iteratedFDeriv ℝ n (fun z=>(Y j).X (F j z))) (iteratedFDeriv ℝ n W) l K) :
     ∃ g:SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ,
       (∀ z v w,g.inner z v w=inner ℝ (fderiv ℝ W z v) (fderiv ℝ W z w)) ∧
       ∀ u:ℂ→ℝ,ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ u → HasCompactSupport u →
         0 ≤ intrinsicJacobiEnergy g (fun z=> -2*surfaceGaussianCurvature g z) u := by
  let b:=separatorInducedCoefficients W
  have sb:ContDiff ℝ ∞ b:=physicalBilinearForm_smooth.comp (sm.fderiv_right (by simp))
  have symm:=separatorInducedCoefficients_symmetric W
  have pos(z v:ℂ)(vn:v≠0):0<b z v v:=physicalBilinearForm_positive (reg z) v vn
  obtain ⟨g,coef⟩:=exists_planar_metric_of_coefficients b sb symm pos
  refine ⟨g,coef,?_⟩
  have same:planarMetricCoefficients g=b:=by ext z v w; exact coef z v w
  intro u su supp
  have test:ContDiff ℝ ∞ u:=contMDiff_iff_contDiff.mp su
  let K:=tsupport u
  obtain ⟨r,sub⟩:=supp.isCompact.isBounded.subset_ball (0:ℂ)
  let R:=max 1 r
  have rp:0<R:=zero_lt_one.trans_le (le_max_left ..)
  have inR:K⊆ball (0:ℂ) R:=sub.trans (ball_subset_ball (le_max_right ..))
  let U:=ball (0:ℂ) (3*R)
  have op:IsOpen U:=isOpen_ball
  have inU:K⊆U:=inR.trans (ball_subset_ball (by linarith))
  let X:=fun j z=>(Y j).X (F j z)
  have stage:=loc (3*R) (by positivity)
  have smoothStage:∀ᶠ j in l,ContDiffOn ℝ ∞ (X j) U:=by
    filter_upwards [stage] with j lj
    intro z hz
    exact ((contMDiffAt_iff_contDiffAt.mp (((euclidean_chart_restriction_smooth _ _ (Y j).smooth) (F j z)).comp z (lj ⟨z,hz⟩).contMDiffAt))).contDiffWithinAt
  have jets:=compact_physical_metric_jets_from_smooth_maps l supp.isCompact op inU sm.contDiffOn smoothStage (conv K supp.isCompact)
  have good:∀ᶠ j in l,ContinuousOn (separatorPhysicalMetricJet (separatorInducedCoefficients (X j))) K ∧
      ∀ z∈K,separatorBilinDet (separatorInducedCoefficients (X j) z)≠0 ∧
        (Matrix.of (coefficientGram (separatorInducedCoefficients (X j)) z)).det≠0:=by
    filter_upwards [stage,smoothStage] with j lj sj
    refine ⟨(separatorInducedMetricJet_continuousOn op sj).mono inU,?_⟩
    intro z hz
    have lc:=lj ⟨z,inU hz⟩
    have posj(v:ℂ)(vn:v≠0):0<separatorInducedCoefficients (X j) z v v:=by
      rw [show separatorInducedCoefficients (X j) z=pullbackMetricCoefficients (Y j).ordinaryMetric (F j) z from
        ((Y j).ordinary_pullback_matches_physical_differential lc.contMDiffAt).symm]
      exact pullbackMetricCoefficients_pos _ (lc.mfderivToContinuousLinearEquiv (by simp)).injective vn
    exact ⟨(planarMetricDeterminant_positive (b:=fun _ : ℂ=>separatorInducedCoefficients (X j) z)
      (fun _=>separatorInducedCoefficients_symmetric (X j) z) (fun _=>posj) 0).ne',positive_coefficientGram_determinant_ne_zero posj⟩
  have qlim:=separator_jacobi_test_energy_tendsto_of_compact_metric_jets l test supp jets
    ((separatorInducedMetricJet_continuousOn op sm.contDiffOn).mono inU) symm pos good
  have energy:0≤planarMetricJacobiEnergy b (fun z=> -2*coefficientSectional b z 1 I) u :=
    ge_of_tendsto qlim (stage.mono fun j lj=>physical_jacobi_energy_of_local_parametrization (Y j) rp lj test supp inR)
  have curv(z:ℂ):coefficientSectional b z 1 I=surfaceGaussianCurvature g z:=same ▸ planar_gaussian_curvature_coefficients g z
  rw [←planarMetricJacobiEnergy_eq_intrinsic,same]
  simpa only [curv] using energy

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.regular_smooth_limit_of_physical_stable_disks_is_stable
