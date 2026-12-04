import TwoAxisHelicoid.PaperMorreyHeightExponentialDisks
import TwoAxisHelicoid.PaperFiniteExponentialMetricUpper
import TwoAxisHelicoid.FiniteExponentialMassDomination

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology Metric Manifold Bundle InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Analysis
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal TwoAxisHelicoid.PlateauOperators
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace
private local instance (N : TopologicalSpace.Opens ℂ) : LocallyCompactSpace N := N.isOpen.locallyCompactSpace
private local instance (N : TopologicalSpace.Opens ℂ) : SigmaCompactSpace N := by infer_instance

/-- Physical positions on a pointed disk in the height-metric exponential coordinates. -/
def PhysicalStableHeightDisk.inExponentialCoordinates {T : E3 →L[ℝ] ℝ}
    (Y : PhysicalStableHeightDisk T) (p : cm1OpenDisk 1) : ℂ → E3 :=
  (fun q : cm1OpenDisk 1 => Y.X q) ∘ framedExpMap Y.heightMetric p

/-- Lower and upper physical speeds in actual normal coordinates of a Morrey disk.
The curvature bound is measured intrinsically on its metric ball. -/
theorem PhysicalStableHeightDisk.exponential_speed_comparison {T : E3 →L[ℝ] ℝ}
    (Y : PhysicalStableHeightDisk T) (p : cm1OpenDisk 1) {R κ : ℝ} (rp : 0 < R) (hk : 0 ≤ κ)
    (compact : IsCompact {q | riemannianEDistOf Y.heightMetric p q ≤ ENNReal.ofReal (3*R)})
    (curv : ∀ q, riemannianEDistOf Y.heightMetric p q ≤ ENNReal.ofReal R →
      -κ^2 ≤ surfaceGaussianCurvature Y.heightMetric q) {z : ℂ} (inside : z ∈ ball (0:ℂ) R) :
    ContDiffAt ℝ ∞ (Y.inExponentialCoordinates p) z ∧ ∀ v : ℂ,
      T (Y.inExponentialCoordinates p z) * ‖v‖ ≤ ‖fderiv ℝ (Y.inExponentialCoordinates p) z v‖ ∧
      ‖fderiv ℝ (Y.inExponentialCoordinates p) z v‖ ≤
        T (Y.inExponentialCoordinates p z) * (Real.exp (κ*R) * ‖v‖) := by
  let g := Y.heightMetric
  let E := framedExpMap g p
  let X := fun q : cm1OpenDisk 1 => Y.X q
  have dom : ∀ w∈ball (0:ℂ) (3*R), normalFrame g p w∈expDomain g p :=
    fun _ hw => framed_exp_domain_of_compact_distance_ball g p compact hw
  have incl : ball (0:ℂ) R ⊆ ball 0 (3*R) := ball_subset_ball (by linarith)
  have data := finite_exponential_metric_data g p isOpen_ball dom Y.sectional
  have lower (w : ℂ) (hw : w∈ball (0:ℂ) R) :
      -κ^2 ≤ coefficientSectional (hadamardMetricCoefficients g p) w 1 Complex.I := by
    rw [show coefficientSectional (hadamardMetricCoefficients g p) w 1 Complex.I =
      surfaceGaussianCurvature g (E w) from local_diffeomorph_gaussian_curvature g (data.2.2.2.2 ⟨w,incl hw⟩)]
    exact curv _ ((finite_exponential_distance_le_norm g p dom (incl hw)).trans
      (ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.mp hw).le))
  have smX := euclidean_chart_restriction_smooth (cm1OpenDisk 1) Y.X Y.smooth
  have smE := contMDiffAt_framedExpMap g p (dom _ (incl inside))
  refine ⟨((smX (E z)).comp z smE).contDiffAt, ?_⟩
  intro v
  let v' := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) E z v
  have chain := mfderiv_comp z ((smX (E z)).mdifferentiableAt (by simp)) (smE.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at chain
  have hc : fderiv ℝ (Y.inExponentialCoordinates p) z v = mvfderiv 𝓘(ℝ,ℂ) X (E z) v' := by
    exact DFunLike.congr_fun chain v
  have hs := Y.speed (E z) v'
  have hp := Y.positive _ (E z).2
  have identity : ‖fderiv ℝ (Y.inExponentialCoordinates p) z v‖ =
      T (Y.inExponentialCoordinates p z)*Real.sqrt (hadamardMetricCoefficients g p z v v) := by
    rw [hc]
    change ‖mvfderiv 𝓘(ℝ,ℂ) X (E z) v'‖ = T (X (E z)) * Real.sqrt (g.inner (E z) v' v')
    rw [hs]
    field_simp [hp.ne']
    exact mul_comm _ _
  rw [identity]
  have lo := finite_exponential_metric_dominates_euclidean g p rp dom Y.sectional inside v
  have up := finite_exponential_metric_upper_of_local_curvature g p rp dom Y.sectional hk lower inside v
  constructor
  · apply mul_le_mul_of_nonneg_left _ hp.le
    simpa only [Real.sqrt_sq (norm_nonneg v)] using Real.sqrt_le_sqrt lo
  · apply mul_le_mul_of_nonneg_left _ hp.le
    rw [←mul_pow] at up
    simpa only [Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le (norm_nonneg v))] using Real.sqrt_le_sqrt up

#print axioms PhysicalStableHeightDisk.exponential_speed_comparison
end TwoAxisHelicoid.Paper
