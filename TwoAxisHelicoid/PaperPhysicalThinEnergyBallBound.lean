import TwoAxisHelicoid.PaperOriginalPositiveRadialLaplacian
import TwoAxisHelicoid.PaperThinCutoffShellAction
import TwoAxisHelicoid.PaperIntrinsicShellGreenBound
import TwoAxisHelicoid.PaperSingleTangentGraphInducedArea

set_option maxHeartbeats 900000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Manifold Topology MeasureTheory Metric
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

/-- A bound by the true shell area for the weighted radial energy on
a ball of arbitrary radius; no blowdown or area-growth premise. -/
theorem PaperSurface.original_radial_energy_thin_ball_bound (s:PaperSurface) {t:ℝ} (ht:1<t) (N:s.carrier→E3)
    (nc:Continuous N) (unit:∀ p,‖N p‖=1) (orth:∀ p v,inner ℝ
      (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) v)) (N p)=0):
    let X:=coordinateToEuclidean ∘ s.position
    let μ:=s.physicalRiemannianArea
    let W:=fun p=>regularizedPhysicalRadialTilt (X p) (N p)
    ∃ C:ℝ,0≤C ∧ ∀ R:ℝ,0<R→μ.withDensity (fun p=>ENNReal.ofReal (W p)) {p|‖X p‖≤R} ≤
      ENNReal.ofReal (C/R^2) * μ {p|R≤‖X p‖ ∧ ‖X p‖≤t*R} := by
  classical
  intro X μ W
  let _ : MeasurableSpace s.carrier:=borel s.carrier
  let _ : BorelSpace s.carrier:=⟨rfl⟩
  let _ := s.physical_sigmaCompactSpace
  let _ : IsFiniteMeasureOnCompacts μ:=riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I:=𝓘(ℝ,ℂ)) (M:=s.carrier) s.physicalInducedMetric
  have proper:IsProperMap X:=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3=>ℝ)).symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isProperMap
  have cx:Continuous X:=proper.continuous
  have cw:Continuous W:=((continuous_const.add ((cx.inner nc).pow 2)).div
    ((continuous_const.add (cx.norm.pow 2)).pow 2) (fun p=>pow_ne_zero 2 (show 1+‖X p‖^2≠0 by positivity)))
  have pw(p:s.carrier):0≤W p:=by dsimp [W,regularizedPhysicalRadialTilt];positivity
  obtain ⟨C,cn,bd⟩:=thinRadialProfile_deriv_bound t ht
  refine ⟨C,cn,?_⟩
  intro R rp
  let K:Set s.carrier:={p|‖X p‖≤R}
  let B:Set s.carrier:={p|R≤‖X p‖ ∧ ‖X p‖≤t*R}
  have krep:K=X ⁻¹' closedBall 0 R:=by ext p;simp [K]
  have kc:IsCompact K:=krep ▸ proper.isCompact_preimage (isCompact_closedBall _ _)
  have bc:IsCompact B:=by
    apply (proper.isCompact_preimage (isCompact_closedBall 0 (t*R))).of_isClosed_subset
    · exact (isClosed_le continuous_const cx.norm).inter (isClosed_le cx.norm continuous_const)
    · exact fun p hp=>mem_closedBall_zero_iff.mpr hp.2
  have cut:=s.thin_radial_profile_cutoff rp ht
  have strong:=s.original_log_radius_laplacian N unit orth
  have bound:=cutoff_shell_bounds_positive_laplacian s.physicalInducedMetric cut.1 s.physical_log_radius_smooth cut.2.1
    kc bc (fun p hp=>cut.2.2.2.1 p hp) (fun p=>(cut.2.2.1 p).1)
    (fun p=>by rw [strong];exact mul_nonneg (by norm_num) (pw p)) (4*C/R^2) (s.thin_cutoff_shell_action rp ht bd)
  simp_rw [strong] at bound
  change (∫ p in K,4*W p ∂μ) ≤ μ.real B*(4*C/R^2) at bound
  rw [integral_const_mul] at bound
  have small: (∫ p in K,W p ∂μ) ≤ (C/R^2)*μ.real B := by
    rw [show μ.real B*(4*C/R^2) = 4*((C/R^2)*μ.real B) by ring] at bound
    exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<4)).mp bound
  rw [withDensity_apply _ kc.isClosed.measurableSet,←ofReal_integral_eq_lintegral_ofReal
    (cw.continuousOn.integrableOn_compact (μ:=μ) kc) (Eventually.of_forall pw)]
  have le:=ENNReal.ofReal_le_ofReal small
  rw [ENNReal.ofReal_mul (div_nonneg cn (sq_nonneg R)), Measure.real_def, ENNReal.ofReal_toReal bc.measure_lt_top.ne] at le
  exact le

end TwoAxisHelicoid.Paper
