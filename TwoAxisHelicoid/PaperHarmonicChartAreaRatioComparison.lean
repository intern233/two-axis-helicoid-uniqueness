import TwoAxisHelicoid.PaperCompactPhysicalLogDensityTest
import TwoAxisHelicoid.PaperUnweightedPhysicalTraceZero
import TwoAxisHelicoid.PaperAngularCutoffHessianInequality
import TwoAxisHelicoid.PaperBoundedAngularTraceControlsLocalEnergy
import TwoAxisHelicoid.PaperMeasurableAngularParameterRegions

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Topology MeasureTheory InnerProductSpace Metric Laplacian
open scoped Topology ContDiff ENNReal RealInnerProductSpace

/-- Uniform small-ball area ratio estimate from the unweighted harmonic
position. All scales in the same physical ball share one outer constant. -/
theorem harmonic_chart_area_ratio_comparison (p:E3) {R:ℝ} (Rp:0<R) :
    ∃ B:ℝ,0≤B ∧ ∀{Y:Type} [TopologicalSpace Y] (d:OpenPartialHomeomorph Y ℂ)
      (Z:Y→E3) (_:IsProperMap Z) (_:ContDiffOn ℝ ∞ (Z ∘ d.symm) d.target)
      (_:∀z∈d.target,(Δ (Z ∘ d.symm)) z=0)
      (_:Z ⁻¹' closedBall p (2*R)⊆d.source),
    let X:=Z ∘ d.symm
    let D:=fun z:ℂ=>‖fderiv ℝ X z 1‖^2
    let area:=fun U:Set E3=>∫⁻z in {z:ℂ|(z∈d.target ∧ z∈(univ:Set ℂ)) ∧ X z∈U},ENNReal.ofReal (D z)
    (∀z∈d.target,inner ℝ (fderiv ℝ X z 1) (fderiv ℝ X z I)=0 ∧
      ‖fderiv ℝ X z 1‖=‖fderiv ℝ X z I‖) →
    ∀r k:ℝ,0<r → r≤R → 0≤k → area (closedBall p (2*R))≤ENNReal.ofReal k →
      area (ball p r)≤ENNReal.ofReal (B*k*r^2) := by
  obtain ⟨B,bp,tests⟩:=compact_physical_log_density_tests p Rp
  refine ⟨B,bp,?_⟩
  intro Y inst d Z proper reg harm inside X D area pair r k rp rR kp mass
  obtain ⟨ψ,sm,supp,cp,trace⟩:=tests r rp rR
  have insideψ:Z ⁻¹' tsupport ψ⊆d.source:=(preimage_mono supp).trans inside
  obtain ⟨hi,zero⟩:=actual_parameter_unweighted_hessian_trace_integrable_zero d Z proper reg harm ψ sm cp insideψ
  let H:=fun z:ℂ=>fderiv ℝ (fderiv ℝ ψ) (X z) (fderiv ℝ X z 1) (fderiv ℝ X z 1)+
    fderiv ℝ (fderiv ℝ ψ) (X z) (fderiv ℝ X z I) (fderiv ℝ X z I)
  let E:={z:ℂ|(z∈d.target ∧ z∈(univ:Set ℂ)) ∧ X z∈ball p r}
  let K:={z:ℂ|(z∈d.target ∧ z∈(univ:Set ℂ)) ∧ X z∈closedBall p (2*R)}
  have tr(z:ℂ)(hz:z∈d.target):=trace (X z) (fderiv ℝ X z 1) (fderiv ℝ X z I) (pair z hz).1 (pair z hz).2
  have lo(z:ℂ)(hz:z∈d.target): -(B*D z)≤H z:=by
    by_cases h:dist (X z) p<R
    · exact (neg_nonpos.mpr (mul_nonneg bp (sq_nonneg _))).trans ((by positivity : 0≤4*r^2/(r^2+‖X z-p‖^2)^2*‖fderiv ℝ X z 1‖^2).trans ((tr z hz).1 h))
    · exact (tr z hz).2.1 (le_of_not_gt h)
  have high(z:ℂ)(hz:z∈d.target)(h:X z∈ball p r): (1/r^2)*D z≤H z:=by
    have less:‖X z-p‖<r:=by simpa only [mem_ball,dist_eq_norm] using h
    have r0:0<r^2:=sq_pos_of_pos rp
    have t0:0<r^2+‖X z-p‖^2:=by positivity
    have ble:r^2+‖X z-p‖^2≤2*r^2:=by nlinarith [sq_nonneg (r-‖X z-p‖),mul_nonneg (sub_nonneg.mpr less.le) (add_nonneg rp.le (norm_nonneg (X z-p)))]
    have hsq:=pow_le_pow_left₀ t0.le ble 2
    have factor:1/r^2≤4*r^2/(r^2+‖X z-p‖^2)^2:=by
      rw [div_le_div_iff₀ r0 (sq_pos_of_pos t0)]
      nlinarith only [hsq]
    exact (mul_le_mul_of_nonneg_right factor (sq_nonneg _)).trans ((tr z hz).1 ((mem_ball.mp h).trans_le rR))
  have nonneg(z:ℂ)(hz:z∈d.target)(miss:X z∉closedBall p (2*R)):0≤H z:=
    le_of_eq ((tr z hz).2.2 (lt_of_not_ge miss)).symm
  have point:=angular_cutoff_trace_inequality d.target univ univ (ball p r) (closedBall p (2*R)) X D H
    (fun _=>1) (fun _=>sq_nonneg _) (fun _=>⟨zero_le_one,le_rfl⟩) (fun _ _=>rfl)
    (fun z h=>(h (mem_univ z)).elim) bp high nonneg lo
  let F:=d.target.indicator H
  have fi:Integrable F volume:=(integrable_indicator_iff d.open_target.measurableSet).mpr hi
  have act:(∫z,F z)≤0:=by
    rw [show (∫z,F z)=∫z in d.target,H z from integral_indicator d.open_target.measurableSet]
    exact le_of_eq zero
  have em:MeasurableSet E:=measurable_angular_physical_parameter_region d.open_target reg.continuousOn
    MeasurableSet.univ isOpen_ball.measurableSet
  have km:MeasurableSet K:=measurable_angular_physical_parameter_region d.open_target reg.continuousOn
    MeasurableSet.univ isClosed_closedBall.measurableSet
  have cp':0<1/r^2:=by positivity
  have comp:=angular_trace_controls_localized_energy (μ:=volume) D F
    ((measurable_fderiv_apply_const ℝ X (1:ℂ)).norm.pow_const 2) (fun _=>sq_nonneg _)
    fi em km cp' bp kp act mass (.of_forall (by simpa only [one_mul] using point))
  simpa only [zero_add,one_div,div_inv_eq_mul] using comp
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.harmonic_chart_area_ratio_comparison
