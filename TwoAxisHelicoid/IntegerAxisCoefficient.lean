import TwoAxisHelicoid.AxisTotalPhase
import TwoAxisHelicoid.ActualHeightEndOrder
import TwoAxisHelicoid.PoleHolomorphicDifference
import TwoAxisHelicoid.GaussPrincipalParts

/-! The end coefficient defined by a holomorphic difference is the
actual integer normal-form coefficient, with no assumed Laurent ratio. -/
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter
open scoped Topology
set_option maxHeartbeats 1600000

theorem axisClosedRegularOmega_analyticAt_zero {t a:ℝ} (ht:0<t)
    (ha:a∈Ioo (0:ℝ) 1) (m:ℤ) : AnalyticAt ℂ (axisClosedRegularOmega t a m) 0 := by
  have pos:(a:ℂ)∉(rhombicPeriodPair t ht).lattice:=
    real_not_mem_rhombic_lattice_of_pos ht ha.1 (by linarith [ha.2])
  have neg:-(a:ℂ)∉(rhombicPeriodPair t ht).lattice:=fun h=>pos (by simpa using (rhombicPeriodPair t ht).lattice.neg_mem h)
  have l:AnalyticAt ℂ (fun z:ℂ=>thetaZeta t (z-a)) 0:=
    (thetaZeta_analyticAt_of_pos ht (by simpa using neg)).comp
      (analyticAt_id.sub analyticAt_const)
  have r:AnalyticAt ℂ (fun z:ℂ=>thetaZeta t (z+a)) 0:=
    (thetaZeta_analyticAt_of_pos ht (by simpa using pos)).comp
      (analyticAt_id.add analyticAt_const)
  exact ((l.sub r).add analyticAt_const).add analyticAt_const

theorem integer_end_coefficient_unique {t a c:ℝ} (ht:0<t)
    (ha:a∈Ioo (0:ℝ) 1) (hc:c≠0) (closed:thetaG t a=0) (m:ℤ)
    {α:ℝ} (definition:∃ Q:ℂ → ℂ,AnalyticAt ℂ Q 0 ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ),
      deriv (thetaGauss t a m) z/thetaGauss t a m z-
        I*(α:ℂ)*coordinateData t a c ht z 2=Q z) : α=2*(a-(m:ℝ))/c := by
  obtain ⟨Q,qa,q⟩:=definition
  apply double_pole_holomorphic_difference_unique
    (actual_coordinate_height_double_pole ht hc) qa
    (axisClosedRegularOmega_analyticAt_zero ht ha m) q
  filter_upwards [puncture_eventually_avoids_height_zeros (a:=a) ht] with z hz
  exact axisClosedRegularOmega_actual_differential ht ha closed hc m hz.1 hz.2.1 hz.2.2

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.integer_end_coefficient_unique
