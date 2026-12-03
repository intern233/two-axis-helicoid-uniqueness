import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TwoAxisHelicoid.PlaneWeakIntegrationByParts

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology MeasureTheory Complex
open scoped ContDiff Topology

/-- Two continuous sources on an open parameter domain which produce the
same weak equation against every compact smooth test coincide pointwise. -/
theorem continuous_plane_sources_eq_of_weak_tests {U:Set ℂ} (op:IsOpen U)
    {F G:ℂ→ℝ} (cf:ContinuousOn F U) (cg:ContinuousOn G U)
    (identity:∀ φ:ℂ→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→tsupport φ⊆U→
      ∃ D:ℂ→ℝ,Integrable D ∧
        (∫ z,φ z*F z+D z)=0 ∧ (∫ z,φ z*G z+D z)=0):
    EqOn F G U := by
  have cd:ContinuousOn (fun z=>F z-G z) U:=cf.sub cg
  have almost:=op.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ:=volume)
    (cd.locallyIntegrableOn op.measurableSet)
  have hz:∀ᵐ z:ℂ, z∈U→F z-G z=0 := by
    apply almost
    intro φ smooth compact sub
    obtain ⟨D,di,hf,hg⟩:=identity φ smooth compact sub
    have integr {H:ℂ→ℝ} (ch:ContinuousOn H U): Integrable (fun z=>φ z*H z) := by
      have c:Continuous (fun z=>φ z*H z):=continuous_iff_continuousAt.mpr fun z=>by
        by_cases i:z∈tsupport φ
        · exact smooth.continuous.continuousAt.mul (ch.continuousAt (op.mem_nhds (sub i)))
        · apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp i] with w hw
          simp [hw]
      exact c.integrable_of_hasCompactSupport compact.mul_right
    rw [integral_add (integr cf) di] at hf
    rw [integral_add (integr cg) di] at hg
    simp_rw [smul_eq_mul,mul_sub]
    rw [integral_sub (integr cf) (integr cg)]
    linarith
  have ae : (fun z=>F z-G z) =ᵐ[volume.restrict U] (fun _=>0):=(ae_restrict_iff' op.measurableSet).mpr hz
  have eq:=Measure.eqOn_open_of_ae_eq ae op cd continuousOn_const
  exact fun z iz=>sub_eq_zero.mp (eq iz)

end TwoAxisHelicoid.Paper
